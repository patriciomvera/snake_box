import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s23398 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827140743299136) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 1008901982096457774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125265038) (lf 846770199440212004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523817079)) (node (node (lf 110512261177481) (lf 1144006673993547816) (lf 110512261177481) (lf 110512261177481)) (node (lf 133052920774802) (lf 1008918474770874444) (lf 133052920774802) (lf 133052920774802)) (node (lf 1827015) (lf 7674674290458467172394) (lf 1827015) (lf 1827015)) (lf 3178773)) (node (node (lf 1237015) (lf 774706005379743774) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 8560027915313891016712) (lf 4228309039) (lf 4228309039)) (node (lf 876647) (lf 140753864376370) (lf 876647) (lf 876647)) (lf 3359067)) (node (node (lf 1026915284316102818) (lf 7527172394363048755240) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893165191) (lf 1044939574134423564) (lf 13893165191) (lf 13893165191)) (lf 15906726059) (lf 878296495940796446))) (node (node (node (lf 1335443) (lf 1008916280780783688) (lf 1335443) (lf 1335443)) (node (lf 130304812884139) (lf 7822338321638029361206) (lf 130304812884139) (lf 130304812884139)) (node (lf 123709085573321) (lf 8560118002699601379364) (lf 123709085573321) (lf 123709085573321)) (lf 17114816755)) (node (node (lf 9887797121270128132100) (lf 864791193677463606) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107957927) (lf 17181696012) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 134152364376112) (lf 15101272265) (lf 15101272265)) (lf 3326247)) (node (node (lf 14564139157) (lf 7379562407478526738462) (lf 14564139157) (lf 14564139157)) (node (lf 105015642808479) (lf 1153029265873731592) (lf 105015642808479) (lf 105015642808479)) (node (lf 1597603) (lf 1153052358839484472) (lf 1597603) (lf 1597603)) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 1008898683561574440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455598217) (lf 855761998687109134) (lf 114912455598217) (lf 114912455598217)) (lf 130307833233580) (lf 819747502097350696))) (node (node (node (lf 13221666949) (lf 1008922875703066708) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810471) (lf 9371846814931498893376) (lf 61026049810471) (lf 61026049810471)) (node (lf 1745107) (lf 8781713118765142343716) (lf 1745107) (lf 1745107)) (lf 141304358953151)) (node (node (lf 96217938911371) (lf 927851484065415240) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653868811560468630) (lf 122608700391472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 140750239547440) (lf 2056395) (lf 2056395)) (lf 3440955)) (node (node (lf 14832607381) (lf 9371864810638310735902) (lf 14832607381) (lf 14832607381)) (node (lf 141300197744825) (lf 1044925280483049484) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 8707800059272789360708) (lf 16443547845) (lf 16443547845)) (lf 3473789)) (node (node (lf 57727649128485) (lf 7822284272944942678060) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 1153011674492731412) (lf 1679437) (lf 1679437)) (lf 1144045712696983758) (lf 878307491996762156))) (node (node (node (lf 1122313) (lf 918821195066474526) (lf 1122313) (lf 1122313)) (node (lf 1071952929991475342) (lf 8265060189303468556360) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 729159) (lf 1153049059096592422) (lf 729159) (lf 729159)) (lf 3252619)) (node (node (lf 114358941237384) (lf 1144037460319125600) (lf 114358941237384) (lf 114358941237384)) (node (lf 4228276267) (lf 1062965524495695952) (lf 4228276267) (lf 4228276267)) (node (lf 1810637) (lf 140753461166128) (lf 1810637) (lf 1810637)) (lf 3391821)) (node (node (lf 19328139294) (lf 7600833269868454576168) (lf 19328139294) (lf 19328139294)) (node (lf 125908377215173) (lf 127550328537100) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032745) (lf 1153051262549065832) (lf 8121032745) (lf 8121032745)) (lf 107214061830190)) (node (node (lf 128104447385737) (lf 9371873825534146887724) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464516) (lf 134153036267540) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1657385143260282928) (lf 95668451344430)))) (node (node (node (node (lf 1106053) (lf 954868685058244672) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 7527136373262611120182) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 801730896981262372) (lf 53331750412365) (lf 53331750412365)) (lf 7986798647)) (node (node (lf 1006739467) (lf 918828891647868972) (lf 1006739467) (lf 1006739467)) (node (lf 3422855189) (lf 954876378753957966) (lf 3422855189) (lf 3422855189)) (node (lf 2023575) (lf 1062952877561839658) (lf 2023575) (lf 2023575)) (lf 3440927)) (node (node (lf 1237127) (lf 7379481342685233922078) (lf 1237127) (lf 1237127)) (node (lf 8523341871) (lf 8560036922513145774088) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1098982775031578680) (lf 1990885) (lf 1990885)) (lf 3375457)) (node (node (lf 30239724216359) (lf 900812292504485928) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 134156257165324) (lf 57729796874309) (lf 57729796874309)) (lf 16846250155) (lf 900827138461597726))) (node (node (node (lf 872488965) (lf 954875282128011340) (lf 872488965) (lf 872488965)) (node (lf 129754989961386) (lf 927841586850152502) (lf 129754989961386) (lf 129754989961386)) (node (lf 114912724066449) (lf 1044938478649671716) (lf 114912724066449) (lf 114912724066449)) (lf 3113068)) (node (node (lf 43432789794823) (lf 954863186225037366) (lf 43432789794823) (lf 43432789794823)) (node (lf 105015777091735) (lf 122606552743972) (lf 105015777091735) (lf 105015777091735)) (node (lf 761883) (lf 1044936275599491120) (lf 761883) (lf 761883)) (lf 3309867)) (node (node (lf 118759605059732) (lf 8265006123018195828766) (lf 118759605059732) (lf 118759605059732)) (node (lf 864796144030826654) (lf 140753864032264) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258181) (lf 134155989385320) (lf 7047258181) (lf 7047258181)) (lf 3375481)) (node (node (lf 26940786663461) (lf 783720901215895596) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769540) (lf 846774596010393614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 130307430383788) (lf 900812289283219496))) (node (node (node (lf 1006706695) (lf 123156242038880) (lf 1006706695) (lf 1006706695)) (node (lf 105015105904807) (lf 918839885153534016) (lf 105015105904807) (lf 105015105904807)) (node (lf 1744981) (lf 6567806593440074252326) (lf 1744981) (lf 1744981)) (lf 9445881521099734106334)) (node (node (lf 113810124955783) (lf 927853683088670796) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639543) (lf 16376291376) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 1062963868517138480) (lf 1810525) (lf 1810525)) (lf 3375425)) (node (node (lf 14765490330) (lf 9371873817837565493278) (lf 14765490330) (lf 14765490330)) (node (lf 140750441906360) (lf 140748494503948) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927719) (lf 1099008064604700740) (lf 7449927719) (lf 7449927719)) (lf 3383707)) (node (node (lf 31339370061833) (lf 7600959372857044434988) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 1153014973027663892) (lf 59928551661581) (lf 59928551661581)) (lf 1144045712428351662) (lf 954870334929666092))) (node (node (node (lf 1188989886728839174) (lf 86871083253790) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 4362477615) (lf 8265069196502723313736) (lf 4362477615) (lf 4362477615)) (node (lf 974931) (lf 828755793683021866) (lf 974931) (lf 974931)) (lf 3211529)) (node (node (lf 12013707411) (lf 6715371534432717832222) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 140753058463827) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 1153022671622438962) (lf 778271) (lf 778271)) (lf 3408207)) (node (node (lf 352291) (lf 9371720700947792756776) (lf 352291) (lf 352291)) (node (lf 125908377182341) (lf 17180262412) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474212521) (lf 1099009166800699500) (lf 128108474212521) (lf 128108474212521)) (lf 107215269789760)) (node (node (lf 1044928033423917192) (lf 1008900882584829996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465414) (lf 1153049057888632852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515) (lf 878307492667850806)))) (node (node (node (node (lf 1597573) (lf 105564055994432) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 9371810780636921724982) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223439) (lf 1044925280483147812) (lf 6510223439) (lf 6510223439)) (lf 17114783927)) (node (node (lf 11476787339) (lf 1144008873016803372) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 9371954912317672259668) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 1099008062859870250) (lf 5973385289) (lf 5973385289)) (lf 3244321)) (node (node (lf 10671546503) (lf 783713204634501150) (lf 10671546503) (lf 10671546503)) (node (lf 69823216672799) (lf 1044909887320358920) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 8781587028970692018232) (lf 1990887) (lf 1990887)) (lf 3490145)) (node (node (lf 88859811120682653817520134) (lf 8265060171711282511912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 1153002877996924942) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 893029) (lf 1008895937332641822))) (node (node (node (lf 2483134469) (lf 112158239719459) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349415) (lf 1008906380142968886) (lf 26941189349415) (lf 26941189349415)) (node (lf 941365585509941392) (lf 1153025969217847332) (lf 941365585509941392) (lf 941365585509941392)) (lf 1720444884563640414)) (node (node (lf 96216999387275) (lf 900825488254632000) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015642841255) (lf 140752454975524) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827037) (lf 104466221613104) (lf 1827037) (lf 1827037)) (lf 3244337)) (node (node (lf 1269787) (lf 7822320294045380313118) (lf 1269787) (lf 1269787)) (node (lf 1144019320927797406) (lf 134150350864396) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6778560549) (lf 17181868220) (lf 6778560549) (lf 6778560549)) (lf 3473785)) (node (node (lf 31339370061863) (lf 7600878308063751618604) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769480) (lf 1099005861957533710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523735119) (lf 927848736896958504))) (node (node (node (lf 11208302727) (lf 139648916504696) (lf 11208302727) (lf 11208302727)) (node (lf 131404458746027) (lf 8265096213702441074752) (lf 131404458746027) (lf 131404458746027)) (node (lf 134704738771141) (lf 134151559053350) (lf 134704738771141) (lf 134704738771141)) (lf 9408965512754617893054)) (node (node (lf 7600770206283894702214) (lf 1144026465202847820) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120705081) (lf 1062972119552196658) (lf 8120705081) (lf 8120705081)) (node (lf 6241820749) (lf 1062977062656868400) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 86441664369572064459407374) (lf 1008893186003435550) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 103365501861900) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 8781695128555888640080) (lf 15638257831) (lf 15638257831)) (lf 3506559)) (node (node (lf 101716168335525) (lf 9371846803936382615596) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871749) (lf 134150351093780) (lf 130305886871749) (lf 130305886871749)) (lf 7449944145) (lf 107213927415852))) (node (node (node (lf 11342520455) (lf 819747500822282280) (lf 11342520455) (lf 11342520455)) (node (lf 11215908654132681343016) (lf 9371954905720602493000) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511432038938879508502) (lf 1062942977795948586) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3326217)) (node (node (lf 1220629) (lf 8264898036627138740254) (lf 1220629) (lf 1220629)) (node (lf 4362592303) (lf 140753327874156) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 1153025970157371442) (lf 1826975) (lf 1826975)) (lf 3375445)) (node (node (lf 1400995) (lf 7822239234749645635624) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 140749434142732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1049465172316979368) (lf 116561319952468)) (node (node (lf 1400875) (lf 7379562416274619760686) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 140753864130580) (lf 131405666967755) (lf 131405666967755)) (lf 9224480056519836713138) (lf 927848737836482614)))) (node (node (node (node (lf 1597575) (lf 918844288233209928) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 8265042165009354391606) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223433) (lf 8707664933691781955620) (lf 6510223433) (lf 6510223433)) (lf 1693419988264484920)) (node (node (lf 909820593553129611) (lf 918829991159496750) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 93696104730989123407855654) (lf 14160363532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901705) (lf 103366038798384) (lf 8120901705) (lf 8120901705)) (lf 3309861)) (node (node (lf 12416376981) (lf 7822239229252087496734) (lf 12416376981) (lf 12416376981)) (node (lf 140200686117047) (lf 1153019370268934152) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925315) (lf 1153049060304551992) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 100617059360903) (lf 9371873823335123632168) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 747675606690611214) (lf 128107132035271) (lf 128107132035271)) (lf 7315497005) (lf 1144003926154002462))) (node (node (node (lf 10000343173) (lf 954876383787122766) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 7600959383852160712768) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1153035864822644772) (lf 1728595) (lf 1728595)) (lf 141304358985975)) (node (node (lf 113809185431687) (lf 1008911879311720512) (lf 113809185431687) (lf 113809185431687)) (node (lf 9076653869361651925158) (lf 122607492284464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 882809985133166640) (lf 1826971) (lf 1826971)) (lf 3408183)) (node (node (lf 1269899) (lf 7600977379558972555294) (lf 1269899) (lf 1269899)) (node (lf 4362543153) (lf 801730896981164044) (lf 4362543153) (lf 4362543153)) (node (lf 15638241445) (lf 1153049060707205182) (lf 15638241445) (lf 15638241445)) (lf 3375485)) (node (node (lf 57728185999399) (lf 9371765739143089799212) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893214411) (lf 140753864081422) (lf 13893214411) (lf 13893214411)) (lf 140203773485231) (lf 107213658980392))) (node (node (node (lf 13355835527) (lf 783713206245113886) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 9371954901322555981888) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 8560118003799113007142) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304291655872)) (node (node (lf 7600842271574514024582) (lf 1008922874427998292) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953526455) (lf 134154580066360) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 1071986461069115440) (lf 15101305037) (lf 15101305037)) (lf 3424585)) (node (node (lf 999903581552459918) (lf 6715389554328785485864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115943859833552900) (lf 97859890708492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1153052360450097232) (lf 15503777959) (lf 15503777959)) (lf 92368640737315)) (node (node (lf 128105521160359) (lf 9371864818334892130348) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132676) (lf 1153019371074240532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315726385) (lf 918841538044854318))) (node (node (node (lf 11342520453) (lf 927833891879370792) (lf 11342520453) (lf 11342520453)) (node (lf 133602945163411) (lf 927853681478058060) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777815) (lf 7674647268860702900266) (lf 1777815) (lf 1777815)) (lf 3260685)) (node (node (lf 1220741) (lf 7379472335485979164702) (lf 1220741) (lf 1220741)) (node (lf 69823350956087) (lf 639585917098639368) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764496) (lf 1153049059901898802) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490133)) (node (node (lf 88255274378863047984037892) (lf 7527136365566029725736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181639) (lf 134152767078412) (lf 13893181639) (lf 13893181639)) (lf 7449960491) (lf 13087408248)) (node (node (lf 129204361732267) (lf 7822338317239982850094) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967695) (lf 1153012775078117412) (lf 131405666967695) (lf 131405666967695)) (lf 134706416615636) (lf 1008913531129298998))))) (node (node (node (node (node (lf 90117) (lf 918839888039215168) (lf 90117) (lf 90117)) (node (lf 1053936882281627786) (lf 9371954891426951331886) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092016033906830) (lf 8707628904894762926116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147447)) (node (node (lf 13490266249) (lf 819749699845537836) (lf 13490266249) (lf 13490266249)) (node (lf 1089971177395601554) (lf 9371954907919625748556) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826967) (lf 8707691958588081111082) (lf 1826967) (lf 1826967)) (lf 3227925)) (node (node (lf 3691241495) (lf 9371720695450234617886) (lf 3691241495) (lf 3691241495)) (node (lf 4228309023) (lf 1153011673687425032) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 855787295641944120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391835)) (node (node (lf 8412490009117514285188) (lf 7600959370658021179432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 140750239547404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846282987) (lf 819744752982736926))) (node (node (node (lf 1597587) (lf 109964249989192) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 8265060179407863906358) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858284177) (lf 8707691955289546227748) (lf 114912858284177) (lf 114912858284177)) (lf 17114816747)) (node (node (lf 1207006484530044932) (lf 900819990696493110) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 101717107957911) (lf 116008006582286) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843417) (lf 140749434142768) (lf 1843417) (lf 1843417)) (lf 3162411)) (node (node (lf 14564139145) (lf 7527136360068471586846) (lf 14564139145) (lf 14564139145)) (node (lf 140200551833775) (lf 8707908112678497615880) (lf 140200551833775) (lf 140200551833775)) (node (lf 8929278100447367282850) (lf 140753864425528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3482023)) (node (node (lf 8486322021408760414342) (lf 9371954888128416448552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 1071934784022118414) (lf 128106595131529) (lf 128106595131529)) (lf 1067481769849749676) (lf 878301994170105896))) (node (node (node (lf 13221798021) (lf 1008922877850550356) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 7600977398250670227520) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728707) (lf 1099008062457217060) (lf 1728707) (lf 1728707)) (lf 141304358887615)) (node (node (lf 113810124955787) (lf 954873081829687368) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515577) (lf 127557509644336) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 134153572483120) (lf 1663131) (lf 1663131)) (lf 3506491)) (node (node (lf 12617728148) (lf 7822347315643144585246) (lf 12617728148) (lf 12617728148)) (node (lf 141300197728441) (lf 1062939679260966924) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 8707908145663846449220) (lf 16443547813) (lf 16443547813)) (lf 3506557)) (node (node (lf 31338833158153) (lf 8265006130714777223212) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921925) (lf 1153012774004375572) (lf 44535388921925) (lf 44535388921925)) (lf 1144045712696983726) (lf 900814494413422636))) (node (node (node (lf 1188972292462395396) (lf 927828394321231902) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1071961176664260750) (lf 918844283200045128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 974937) (lf 1153051258119880742) (lf 974937) (lf 974937)) (lf 3293443)) (node (node (lf 13959831694) (lf 139647641436280) (lf 13959831694) (lf 13959831694)) (node (lf 172627486720042) (lf 140751650029648) (lf 172627486720042) (lf 172627486720042)) (node (lf 794719) (lf 17181868080) (lf 794719) (lf 794719)) (lf 3457357)) (node (node (lf 19328139328) (lf 7822194198753371848744) (lf 19328139328) (lf 19328139328)) (node (lf 117111478853765) (lf 129749620228108) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047028777) (lf 1099009166532264040) (lf 7047028777) (lf 7047028777)) (lf 100066498052150)) (node (node (lf 128105521160329) (lf 8265096202707324796972) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472298815684) (lf 1153025968144105492) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1657384043480219696) (lf 107214061633582)))) (node (node (node (node (lf 1138821) (lf 954870336271843392) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 7822284278442500816950) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465229) (lf 828752495148138532) (lf 5436465229) (lf 5436465229)) (lf 17114783987)) (node (node (lf 2885787659) (lf 927836090902626348) (lf 2885787659) (lf 2885787659)) (node (lf 3825508373) (lf 1008919574282502222) (lf 3825508373) (lf 3825508373)) (node (lf 9076798002143725928598) (lf 1153029268155433002) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3473695)) (node (node (lf 1499287) (lf 7527055295275178770462) (lf 1499287) (lf 1499287)) (node (lf 8523341855) (lf 1153012773199069192) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 1153025970560024632) (lf 1876163) (lf 1876163)) (lf 3408225)) (node (node (lf 88858040197222780681601030) (lf 9371846801737359360040) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 140753326931980) (lf 57729259970569) (lf 57729259970569)) (lf 15772246187) (lf 918841536971112478))) (node (node (node (lf 1409359877) (lf 954875284275494988) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674276) (lf 8265096208204882935862) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085556881) (lf 1062952877159186468) (lf 123709085556881) (lf 123709085556881)) (lf 3113052)) (node (node (lf 43433863667727) (lf 1008906381753581622) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505339063) (lf 1062965521542905892) (lf 135802505339063) (lf 135802505339063)) (node (lf 680011) (lf 1062950674377408560) (lf 680011) (lf 680011)) (lf 3326251)) (node (node (lf 972878684649324680) (lf 864777997927317534) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1144019871287656622) (lf 738671705165299724) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047258149) (lf 1071986466303623276) (lf 7047258149) (lf 7047258149)) (lf 3408249)) (node (node (lf 31338833174565) (lf 7084369473998944649260) (lf 31338833174565) (lf 31338833174565)) (node (lf 7969930299079227113608) (lf 1153019370671587342) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1957999) (lf 918826693899681832))) (node (node (node (lf 2617319431) (lf 123158389522528) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 7822347334334842257472) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544200349672429731908) (lf 1153014974235623462) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 9445881521099733975230)) (node (node (lf 113811198697607) (lf 954875280852942924) (lf 113811198697607) (lf 113811198697607)) (node (lf 66524816023607) (lf 16375341104) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321749) (lf 1071971067906097200) (lf 6510321749) (lf 6510321749)) (lf 3408193)) (node (node (lf 14765490324) (lf 8265096195010743402526) (lf 14765490324) (lf 14765490324)) (node (lf 565315) (lf 93461709930508) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1153051260133146692) (lf 16040927463) (lf 16040927463)) (lf 3408255)) (node (node (lf 57728186064937) (lf 7822320301741961707564) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947140) (lf 801722100888240148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449976937) (lf 1008900885470511148))) (node (node (node (lf 1188989886728839172) (lf 1144001176435408926) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 3288703017) (lf 927851482454802504) (lf 3288703017) (lf 3288703017)) (node (lf 679959) (lf 103365501911082) (lf 679959) (lf 679959)) (lf 3227913)) (node (node (lf 12013723795) (lf 7084306415907579953182) (lf 12013723795) (lf 12013723795)) (node (lf 12886450348) (lf 134156257165395) (lf 12886450348) (lf 12886450348)) (node (lf 1843423) (lf 855787295239290930) (lf 1843423) (lf 1843423)) (lf 3440975)) (node (node (lf 417827) (lf 783718702192640040) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 936846584397053964) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108541542600) (lf 1153052362329145452) (lf 128108541542600) (lf 128108541542600)) (lf 109964250185800)) (node (node (lf 8560118005452542083208) (lf 1144008871808794668) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100948774286038799349235726) (lf 1099008061383475220) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846348531) (lf 900827140072210486)))) (node (node (node (node (lf 1138823) (lf 107215269593152) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 7527172402059630149686) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 1062939679261065252) (lf 53331750395977) (lf 53331750395977)) (lf 16577781943)) (node (node (lf 13624270987) (lf 819750799357165614) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930803) (lf 1144030862041350228) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901717) (lf 1153051258388316202) (lf 8120901717) (lf 8120901717)) (lf 3277089)) (node (node (lf 12282224791) (lf 9371729702649489375262) (lf 12282224791) (lf 12282224791)) (node (lf 69823216607263) (lf 134149545787400) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892547) (lf 1153035866164822072) (lf 1892547) (lf 1892547)) (lf 3514795)) (node (node (lf 100617059377319) (lf 918826691014000680) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 738668407435853838) (lf 114912455614661) (lf 114912455614661)) (lf 893005) (lf 1008913529518686238))) (node (node (node (lf 4630618117) (lf 112158239719491) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349391) (lf 9371954895824997842998) (lf 26941189349391) (lf 26941189349391)) (node (lf 1008921229322190992) (lf 1153029267752779812) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1720444884563509310)) (node (node (lf 113809185431691) (lf 918839886764146752) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802505322675) (lf 140752454991910) (lf 135802505322675) (lf 135802505322675)) (node (lf 1810635) (lf 127555966140464) (lf 1810635) (lf 1810635)) (lf 3391797)) (node (node (lf 253979) (lf 8265042151815214858270) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 140747420631052) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 8560172060188781084734) (lf 15906709733) (lf 15906709733)) (lf 3506553)) (node (node (lf 26940786663433) (lf 7822239236948668891180) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443753096) (lf 8781713106670514438158) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8523735087) (lf 954870334661230632))) (node (node (node (lf 13355786375) (lf 139651063988344) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 954868682172563520) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771093) (lf 140748628820006) (lf 134704738771093) (lf 134704738771093)) (lf 141304358772929)) (node (node (lf 7600842263877932630150) (lf 1008919575893114958) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639529) (lf 134154580017202) (lf 8120639529) (lf 8120639529)) (node (lf 761941) (lf 1071984262045827120) (lf 761941) (lf 761941)) (lf 3227973)) (node (node (lf 105014032031887) (lf 9371954882630858309662) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 1062942977795899404) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1153049061915164752) (lf 16040911047) (lf 16040911047)) (lf 3539327)) (node (node (lf 92919941079177) (lf 7600977387255553949740) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 140747420860436) (lf 130306155323589) (lf 130306155323589)) (lf 7449944113) (lf 819750800632234030))) (node (node (node (lf 13490004103) (lf 864783497096069160) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 1144024264971583560) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 134151827488810) (lf 1827033) (lf 1827033)) (lf 3178765)) (node (node (lf 1243039678052057092) (lf 756691606870229022) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362592287) (lf 17181868243) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 8560226096787239862322) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 1466531) (lf 8264961092519480180776) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 936849882931986444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108541313192) (lf 123156242235488)) (node (node (lf 3154485291) (lf 9371810776238875213870) (lf 3154485291) (lf 3154485291)) (node (lf 114912858300559) (lf 747687701318516772) (lf 114912858300559) (lf 114912858300559)) (lf 134706416615636) (lf 954863187500105782)))) (node (node (node (node (lf 1204363) (lf 927851487487967304) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 900819989085880374) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858317001) (lf 1098976176619536420) (lf 114912858317001) (lf 114912858317001)) (lf 1693419988264353848)) (node (node (lf 1206988890263601156) (lf 954858788178526254) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93696104730989123407855638) (lf 116010422517772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 936846584397054000) (lf 15101272277) (lf 15101272277)) (lf 3162407)) (node (node (lf 12416376969) (lf 8264961087021922041886) (lf 12416376969) (lf 12416376969)) (node (lf 106115691307167) (lf 8560117987306438590472) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925283) (lf 8781713129760258621496) (lf 1925283) (lf 1925283)) (lf 3342703)) (node (node (lf 127005875364007) (lf 8265096200508301541416) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 765690005200125966) (lf 114912455614601) (lf 114912455614601)) (lf 130307900154029) (lf 1144021518340046878))) (node (node (node (lf 11074084997) (lf 1008919579315667022) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 7822320312737077985344) (lf 61026184060943) (lf 61026184060943)) (node (lf 696403) (lf 8707908128071660404772) (lf 696403) (lf 696403)) (lf 141304358985967)) (node (node (lf 96217938927759) (lf 105562780926016) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651925142) (lf 122607894986800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 1044939574134423600) (lf 1728715) (lf 1728715)) (lf 3424567)) (node (node (lf 10671579283) (lf 7822338308443889827870) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047669808) (lf 828752495148040204) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 1099008064202047550) (lf 16443613413) (lf 16443613413)) (lf 3391869)) (node (node (lf 57727112241161) (lf 7379562415175108132908) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 738671705970737172) (lf 13758980235) (lf 13758980235)) (lf 140203773452463) (lf 819749701120606252))) (node (node (node (lf 11208417415) (lf 819742003264143390) (lf 11208417415) (lf 11208417415)) (node (lf 131404458745999) (lf 1144019866925072448) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406036) (lf 1153022670817132582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304291655872)) (node (node (lf 114908697059465) (lf 116557897203796) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639145) (lf 140752455139384) (lf 12416639145) (lf 12416639145)) (node (lf 1843421) (lf 134156257165360) (lf 1843421) (lf 1843421)) (lf 3457353)) (node (node (lf 999903581552427150) (lf 7084324435803647606824) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117111747322053) (lf 101158828245004) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 140753864622160) (lf 1908841) (lf 1908841)) (lf 92368640958504)) (node (node (lf 128104447402121) (lf 7822347323339725979692) (lf 128104447402121) (lf 128104447402121)) (node (lf 990906280989769924) (lf 8707691946493453205524) (lf 990906280989769924) (lf 990906280989769924)) (lf 7315529777) (lf 954870335063883822))) (node (node (node (lf 13490004101) (lf 954855489643642920) (lf 13490004101) (lf 13490004101)) (node (lf 100067571941522) (lf 8265096220299510841420) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728711) (lf 8707664936990316838954) (lf 1728711) (lf 1728711)) (lf 3293453)) (node (node (lf 1745045) (lf 7527046288075924013086) (lf 1745045) (lf 1745045)) (node (lf 35738356146207) (lf 1153002877594271752) (lf 35738356146207) (lf 35738356146207)) (node (lf 1153045214564942040) (lf 1099008063396741170) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359063)) (node (node (lf 95119098552453) (lf 7822284270745919422504) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 140749836845068) (lf 15503794375) (lf 15503794375)) (lf 16040960235) (lf 139651064135806)) (node (node (lf 129204227498123) (lf 927837188803641390) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092566125297862) (lf 765702099828031524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 134706416615636) (lf 107214598504502))))) (node (node (node (node (node (lf 90119) (lf 918841539252813888) (lf 90119) (lf 90119)) (node (lf 1053937981793255562) (lf 1144009971320422446) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712209) (lf 1098971778572959780) (lf 1712209) (lf 1712209)) (lf 7986896951)) (node (node (lf 7379454313395251101828) (lf 864785696119324716) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3825623077) (lf 1144026463994839116) (lf 3825623077) (lf 3825623077)) (node (lf 2023623) (lf 1098979475557122090) (lf 2023623) (lf 2023623)) (lf 3359007)) (node (node (lf 1237139) (lf 6715398556030482104350) (lf 1237139) (lf 1237139)) (node (lf 8523341879) (lf 747672308155727880) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 134153036562488) (lf 1892581) (lf 1892581)) (lf 3490139)) (node (node (lf 1026913085091496068) (lf 7822320299542938452008) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1646665) (lf 140751447654412) (lf 1646665) (lf 1646665)) (lf 16040943819) (lf 864780749256523806))) (node (node (node (lf 7158066364012550996100) (lf 1144024269602144328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103365704237220) (lf 918834387595395126) (lf 103365704237220) (lf 103365704237220)) (node (lf 123709085573265) (lf 1098979475154468900) (lf 123709085573265) (lf 123709085573265)) (lf 139654823035114)) (node (node (lf 1171471) (lf 918834389206007862) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 140752454844436) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777865) (lf 103366441500720) (lf 1777865) (lf 1777865)) (lf 3195179)) (node (node (lf 101165137297544) (lf 7600923336363444011038) (lf 101165137297544) (lf 101165137297544)) (node (lf 140200551833759) (lf 1153049057083326472) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 134153170812990) (lf 1876069) (lf 1876069)) (lf 3506545)) (node (node (lf 8486322024707295297670) (lf 1144006672785539112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668971721) (lf 134149948440590) (lf 128107668971721) (lf 128107668971721)) (lf 130307833036972) (lf 878307491728326696))) (node (node (node (lf 882795696851320965) (lf 116561319755860) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 61027123585063) (lf 7822338327135587500096) (lf 61027123585063) (lf 61027123585063)) (node (lf 1990867) (lf 1153051257985663012) (lf 1990867) (lf 1990867)) (lf 140204578889919)) (node (node (lf 113811198697611) (lf 1008916277358231624) (lf 113811198697611) (lf 113811198697611)) (node (lf 4362543159) (lf 129756532932656) (lf 4362543159) (lf 4362543159)) (node (lf 2056347) (lf 140750642249776) (lf 2056347) (lf 2056347)) (lf 3522875)) (node (node (lf 14765211796) (lf 8265069173412979130398) (lf 14765211796) (lf 14765211796)) (node (lf 106115624304824) (lf 1071946878649925644) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 1099005865581412420) (lf 15369543845) (lf 15369543845)) (lf 3539325)) (node (node (lf 57728185999397) (lf 864785694508711980) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 8707628896098669903892) (lf 59928551710789) (lf 59928551710789)) (lf 1076488969238724782) (lf 918828892922937388))) (node (node (node (lf 1188989884648439812) (lf 954849992085504030) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664227982) (lf 9371864833728054919240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 729111) (lf 140753864278054) (lf 729111) (lf 729111)) (lf 3514795)) (node (node (lf 13959831688) (lf 6346436652957855711262) (lf 13959831688) (lf 13959831688)) (node (lf 172627486720026) (lf 1062977062656868435) (lf 172627486720026) (lf 172627486720026)) (node (lf 778319) (lf 8707691962986127622194) (lf 778319) (lf 778319)) (lf 3490125)) (node (node (lf 303139) (lf 8264916056523206393896) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 130849266073612) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500509225) (lf 1153052362060709992) (lf 66527500509225) (lf 66527500509225)) (lf 107214598701110)) (node (node (lf 828755251310133384) (lf 954857687056285740) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 1153035863748902932) (lf 1695823) (lf 1695823)) (lf 16577896691) (lf 1144009973803499566)))) (node (node (node (node (lf 1204357) (lf 1008911880586788928) (lf 1204357) (lf 1204357)) (node (lf 59926672416811) (lf 8265006136212335362102) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 103365099257892) (lf 53331750412361) (lf 53331750412361)) (lf 16577880247)) (node (node (lf 2885804043) (lf 1008900884195442732) (lf 2885804043) (lf 2885804043)) (node (lf 169328549183524) (lf 1144027563506466894) (lf 169328549183524) (lf 169328549183524)) (node (lf 1777753) (lf 1153035865225297962) (lf 1777753) (lf 1777753)) (lf 3490079)) (node (node (lf 10671546515) (lf 7822203200455068467230) (lf 10671546515) (lf 10671546515)) (node (lf 34638307647519) (lf 1153014972222357512) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 8560172056890246201400) (lf 1876131) (lf 1876131)) (lf 3440993)) (node (node (lf 88859811120685952419553314) (lf 7600977385056530694184) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99135754527527676485877828) (lf 17181868044) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1941613) (lf 927848736225869854))) (node (node (node (lf 4630585349) (lf 1008918477656555596) (lf 4630585349) (lf 4630585349)) (node (lf 129754989961380) (lf 954863184614424630) (lf 129754989961380) (lf 129754989961380)) (node (lf 123709085524113) (lf 134153036398628) (lf 123709085524113) (lf 123709085524113)) (lf 25502253148)) (node (node (lf 9961448981879698046982) (lf 100065222787126) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107859607) (lf 1062972118612672548) (lf 101717107859607) (lf 101717107859607)) (node (lf 614427) (lf 134152767078448) (lf 614427) (lf 614427)) (lf 3178801)) (node (node (lf 118759605059720) (lf 9371810767442782191646) (lf 118759605059720) (lf 118759605059720)) (node (lf 1144019871287656606) (lf 81367081844748) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693637) (lf 134156257820780) (lf 7315693637) (lf 7315693637)) (lf 3424633)) (node (node (lf 22542605918217) (lf 7379517379178834346028) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 8560117990604973473806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960527) (lf 918841537642201128))) (node (node (node (lf 2617368583) (lf 1144037461594194016) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 8265069192104676802624) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762089264516544363790356) (lf 828753594659766310) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445881521099197104318)) (node (node (lf 113811198828687) (lf 1008918476381487180) (lf 113811198828687) (lf 113811198828687)) (node (lf 66524279136297) (lf 17180549168) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321741) (lf 134154377887792) (lf 6510321741) (lf 6510321741)) (lf 3440961)) (node (node (lf 1302559) (lf 954849990474891294) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 801734195516096524) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 140753864523844) (lf 16577798375) (lf 16577798375)) (lf 3441023)) (node (node (lf 57727649128457) (lf 8265042159511796252716) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 828743699055116308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7449976913) (lf 1008913530458210348))) (node (node (node (lf 9731907719) (lf 774711504548495400) (lf 9731907719) (lf 9731907719)) (node (lf 4362477613) (lf 8265096218100487585864) (lf 4362477613) (lf 4362477613)) (node (lf 974919) (lf 855777391849898026) (lf 974919) (lf 974919)) (lf 3260681)) (node (node (lf 12013756563) (lf 7379454321087469649950) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 134156258009196) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 1071960077353467954) (lf 1827023) (lf 1827023)) (lf 3457359)) (node (node (lf 1351843) (lf 7379517376979811090472) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 1062947375842476044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541542568) (lf 140753864851564) (lf 128108541542568) (lf 128108541542568)) (lf 112163273441356)) (node (node (lf 1044936279962468488) (lf 7084369475098456277038) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929465358) (lf 1153051256911921172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880243) (lf 918834390481076278)))) (node (node (node (node (lf 1204359) (lf 1144019869408149568) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 7600959378354602573878) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 134151424835620) (lf 5436448841) (lf 5436448841)) (lf 1144050111280365750)) (node (node (lf 11476885643) (lf 864786795630952494) (lf 11476885643) (lf 11476885643)) (node (lf 34638307680295) (lf 116009482878988) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288969) (lf 140753864310826) (lf 6510288969) (lf 6510288969)) (lf 3178789)) (node (node (lf 12282159239) (lf 7084369466302363254814) (lf 12282159239) (lf 12282159239)) (node (lf 106115691372719) (lf 140746615554056) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892515) (lf 8707908139066776682552) (lf 1892515) (lf 1892515)) (lf 3162467)) (node (node (lf 96218610196615) (lf 9371864816135868874792) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147973) (lf 1098968478561632270) (lf 128106595147973) (lf 128106595147973)) (lf 892973) (lf 89620801847326))) (node (node (node (lf 2483200005) (lf 112163273244748) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060971) (lf 1144014369366933558) (lf 61026184060971) (lf 61026184060971)) (node (lf 1008921229322158224) (lf 8560226089090658467876) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1720444884026638398)) (node (node (lf 87420906365063) (lf 927847086018904128) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015642742935) (lf 134154579951658) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 129754989428784) (lf 2056413) (lf 2056413)) (lf 3424565)) (node (node (lf 1302683) (lf 900806794946347038) (lf 1302683) (lf 1302683)) (node (lf 4362592313) (lf 765702099425329164) (lf 4362592313) (lf 4362592313)) (node (lf 16443580645) (lf 8707908142365311565886) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 57727649128487) (lf 8264961094718503436332) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 1099008060980822030) (lf 1663051) (lf 1663051)) (lf 7449731119) (lf 1008898686447255592))) (node (node (node (lf 10134610055) (lf 756691608480841758) (lf 10134610055) (lf 10134610055)) (node (lf 105015105872015) (lf 9371900858127027437632) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470204565) (lf 1098976176753754150) (lf 134704470204565) (lf 134704470204565)) (lf 17249059040)) (node (node (lf 7600842271574581174410) (lf 113259362320462) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 66524816023593) (lf 140752455090226) (lf 66524816023593) (lf 66524816023593)) (node (lf 761933) (lf 134155988697136) (lf 761933) (lf 761933)) (lf 3342661)) (node (node (lf 999886538786652302) (lf 1144001175227400222) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412161093) (lf 134151827439628) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 8781713142954398154832) (lf 16040911015) (lf 16040911015)) (lf 89620802043934)) (node (node (lf 128104447402149) (lf 8265060173910305767468) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960662733) (lf 8707664924895688933396) (lf 130306960662733) (lf 130306960662733)) (lf 7449747505) (lf 878307492130979886))) (node (node (node (lf 110512261111943) (lf 900812294115098664) (lf 110512261111943) (lf 110512261111943)) (node (lf 450611) (lf 7822347340931912024140) (lf 450611) (lf 450611)) (node (lf 1777863) (lf 140748897255466) (lf 1777863) (lf 1777863)) (lf 3195149)) (node (node (lf 1220755) (lf 9371702681051725103134) (lf 1220755) (lf 1220755)) (node (lf 8523358271) (lf 17181868255) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 8781587025672157134898) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424597)) (node (node (lf 1351717) (lf 819747499211669544) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1044936275599491084) (lf 1630279) (lf 1630279)) (lf 128108407095464) (lf 123158389719136)) (node (node (lf 90068884478223274941366282) (lf 7527172397661583638574) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405666967751) (lf 6789149506826970382372) (lf 131405666967751) (lf 131405666967751)) (lf 16443654372) (lf 954870335600754742)))) (node (node (node (node (lf 1335435) (lf 954873085252239432) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 9371846809433940754486) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573325) (lf 1153019372147982372) (lf 123709085573325) (lf 123709085573325)) (lf 13872496543862660726840)) (node (node (lf 1207006482449645572) (lf 1008901983707070510) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407757334) (lf 116010825220108) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 1044932977064558640) (lf 14564368585) (lf 14564368585)) (lf 3227943)) (node (node (lf 12416360585) (lf 819742001653530654) (lf 12416360585) (lf 12416360585)) (node (lf 140200686117039) (lf 1153022668803866632) (lf 140200686117039) (lf 140200686117039)) (node (lf 1990851) (lf 1099008063799394360) (lf 1990851) (lf 1990851)) (lf 3375473)) (node (node (lf 6715398561535624495238) (lf 954855488033030184) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595147913) (lf 801718802353356814) (lf 128106595147913) (lf 128106595147913)) (lf 130307497500845) (lf 774711505823563816))) (node (node (node (lf 13221568645) (lf 113262784872526) (lf 13221568645) (lf 13221568645)) (node (lf 34637770743847) (lf 8265042170506912530496) (lf 34637770743847) (lf 34637770743847)) (node (lf 942163) (lf 1099005863433928740) (lf 942163) (lf 942163)) (lf 141304358985919)) (node (node (lf 113810124972175) (lf 1144019868133081152) (lf 113810124972175) (lf 113810124972175)) (node (lf 9076626847213796245654) (lf 14161510448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1062953972912341040) (lf 2056403) (lf 2056403)) (lf 3359035)) (node (node (lf 10671579275) (lf 8265060166213724373022) (lf 10671579275) (lf 10671579275)) (node (lf 106115691421881) (lf 103365099159564) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676933) (lf 1153051259730493502) (lf 15906676933) (lf 15906676933)) (lf 3416479)) (node (node (lf 31339370061861) (lf 7527136367765052981292) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893197963) (lf 8707601874500905631764) (lf 13893197963) (lf 13893197963)) (lf 131407143362735) (lf 878301994438541356))) (node (node (node (lf 13356032135) (lf 864777999537930270) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 7600977402648716738632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 1153029267886997542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248813248)) (node (node (lf 9731948680) (lf 1144030863249358932) (lf 9731948680) (lf 9731948680)) (node (lf 12953526441) (lf 134154580115518) (lf 12953526441) (lf 12953526441)) (node (lf 14832804045) (lf 140753326932016) (lf 14832804045) (lf 14832804045)) (lf 3490121)) (node (node (lf 8191210140077751713934) (lf 7379472340983537303592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 12616859660) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032805) (lf 8781713156148537688168) (lf 8121032805) (lf 8121032805)) (lf 94568939913260)) (node (node (lf 101716168319113) (lf 8265069181109560524844) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062963875027697860) (lf 1098979474080727060) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7047094321) (lf 1008901984982138926))) (node (node (node (lf 11342585993) (lf 1008898685172187176) (lf 11342585993) (lf 11342585993)) (node (lf 133053122240674) (lf 954875279242330188) (lf 133053122240674) (lf 133053122240674)) (node (lf 2023635) (lf 1098976177022189610) (lf 2023635) (lf 2023635)) (lf 3326221)) (node (node (lf 14295408773) (lf 7822194193255813709854) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956079) (lf 6125057697579801018376) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214564942032) (lf 1153051258925187122) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424599)) (node (node (lf 125905692598437) (lf 8265006128515753967656) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 129754989428748) (lf 13490512007) (lf 13490512007)) (lf 16846266603) (lf 756694358199435294)) (node (node (lf 783720904639398026) (lf 954858786567913518) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8191291231262545068174) (lf 6567806592340562624548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443539668) (lf 1144014371850010678))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927848738507571264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 7379562420672666271798) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 1153014974101405732) (lf 44535523156041) (lf 44535523156041)) (lf 8523800631)) (node (node (lf 1138699) (lf 900814493138354220) (lf 1138699) (lf 1138699)) (node (lf 3825623061) (lf 8265096221399022469198) (lf 3825623061) (lf 3825623061)) (node (lf 1630359) (lf 1153022671085568042) (lf 1630359) (lf 1630359)) (lf 3408159)) (node (node (lf 1302679) (lf 7084333437505344225310) (lf 1302679) (lf 1302679)) (node (lf 4228243487) (lf 6789149491433807593480) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 8560145035292481929272) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 1026915284114751620) (lf 8265042157312772997160) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 140753058463756) (lf 40136939708425) (lf 40136939708425)) (lf 16040943787) (lf 878307491057238046))) (node (node (node (lf 1089541) (lf 927853686511222860) (lf 1089541) (lf 1089541)) (node (lf 129753983303844) (lf 9371864823832450269238) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085556937) (lf 1153022670682914852) (lf 123709085556937) (lf 123709085556937)) (lf 25502253148)) (node (node (lf 43432789794827) (lf 927841588460765238) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015777091751) (lf 116009482977316) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 936849882931986480) (lf 761931) (lf 761931)) (lf 3244331)) (node (node (lf 118757323341960) (lf 7822284265248361283614) (lf 118757323341960) (lf 118757323341960)) (node (lf 140200551768223) (lf 1153051256106614792) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315726437) (lf 1062977068025610344) (lf 7315726437) (lf 7315726437)) (lf 3252619)) (node (node (lf 1384489) (lf 7822203208151649861676) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 140747018207246) (lf 128107132035209) (lf 128107132035209)) (lf 1067481769849749676) (lf 900812289282998307))) (node (node (node (lf 1105927) (lf 1144030866671910996) (lf 1105927) (lf 1105927)) (node (lf 61027123585039) (lf 8265060184905422045248) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728659) (lf 140753864261668) (lf 1728659) (lf 1728659)) (lf 140204578824383)) (node (node (lf 96217938911367) (lf 109960827437128) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825655849) (lf 16375242800) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956932425629850) (lf 1044949469739221040) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935)) (node (node (lf 120958896783508) (lf 927828392710619166) (lf 120958896783508) (lf 120958896783508)) (node (lf 140750441922744) (lf 134151424737292) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 8781713136357328388164) (lf 7047274535) (lf 7047274535)) (lf 3359103)) (node (node (lf 57727112224777) (lf 7527172396562072010796) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 1098971777499217940) (lf 59928820162629) (lf 59928820162629)) (lf 1144045712696787118) (lf 954857689941966892))) (node (node (node (lf 9740205152082650513412) (lf 1008893187614048286) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737416622121) (lf 7822347338732888768584) (lf 35737416622121) (lf 35737416622121)) (node (lf 680007) (lf 801734195516145706) (lf 680007) (lf 680007)) (lf 3178761)) (node (node (lf 3422724115) (lf 6420223629252828135454) (lf 3422724115) (lf 3422724115)) (node (lf 172627486654490) (lf 1071984262045827155) (lf 172627486654490) (lf 172627486654490)) (node (lf 1040479) (lf 1098979476093993010) (lf 1040479) (lf 1040479)) (lf 3359055)) (node (node (lf 319523) (lf 774711502937882664) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 16374956044) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608430249) (lf 140753864818792) (lf 128108608430249) (lf 128108608430249)) (lf 105564056191040)) (node (node (lf 1044936279962468516) (lf 9371900847131911159852) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028331806735) (lf 1099005862360186900) (lf 61028331806735) (lf 61028331806735)) (lf 16846332147) (lf 864791194952532022)))) (node (node (node (node (lf 1335429) (lf 1008913531800387648) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 864791192066850870) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 936838887815643172) (lf 5436465225) (lf 5436465225)) (lf 17114783975)) (node (node (lf 10403045515) (lf 94567664648236) (lf 10403045515) (lf 10403045515)) (node (lf 169328549183508) (lf 1008922872817385556) (lf 169328549183508) (lf 169328549183508)) (node (lf 6510288981) (lf 1153049059365027882) (lf 6510288981) (lf 6510288981)) (lf 3211553)) (node (node (lf 12282159251) (lf 8264925058224903012382) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672815) (lf 828737101985349640) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925351) (lf 8560226100085774745656) (lf 1925351) (lf 1925351)) (lf 3473761)) (node (node (lf 88859811084653856798556166) (lf 7822338313941447966760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877768) (lf 666610813397794830) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 893035) (lf 954870333990141982))) (node (node (node (lf 1409392645) (lf 1008918479804039244) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 9371900852629469298742) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 1098982773689401380) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2089087)) (node (node (lf 87420906365067) (lf 1144014370574942262) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669479) (lf 134154579902500) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955020955674) (lf 140749836845104) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3211569)) (node (node (lf 118759605043336) (lf 7600959365160463040542) (lf 118759605043336) (lf 118759605043336)) (node (lf 1144019871287591070) (lf 1062930883167813644) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7315693605) (lf 140753327587436) (lf 7315693605) (lf 7315693605)) (lf 3449251)) (node (node (lf 57727112241189) (lf 7527091331768779194412) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 1153022669206519822) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449927759) (lf 927833893154439208))) (node (node (node (lf 9597689991) (lf 1144037463741677664) (lf 9597689991) (lf 9597689991)) (node (lf 105015105904783) (lf 927847084408291392) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544200349672429731860) (lf 1044926379994775590) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 9445881518900173848766)) (node (node (lf 6420178585566483398790) (lf 112159850692684) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362543145) (lf 17181696048) (lf 4362543145) (lf 4362543145)) (node (lf 794717) (lf 140751447654448) (lf 794717) (lf 794717)) (lf 3522881)) (node (node (lf 4228112399) (lf 9371900839435329765406) (lf 4228112399) (lf 4228112399)) (node (lf 1630403) (lf 828755793682972684) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 8707908152260916215888) (lf 15638257863) (lf 15638257863)) (lf 3473791)) (node (node (lf 57728185999369) (lf 900814491527741484) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323595) (lf 1062930883168043028) (lf 130306155323595) (lf 130306155323595)) (lf 7449976881) (lf 94568939716652))) (node (node (node (lf 92918464454791) (lf 783718703803252776) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362477609) (lf 9371900862525073948744) (lf 4362477609) (lf 4362477609)) (node (lf 974871) (lf 1044928579018031146) (lf 974871) (lf 974871)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 7822176178857304195102) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 140753326932051) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 134153036513330) (lf 2089183) (lf 2089183)) (lf 3490127)) (node (node (lf 1368227) (lf 7527091329569755938856) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 134152364376076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 140753864867950) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 113262785069134)) (node (node (lf 1044936279962452104) (lf 819750797746552878) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929432590) (lf 1153052356423565332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846315699) (lf 927841589735833654)))) (node (node (node (node (lf 1335431) (lf 1144021520621748288) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 7822320307239519846454) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223437) (lf 140748494602276) (lf 6510223437) (lf 6510223437)) (lf 1693419988264484952)) (node (node (lf 13624500363) (lf 900815592649981998) (lf 13624500363) (lf 13624500363)) (node (lf 93694038668630720082395158) (lf 122606552645644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120967257) (lf 828760191729549360) (lf 8120967257) (lf 8120967257)) (lf 3227941)) (node (node (lf 10134659209) (lf 7379517371482252951582) (lf 10134659209) (lf 10134659209)) (node (lf 106115691372703) (lf 1098976174740488200) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990891) (lf 1099005864776106040) (lf 1990891) (lf 1990891)) (lf 3309923)) (node (node (lf 127005338443943) (lf 927833890268758056) (lf 127005338443943) (lf 127005338443943)) (node (lf 110514274869385) (lf 1153011674090078222) (lf 110514274869385) (lf 110514274869385)) (lf 7315497005) (lf 107212987891742))) (node (node (node (lf 4630814725) (lf 1144026468625399884) (lf 4630814725) (lf 4630814725)) (node (lf 34637904994343) (lf 7527172407557188288576) (lf 34637904994343) (lf 34637904994343)) (node (lf 1008921229187940496) (lf 1098992669294198820) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 14093884494345342271550)) (node (node (lf 96216999387271) (lf 954868683783176256) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010591510958326464662) (lf 140752455024682) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 16376102960) (lf 1810587) (lf 1810587)) (lf 3359031)) (node (node (lf 1269907) (lf 9371846796239801221150) (lf 1269907) (lf 1269907)) (node (lf 4362592305) (lf 90163174998028) (lf 4362592305) (lf 4362592305)) (node (lf 15638241477) (lf 1099005865178759230) (lf 15638241477) (lf 15638241477)) (lf 3219847)) (node (node (lf 31338833174537) (lf 819749698234925100) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 1153051256509267982) (lf 5302231115) (lf 5302231115)) (lf 110621361574202983892762670) (lf 92369916461096))) (node (node (node (lf 11208351879) (lf 774706006990356510) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 1008911877701107776) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002018649834406084) (lf 1153019372282200102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17249059008)) (node (node (lf 7600842271574581174406) (lf 1144027564714475598) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 106115288719529) (lf 1062972119954849848) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305045) (lf 140753058463792) (lf 15101305045) (lf 15101305045)) (lf 3408201)) (node (node (lf 999903581552459926) (lf 6420241649148895789096) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 140748897206284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 1153051260938453072) (lf 16577781927) (lf 16577781927)) (lf 107212988088350)) (node (node (lf 101716168335497) (lf 918828890037256236) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306960629957) (lf 1098976175545794580) (lf 130306960629957) (lf 130306960629957)) (lf 7315726417) (lf 900827139535339566))) (node (node (node (lf 9731907717) (lf 918826692624613416) (lf 9731907717) (lf 9731907717)) (node (lf 417811) (lf 8265069198701746569292) (lf 417811) (lf 417811)) (node (lf 2023641) (lf 846774597889441834) (lf 2023641) (lf 2023641)) (lf 3244301)) (node (node (lf 14295408787) (lf 6715389548831227346974) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211743) (lf 140746615259144) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441489) (lf 1153035865762168882) (lf 141302345441489) (lf 141302345441489)) (lf 3473749)) (node (node (lf 3020234789) (lf 9371765736944066543656) (lf 3020234789) (lf 3020234789)) (node (lf 5302198343) (lf 1062950674377408524) (lf 5302198343) (lf 5302198343)) (lf 7315742763) (lf 10939924600)) (node (node (lf 96218878664843) (lf 9371846805035894243374) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858267791) (lf 8560036937906308562980) (lf 114912858267791) (lf 114912858267791)) (lf 16443654356) (lf 1008906383028650038)))) (node (node (node (node (lf 1597579) (lf 1008916278633300040) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 7600977392753112088630) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858316945) (lf 7674674287159932289060) (lf 114912858316945) (lf 114912858316945)) (lf 1693419987324829752)) (node (node (lf 1207006484530044938) (lf 95667176276014) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 105015777091763) (lf 129756532932620) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777877) (lf 1062947375842476080) (lf 1777877) (lf 1777877)) (lf 3309863)) (node (node (lf 14563844233) (lf 9371765731446508404766) (lf 14563844233) (lf 14563844233)) (node (lf 140200686117023) (lf 1153025967338799112) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990819) (lf 1153051259327840312) (lf 1990819) (lf 1990819)) (lf 3441009)) (node (node (lf 8486322024707362447522) (lf 9371900844932887904296) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035269) (lf 103363622862862) (lf 128107132035269) (lf 128107132035269)) (lf 130307833233612) (lf 878296496611885096))) (node (node (node (lf 11074183301) (lf 1144027568137027662) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 900825486644019264) (lf 25841409253391) (lf 25841409253391)) (node (lf 679955) (lf 1153049058962374692) (lf 679955) (lf 679955)) (lf 141304358953199)) (node (node (lf 113811198713999) (lf 918844284810657864) (lf 113811198713999) (lf 113811198713999)) (node (lf 9076653869361651826838) (lf 116011630624816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 134153169780784) (lf 1728667) (lf 1728667)) (lf 3391803)) (node (node (lf 12684845205) (lf 918821193455861790) (lf 12684845205) (lf 12684845205)) (node (lf 141300197744829) (lf 936838887815544844) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676901) (lf 140753864474686) (lf 15906676901) (lf 15906676901)) (lf 3441021)) (node (node (lf 26940786647049) (lf 7600923344060025405484) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 1098968478964285460) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773255855) (lf 864785697394393132))) (node (node (node (lf 7305658333200028598407) (lf 900806796556959774) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 7822338331533634011208) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 729171) (lf 8707908129171172032550) (lf 729171) (lf 729171)) (lf 3227907)) (node (node (lf 114358941237384) (lf 123154966970464) (lf 114358941237384) (lf 114358941237384)) (node (lf 105565532897448) (lf 140752455188542) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810645) (lf 134156391399472) (lf 1810645) (lf 1810645)) (lf 3375437)) (node (node (lf 6510092319) (lf 7527046293573482151976) (lf 6510092319) (lf 6510092319)) (node (lf 112713432342661) (lf 104457765781516) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032777) (lf 1099008067020619880) (lf 8121032777) (lf 8121032777)) (lf 95668451541038)) (node (node (lf 128105521160357) (lf 927836089292013612) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472298815690) (lf 1153022669609173012) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1657385143260479568) (lf 1008913530592428078))) (node (node (node (lf 13490069641) (lf 92368641392680) (lf 13490069641) (lf 13490069641)) (node (lf 1089971177395601554) (lf 9371900864724097204300) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728663) (lf 1153019372550635562) (lf 1728663) (lf 1728663)) (lf 3293455)) (node (node (lf 14295408773) (lf 8264916051025648255006) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 738665108900970504) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564909264) (lf 1153052358436831282) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490135)) (node (node (lf 774711505958748292) (lf 864783495485456424) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503843527) (lf 17181409292) (lf 15503843527) (lf 15503843527)) (lf 15906726091) (lf 774708756708950046)) (node (node (lf 1053937981860438178) (lf 9371900848231422787630) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8781650092566125297806) (lf 6789167521225479897124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2023543) (lf 900825489529700416))))))
set_option maxRecDepth 524288 in
private def p23398 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55c176832512d2139c4b386010c661d1c3a4870902aa1e743cf886d1b4202bc05e8e2712c205144b384970992138427a840912bd386e3008e1c9b8f11046e34959894a04a214dc29b0d730b9435c86bf8e7a1afa35dc43b06aa112a21cce6912ca136c27589591c362394081843912ce128c27d865312d20c44714874d0e5e1aec6c14e6992b2386c472810312ce180c24b82c904ea0c0c30d8de905351ade3a486b69c3710e470d89691ccf041c7234e1b9c36259473184389ccb1d243a383169cc7136c09a84f1020e128c6bb84fb067e052270dc4cf12ce139c27889590c06041c6bb82ed1c3539863a387490e7218aa2dcc5b90e2138be30d8de99bd21ada6e2ce2f0249255e71587288df71d2437d84708e23182c30785228db711046e246cf8da21b3a21cc95912ce256c16586030e222394274810302be21b44b284a309d6136c27c8da3080a10944ae89610932157c1bb861d0e521cc43a487230df61b6c238838d087610e41a9896301f61162388c95912ce256c165871112ca255c4364e5f8e9e1bb639186ec92af136c09a84f112ce25643018da312ba255c25184f892af259c24c84f1080a1094215896112be157c2728377076e187439487490dce0fac1f480a50b6a16c40ac8e5f12ad1c46278895912ce256c16586030f3a1e7c271849710da041c6d08d9d015e02f44b08e61093e12944b1895d0996103427a87110e261ccc30d4e619c4e0b7c0944e5f864e25a26c1c6030592360a72ec4990abe1872719c4e7062638ca718c1351c61396e24a841909e9396601c806d1caf366c0a44e5588da0e3a729c375071d0c5e2738607060a18ca0bcc4f1062e05e4027815a82f313c418b8e3102f204ec0124dfd888237f2728c4d9085613e2727c0db0259393639786ba9c97164c6b64e4989de0c7c32584c502ad391e277831f1aed391631186210a4517c622286210be1390e05e83fc88b7110422d445786b6115a720c4e1083e0ee41ed4e3f8a66168271ec44108ad38ee38987109c730df42454e3781e203ec4b1843b091e113a71ac5b90b76148a675c291060609f413a8cea9c6716cc31a4e3189e20c5c08981569c5f01b403b8d9a9c5b04d40a44da18222368209ec13d015e055270cce190de538ae3a487469c53139c30383110c650be630382f91c39389e07c80f5004938961bc83b09c471cf439d46f58dea18ac397873e87230e44710c6f30daf1cf436b4e1f8e5e1bd270ec4e71c3718ac319873b1c331cf43a54e17820e04a270ac54b0c91364e6c9873a8d1b1c4c3464e138e221c4c3994e118216184415d45a989d616a20bcc13d02ad00de01b81789c1f127426f84588d3713741ad84588ccf019c34d87350ccd15662ac8557091501760b7855900b936d628b851b1b691cde2a087369c1b14cc2b64e0b8a761682704c5110be9381e28b85f49c0315447004e05812a131a6f7c1731bdd380e28b85a09c03015c0d2471982e61c62121c579048602340fa4dff81d209ee0b9827a847f023411f81f49bfb135c22d435986960f241ac469587c61a526fdc5330b3d37e66eb86949bef14ec2fa4df58a6a17d26f9c37d004937c604580a0850705cc2878517034a00541414def8026006c0d28511050537b629a8dd09bd71274245473788aa17f202ec05d034519d639b86749bd31d2439446a78d4e19846dd4ddf8a96377a6f3c53f0b4135ce2c484c687af05b46b943d187ae0f44263418582da14e40c24de58a7e378e0b6818486e70d341b94de180ba122a6efc6430b85377602b81a09bb719d439b86ae9bb3150c0c0c16d0301375e39a869a8e3303a46e1469d82da010c2a281848cc3198434e46938e321a4a6eac57d0afe131a6e9c141098d37462f485f49b7b05b46de46a58e6e1a920c3c16d0016061a6e7c16d030d37361f186729b970d34021854506dd37261a680430a8a0dc2351c16d0a7206021f1c7350d450f761f184b307b919ee383867a9b8f12746e2c4df08b51b4e33b87270da5370e2f482809b83022c10980a082ff05b40bf46978e4e1a5a6dfc58b012e080a6dec5430bd20a0400681868b53135c24d84f88b4b169428385a89b7705a4026823f031d1a163a4868481af14dc2b540d581aa004c06b4db98bd217e26dbc1731b6b04dc1404daf9b5e359a6d9c04b0a8e063a6d8c9670ac6273a6d7cd6d0b9635ba6d6c1731b36009407481449b5707b40f285390ad536a604984c6926b02442c0820491db1cb439786cc8aeb15d447685611269369e3988da58e461b6a6d1c4eb094210b427c4da1816a36722bac5630abe23ca2b9c5750a0a15ca6cfc4eb0882126c2454b01836a06a45804d9d826a0552560c4ed1b192afe5608abf09150ece09e8024875b0ecc23a83ac8b0b05b42a281868b0716142c184c69b3704dc09c80249b3312940964d978e16365639e86f29b271cf43854d91877a100a0f5c16d02de07aa377c4ef091618e4263464589de122c32284c68ccb19943774d8f89da0de41dc841b07f936361bc84009b170de4275842107f936262f782808b932c1458781b91621171e2c38204825f172428785c6824b04bc23c81249b0f02541014d858a6a15aa6c1c2750535360613a828e9aff03ec6bec127025201f416f4d7b917635e646f815f10d135de09a81569aeb146c2838d73807e061a6b8c16502f1) (q (ReplayFast.packedGroup 6 0x3bb624481569dd713041f04ee98c220c943284ee38c023b8a345c6ed0d1538e602a8e389dcf16cc31a4ee588de186a771c5b10c613b8630086308e5f1cbc2634edf86f20ff276ec3bb07b53b6e1bb83ea9db3157c4724ed786a6112a38ac4db1b45045608a87149b2f365c2254ed589c239040a2835f1b353b4e2708e729da31cac767ce230c4d140e28186728dc70d5422683cb0dc61bda766c6b71b053b2e09a81448e4b0fa42ef86658cca1c9236bc38d0dae0f2a764c4db1ce53b1e08680249d8b18043194ec38a820dba760ce77089517f61dc83fa8bef17f428485f69d7f136c27c4ebd899613d46cb844e9d7704d475cc4df028903be08680ee9d6f160c2e24eb58b2618b2759c6110c953ac60c982be9d5f3abc30b458580861612757c46d07193a262af861e9b670edc1f44d7f80820dba31bc3b907f90c3e2d9830f0c6d2c062c683de8e93064c15b473d879e131a39ac5b107d11cbe1dd8024800f001c33b472d8d3219ec0514727807200f422c4723822a1c6e029848a8e2f16343134715821e009236fc40b0b260f2c1f486e70dbd1c4e24f8d7e8e0f133c7444179822605e2298c2c51b0100de2988036847f059c11f43598a5a0d62382c1b316011b460dd8db28317059c0c5418f82ce063a0c6c167031907d60b481f486af0d2c1ab43eb89ca0faa225c43b089513d627184f48c67139c319415189d2054231ac4e70c6918c6273863087df13941f743e989ca0fa21f6c4e507d91b1636886c4895f1c4c257465f8e26197a36ec7130db9001e39380068d071c9c341466b8e4e19aa371c7230dc511c639784708e071cbc39646b58e5e1ad237ec73d0df91ace39e86b28dff1d2437f46bd8e921af2363c6c70e351b5636386d48cff1c1c33f466f8e0e19ba281c7350e2a140a380c7170a0512be38284ae8dff1c0425746fd8e0612ba238c6fd08e1197e37f8470800f197c003419182ce064272dc4e31cb53ab60ff851703fa3aae00d82809d5317a407582a304fd115e24e84dd08ad3a9e09a810702ad18de27386369c2b13bc70a4e5189d6394273ec4a51cf9383e2208e0e9c0305bc700424382d2090a6eec16f1bb936862788da09b3b13c46ce493582e224d26e1c1731b8536462768d909b1305cc6c445c782e2171a1b5c34d06d50dc61a683709b0f05c46c340ef888e03ba0c1c16d0305068e0b781a2834b05bc0d241fd82e207f227ec4eb09f913e627584f8834305bc0d0419f82de067a0cec16f03391176220845c88b3110422c43bf86a20efa1b6c34d06d90dbe1a6836e87fb13b41fe44ff89d613fa1c1c34f070508160b8820483ff05c40ff420382e2080a100c17104010ffe27683fe87f713b41fd440189da1002201c4ed0805194627786508c9313bc324464d89de1932140c173050109fe0b9827e84fb05cc13e415b89e2056a0aac4f102a9055e27881568c9713bc325464f89de193a746c4a11d1917c630585f09b7f05c46df4ea5804a389c082812689f713ac25084fa9d4700f41ed415d826a044c19084f102b935de2788d769d4303c474fc4e102893a761bc842307613a6e1dc83de9d3304f4012415989e2056274bc9570c353a4e2778e929d2b14442b64e9382260c946bb4e91899e18047444e158c1e3852747c489025104f6278813c9d1b13ac74646e58e261b92370c6f90e851b5e36b86e0815f02bc05a80249d1b136421384f89d170eb41d585350a9e15b2744c4970e753a1e2b2861e9d0b0ae43154e8389b23a0620e83d88e771cec3154e7f8e56185a476c8ed06751b6639786d89cfb041c03f81269cf7101c4ea47478e92139c3a386329c8713c41bc84231c8539e616686030c39363627880cd1b19113621d844c9ceb13ac27d4e6f86ee0e3a38fc5e30e5a1cbc38f4e55882e106420889bd1376363c4df4663800e1c1c33141cf839e2c0a4d5c5ff0c06122c08589aa9c6f04944b4c12712cf042c16f49658756121c09346f98e261be24b1c4eb094613ea373c7490dcd1c76715871c88af110422b469b88821a6a390c7230e41172662781cf0b910a760c4829c8e77186c15cc2b90e752586315895f9c461b2a4aece770c350aee24384850575256e1dc84c68de7134c37942b98e7a1caa15bc2b709120ae2379c6010876124c37948e59caa185a436c0fb0216127c094444f8876113a3cfc38101091e7603f8d98887339bc4b088e509d210e44b3810b1c6e259427584a309f61e744ad82d90ca604a44b480f101f618044b1843b0926134c379c44f0de61be439e87130e561d2c3a186170c62172c313479d9c6e25942758e6f094613e421c810b12ce1e743cf886d1b4610ac4ae895f0932157c73c8e75024d39e64b380f101f6258c168843b09a2187c2278e779b2a1caa71bc4391cde2584472879d0f3e057c4ad886d05b238dc0928e7580ee01b4739cd9b028939c603b806d004938de07d896309961bd471b4e6f92c2239427489670992136c26f84e112ca258c4af8497087639bc252895d06aa104c2258d9709e939be4b088e509b625940af895b08720b64085886d12ce125c270895f099213a4094812d1c6e01fc379895d0e7a104c38584f492c325844b284db09e210e4089879d0f3e128c27c8e6910d939b6168833a9cd70b4430d4e6989e204d40aa8da1015e036c713812692c313c421c8113026a) (ReplayFast.packedGroup 6 0x92c100500580660d5c369809c9de315ec2aa83f91de1400e0188d708d4b1a940fa50018daa19c27ffc08b046207d27c8c31b1f213ff62518e509ff70ddc20683ea9ff320ac41480249f6b128c09442b589121924325855504ae0ad40d24f318a323ed479885c09fef0a2c1438c0899cb3394145828718313396611828919c9297620b8a5c9feb102c2078a6094bb104420c8a5c9fe715ec2cf43a3874614dc01e83709fe3125420684f49fdf12547f6c4cf09e93fae24c855f1e29118620885b108c218c4231846d09ea3bf41f444618e9e1d443768e3b07d2118427a4fe9893e01dc07e81269fcf03ec75c4c0d96ba303410d8cb49fa715842af89868d37180434d4b0581f61162387c7210e1d2bfe1818cf095fb2bfc0e081b5039a2bf257fcaff038e06bc5824aff9fa62bfa6d8c4390ac236c2600cfe718022d441088b3c9803084c6004fe796fa30ac1078c889fcb212c2af88209fc7005c00c87109803086c6004fd7849a3f5a7f0cca3195e0a1c1428ce317a63db460b4fdf980a310c1068c149fbb2d1c62182191829311660b8b49043231127edcdbf0b0e3f666c384c69faf161c0ff4fd580f201c40124fd383762fca7e8c2751239319e13a8a3097af339c60d828b17ad2ff65fe8b3904122d625fec20f041630225a6cb4d18ce08545fe4fcf8a7e06027e6c4d7093639d27e5c4cd09e93f262868fc78a3e17d27e2c50b0a3a17d27e1c4cd1f83105c27a4fbf899a3ef620984f49f7705bc0b681e89f73156c7d24fb7807e010c22c4fb58a2614642e2460f834a183c2aa86509f6710140724fb189aa164c7718ecf9d9e1d2a7d7c5e91bed3eb613e85ef0bda192a4abc5f50a82116234dc61b12ae18c21d9c49d0d35052e26f80ff0295043626f8e2c815f043405741598a6607a2057c0af022304340ad815902220eca7d5c7110c9d12de05880b70049050e0a184b702953ea621480e48c9b39142dcc64b0b7219327d3c0bd01c53e9623c8487075d3e8e21483ac9bf335c46fc818e9f430d047ce4f9f8a2e17e27cec5f71a6138be7178d82821b04ec08681569f37135439d4f9994563e3c4a540ef827603ba7c7c1331f1d3e5e2fb8cbe9da33b4430d4147826a051a7cac3f908653e4e1db83ec9d8f04447634735882a0edc1bb87349f2302ec0ac44fd89b213f27c7c27506061ae46c14eed8b4a35b2724c6531dda39d423b84791c91197e32f861c9f1b08b449a82249ddb12dc25a831f1dda0c7c3254f8b894210b427f4f89876e1bf227ec42b09f925764ae844a9b07040c6c14f878926134c39d4f8589a23e0e249873a993b04dc13d46af8abe32722a7c54f0d5d3d060558f409f031afc1724f419e8205427bfc137028d3a263818e889efb0ba41164d838606360a257c4af0e853dee06c8425019d3de63018f529eef188c3284f7596ce083c63946978d2e19da7b9c5990c593dc67b88f751ee631aa7bac209042a2d427b9c20f16b93dc66068c0104162cf27b7c209042a2d527b6c03f1ed7150c6e74f6980820dca2a7ce4d0e9a0c5a1d2c4d1089d0e661d28399091515362a7854d09153d9e2e082609ecb132c2274f6384ea22aa7b0c41b07b51d1e3a384f49ebf13c427783309deb132c77a4f5d8926134477a444d86aa11327adc4d309aa29f274bce970c653d6630d8e1309e93d5e300860314653d5627081489ea7124c2698ef49ea3124c7a7c4d31e9b1bd422746af860a360a352c6a50d5d3d2e26284b502893d2604182db021636627a3c36301fe383a79ecf3d07511d1e3a387089e8b15440d246e389221b8a7a1c0910049379e2c08de69e831a2c1f74f3f850e0b9279ec03d06e53cee1a884c69e73112c79bc35307b53b9e1848ee69e6b180430d4f338326079a2b3c5670ad2148a798c31d0c953bc612c85c4937b128c4de48858a7a0dba3dfc88501f61efa4e2c601076e0ddc2d88e5e93830e0c24549bd89b639d2442c885137a27043df80f109a23bc4227849313893cbe39c86269de3164c77947bf8f7e136c7784f218e061b64238861d071e04041618f20910b1efc2518e511109197e32f87329e5b01641c14f2b8a6a38246c246c585ca1b143a24f2987760f82793c5e70be93c9608480848f7f1efc07d84df1de13c8e164861a9e4301840964f1f86f20fea78ec10b02593c6e0388f198212049a78bc56105a6187a78ac7030db23aba77dc07f0249270e09989bf876e1bfa4ddc4770912049a3dfc7bf138626ec77d40b9817200924ddc0f113762704265848f089e365438584f5080a10342098885137e26f407c8f1389c239041dc8f1186e214f41ef4f0f8182031c0124f0d8aca39e277dc7bf1376270c4e084cb091e3bec4de8d9788260d546cb84f49e1701f40924da1820e04f46d08e269e1301f40964f078c0e18ca76cc6d90e063b62782c3b908053c0e2a283729e03041c6ce4eff891204b277ec6ed0e1d1efe4e089c30f7e221277dc4e11de13be60848ea49cd30de42194e559c561b9c2d889ab8c6211b41f747bf894a01fc3df89ab13891f060838e688f7f1efc3e084111caa105c4df89bd1dab02e40598e271da926ae265848f09ea3af438680f10e06049c092847f0906121c16189ab0c353bde192815687230d54268839108993bd64ae844e9de71b843134e5f87d2397c3184ef185d6052a777c4db0291))) (q (ReplayFast.packedGroup 6 0x41ee09986fe9c5f180c717507989f641b47f48ec2a0ef042c03e82db025941d67c788a29f73124c225861f06a63ee2820c49320813ac6191861102160b6c75844af89d2229c75a8133076e12ba839c10900e6049a838c0fb028941be03b806d1d9141b607d86da8e830bd43a04f9f8a0e3e7a835c60105fe3872834c0bf1dbf108c76f45e38b26178c31447418c02134470e47218942108427c45e38932105439f87410e061c842c9855f0c3e0ce42f146e189aa0d5431586e1089511d623a84f89b4f40fc1a9861f1b4e0e32833c113064235da226c4d10899410e28a816f02e2146c2e0825e923f0bbc17a891e80df02dc03780dca033135475a439189220e4277bcef720313ffe1058ffe9feb10447fa430f8c0e0c3a81ec4cb208540862a0903c9def08bc81042b580b60ad276ec4e11db905960898ef6806f059401b435980660d62832c5ed0a2e14442e285ef0ca1418627386f2a07f126c81f504785ea3b127dac2d902163ed27fdc5b10c6937ae2208dea9ff3014c1cb83828dbf0edc26a86de9f23041c096813d1ce12bf61a6851d0a16137c57e4e83876e3fea423c1351f21207617482288b331664174881d0285169e0a484db0ca916662cc881d1e15166628580111b9e211c28c85a7069a13ec28e85fb1ad23a0c3e888350f7205dc2cc8c429d07142c423851d0bf6142c0088dcf0a32169c28e8023003e3a0c21c87ad0b32347466d8c43050a0824101828118f53a0e28580111b9e0b4c14c4d698a26142c2b6456f80fa15ba423c5190a161684413481d81e20d3427d8d69108a207426a84cf10563ff4421481d869a13ec31587390e8638ac71d881d1086136c25189bd09f2109432988391dc6211a40ec34d09f6125c27a840520a2106440e4d6989a63d3424784930922212c7988822906f132c2478f4c904f138483048258a3a142c2fd44fb89be2c1227bc51d0a1617d441384f701b2146428984db106e20942c984fb0ca617043b78d690ef52b9e746876c906f136c27b80d9069a0d441f0876c904f0364289850b104e15ac7418ae7106d3a0e41388249a8b0d341a88e8295cf0d3482c80110046007c00c84db15ce3fe440c84930abe359c6a28653208e3a0630086170e5235267158d4786163b12573c34d06a23a0241bc34d06a23a0c41a4825869a416406c8593104a208c42283551a91209e25084211d7d209628585130ad6164c27b80d91abe13f62af876a89ef036427e86530a2614646a185c120ca142c798856b09d2209441a8819106e209c2af86010932103c2d883771dc62b9c6a8874d09ee3c82412c5130a321704285856b069a164c4128fc520b2211440e88471072157c6a350598936135c71e4d478b623572412c51d0a1611242f988249a870d4428c834f0a26109482c83fc904b164c28585130ad60d3428c85c1104a0d546a18d470abe214c2d8883c904b209440d8d698b6235a2832c34d06a2136421583d8a0c70d3428e850b0936135c57e4f31869a0d3c289850b094210b41d483ab010215b227ec51d0a26142c7e684fd1f1617cc2b58e4b106a20642af8d669ceb136473a4bdd869a1474285849f15fb17d471e47718c4a131a06cc50b0a3216842cf858d069a0d4428982e909c2050c0a483db098a03642158e8d083a1dc43298e7508ee2bf23b8c0f1069a2c142748f3117ba1dc2798c81d104a1bcc4114bdd892212644224771a0c613a43bc86f30ee103661a685190a16167c27083510b420f6c174858d1e622f74720842901b13fbe7f78ceb8e161486711862a81b30ba40a180110a3a1484289850b003205342b580d9063a0d1408e82dd05b2378c0d1870519d61e8a06cc0110a32007c2858019040a036411280dd00fa378a5eec14301e20d345828bdd10864104249884a9e631464285859f09c216841748f30a0c741044234f31829212e40a1851d0a2619547988348a0c30d341a883e0a0bf353c66385cf1aa1416605f85c307f53af621483da97bb0d341a887710ef2124c75e8405082e0f6c3b64bbf97ae2f741428bbea09b170c2014f318242416257ecf310c911c1657e904d0e0a2fdc0df8b08a0bb0d341a784a5075d416e7d28d98a0b3110c1a782d902321854245505789de110c1a7904b8c22412a82ad0550812104c40d5055904e103440c4b05893e2c12829c135098d41461a6834f00fe12941d5504f96b62ddc1068b4ea09b2bf45888c11035a313a825c10b0915412640283551015411e41b882506aa211a822c0b3077a0ff2821c48f09e941062698ef39de6113a81fc4d708b140f622a8370a077125c75e5039860622ba819c1fd03fe002c819503786e20f6a368c1670da1017e0ca805e88e7120c2398126a06b05c41018519004940ce2838182a0632aec10c8ad6a05f070410a8438959f2b3c550820b156d40b629c81e10076060a34cc66f0d31168e28785a2a05709742aa85c0a0530c541a25027860624b2812c0510345408e2bb81f4a043244c18484ef09e20c1c496491385e213bc27882f305ea244a01cc0390109407e0248062a03b1a5c04d501b8cf6026a80cc4ef09e2241c18589f2a02f012c80950158af207d2809c549031d40462bc86a48a47166c291500f8122171a806c04f01a1402e04682330d4b1a9413850098aaa377214ccc251a2e07046564297853211bc14b50078122) (q (ReplayFast.packedGroup 6 0x146c2cf881d14dd0af609c84bf02160af484a87231c4d3436888899f0ac20b4c68b4b75894626f426d84f90ca63ed40ed80f902160b64096814d07823d2483b807108620d140f38315029204e46cd8f7b13ff144c1a7851906a241320edc0f901ea03c416c886d0bee042c09683c105d20cfc88b82b700a2076c0bf89ff07420e9c537ca6f16ea0b4c21c85971abd2dd668a8b7507923432537c5610872165c8178cda933f43544cf49ff81e217dc27485730072036c5d889858abe15844c286f31315076e085812d00c217dc7a4819303b629bc2af839113fe34da537ca6f2223124c1d2c3a51ddb387c575c73f203129be86a8a6e946702fc21741e78a1a14540b7816d0ad6079a472caeb11ca28cc7ce4aeb94662bac16c88e50b26050c07890411ce501a6274813300d12bae2c98655146617dc26a88e5068a0bb418c8e7315d64102739cf8f14552ed63958f1695db013c0674aeb826618ac39c8d050d7a3cfa472c8e5146617dc1e085931dd923965da833f068628cc2fb83c109aa445c32a859309de2bac3148aed0e721d0c39f907b0dba1c0c7c783b51156042c3088e11057e239407a8141027e4442472cd1d05a604940948beb00c2129414588e51886074c4c342b7857e0adc3068280976b0cfc1a18a330bee0ba41e084d5222e164c3148d3b19b61d0c0a786f9176a39cc07880f9221e2e244f1820b042a32447ee8091212d39ce77d8f0b1fa615cc6af4a33a16e0f048a184fb093e41b42a085f51e4e1794739833d0c9628ca739c4fb093e41b42a084df17ba03ec0928129007a042473951459e8e41cc739c4df1ce545061a190b69467127c07d914114652a965588aa505122b52519c4d50782127c26f90ab02163e3c519514381f6127c78191419e8e41cc27d849f20da150489fc0fb09be2f74739c5f50a3e39ca781c0fb09f6423c85b803d068604921cfc0fb09f60b740928083007a423a021c3a1073e07bc0218f02a27b0db40208142a27700fc6f151398702009289bc3a70ae544d604081eca267093c49a5131807e02e2897c5070a121892896c0e9050144ae10a8b7ca253372c82c51278bca17d42828614833b06740cf805b0ab1341e24d8dfd1d8640fa5d6cd07029e2eb21b7c3a10e4e0dba892cd1d195a176468b5123812e0812890c37d1bd5447e6df84c6976334dc0a78bb0a23b3f4c6b3511b8b02080a88cc16d02e2089288bc2e90b4944562b0898493ff0c1c18589fea2270d241a283190ca906660cc82c0a2233624263510f8926113a886c53322023832885c715084a260a884c3f3098d3a2624c8e88a20f1c0c30f502f971240bc621510580c2239624c855f082a2392881c5330ad64406287859ea1ff179c3124e078a0e381a87ed0e71bed43ee2f386250a0e3c9a81cc30b207143e673b8f16a1ef194c18c8eb2a1eb180c3008976a1e706f46684d1b995634542e98d1a9ddb0ba47764bdba1ce43425eacce517b62ef41428bd48c9f184432750f1a0f63cba877ccaf1a42174c68c50ed9d9e3b12875c5e9217543a629d853d08b9439e28485170b3d43961a18142a1c718ac2af90a4a1c33d2c328507b89d241ea86fc493093229b286ec60305921cea86dc58103fd436667584f4817314fc6e740b3816602e286bc0bf01c5435626a8d48a1a7150c6f14a339a9228ca501c30b060e280a74bc6011d2d42ce6e390b2a1a314ec2f950cf8702100a866c4df098d432e26f895792ae1b6a864c4690c35431e0488264a18b032c01250c385d2050a6a4cd490c553b7e0528ede9cfb368473e50c1817a367285fcf4912d139a61d78e69075942f629e8f68a08b0de48224f2386f20eaa1e2c6031e4501a67118d9509aa124c22583c500d142ee2a185f4a1730ffc2018379086d3dde7f98f770b3d35266a48738878b0f1431350b781f6050a85ac0f1028542ce6e5845c9c5f0b2471750b1880a0eaa857c49f20d907ce0f982e6a15b0c2c3a350ab81f6423c854c727024d429e80c90a585721862851c55f0ac221d2850c33b12be18a2332c5b51f2619942f04f938b6a3e4a712c4a10842389284fc26f04da10e284ec0f701fe009284dc1711d913d9e28a81710a363d9a84cc1390291425e10185071b9d42561a784430915424e28685150ad63eea50ac4931429168e70685330b454246548815f129d423e27d849f1d8641b277cc4791df1423623b84890c2235f27efcfdf211a085c1048c90a11b336c1088c729d1f11dc747405f86fa017a845c50d0a2a3da48454969894a01fc4b48efaa11715b47d24d39897e366c245851507052c7e58f8d39038e30c2681c139077a0262595cb2f1656085c59642bd82e605bc15e4ca5994a32c619a8339196132966818337194935a603f8d6920b9247e179891e87570ec41d5853706e5422625281270252020c16f50879156057c42d4397872e37aa842c13702e609fc28e8d9aa10721940af88d8a103124c30d4f81894a13ec07d83a1024d0e5e25284fb01f60e5c09346fd882e102c469406b9f021d2a034c43b09a21bf2000c069000201aa30cc61908c6187a1c8c4150abe0e4270ec60109aa387283fc61b0e5238ac8234ec189a2124c760507d9386178c50bcf8f142d270e168849309a2270c760c55f06aa2856760861e93871344249843b09d20b442c98ed10c52180c39c89c31429) (ReplayFast.packedGroup 6 0x368c3908987095d186e21289c2814f0af408584d10926128c2c980a7058604a40788ef2814f0af425184db09f210141ba85930216124c30d8759014e0b6c09480f12081029e15e84a309b613e443a87a70f52029c8854759857a128c26d84f9080a124c2c9861b1b463d2439087588c3709bc2b0861a8eb31d643ad80a710f10dd626883748e3f04a40788a868dc3124c268844a8c3f0424890461b8e3e187a1bac3550abe0f2a15ec96906ea21f415e88d909262ed21bac969057a2364249843b09aa1b8425281db117213a40418f491156180c16581030c36257439483530df60dd41d7855b214d0af64b486e1057a35f470ecf8f115535f607d84ef0229286629e836a879712641e546e192d223140ed88b90dc221f416a8565118a126450c861e8dc325a446284991afa1b8446c4d7d92d2231424c81db11720f0426f849f01f6423c393812b1156180c1658f9a94331cac71190188257042c16d812a8dcb129407d8f4720e613ec1a686e4887b1adc21e4969857a25a470e495f92be0cea4c3c6031da125a61e0896901e203ec07c8987094a01fc70082d122222862543ceed089d28662748a8709aa04cc80c83b70e721cfc37f870308be43224c3c96901f6437c07883a50bc629b24b4c1db0782261c252807f1df61bdc4b490bf1afa17dc32e810517e209ec68082891a62311c17581df02fa05ec1b98fa4930f076c1e0868921be395c7c78a1913461b844c38bb580d22ed250cc6e11431395e86f82d114da39cc4d1901913361cfc2b291068d13423416884fb09be127c8369079211e3f9c6e583a70202042c08487270262131409282f305be037405281510d121c0c30c855b03d2069412a8a6e9c3b076c26a8e1d01e203ec52886f58dea443a70ec4d51c3a3bec37b90bf0586294450684930c06164c7684e1d89aa28f424c862b21ba1cfc5068703134625f41698e869c030de421183aa94e3371c1d749a385b63c2a372cd9b1fcd119e16182c90f3a042c50642bd88ce0af437286f705a213548358a910b26429c24985611da2268c7a48f56933f127c26f8701821642aa37bc4fb09be127c07d906d17ba15048a246e59c0229c2233c2bd070a076c32c814d07820bcc2ae846709f6127c07d906d087e372c2a085f5021617a4331c32d0b5b33c45f182891861119e179814d08cd157624c86e088cf3874848443f89be127c85542bd83b60af221ec72921010fae3818616879b064c0f443cb88961bdc6ca8da50e563aba1dfc5610c3102a62c583be814f102c2c983b709aa13a4099862b21e21ce43a1873f08be119c234843d087e1b9c4cf86e50e06185c1f585af0b5a0f2c1e6855d014e02a438080330cc5389617f8ec49c131c0c7724e0185fe38726f9c49b1bf9371e1a78df29abf10841bc84a11e7a389269ac8b71d8222c2699cec11471345e30883230ca134362af90a697cf173c1f44885876e43c236dd0fd1c7a1b6c020888496eb14cc2b546d189aa3dca333c6d10096199a537c65d0c951a2e20580ab02a21a2c7c94a2f8b8e448c09c84c6933f0edc37386ff08ce36ca472c2f3061629622a1c5431e4d1b166238bf10512340230acdb702890e9e2828e08822b12747078dc706c22bf42fa851f0bca3d1c75c81391b36045489042bda1aa29620f5c6c50c55076e47289bd03d645042fb834105ba0b0c0ed8653057a03c41e0861516ea44341d34615892613447ae844f21f243d21d3c99f145e0e462b08d36857b26f487281eb89b6128c27c89bd0ca607ac15e80f101f60e4430a83a70bee34324c2c559034518564de865303b607ac15e80fb094603e41c8812d0c2a0f0484584a3025a042426d84f721323a9230ac5f701e20f0419f91171a2d12162829100873f30ec8798d14872326f432981eb057a03ec07c83910ae603c427489850bee34a21c8c3c106da15cc2fb82e9222e05fc53742bd83d6076c26d84a309f204a4092810504f60af41d083a700f613ec0a185f707820ba488b839117a22fac2ec8be6872305fc24242bd828626f40f5857307823c0c2518129021204941749117057a021401d803d0bee29ba15ec3c1137a445c19f82e91e0617dc0f5857303b6128c094810504f60494030865300ee0db40bf8485072107ae0ed84db094626f432984eb057a0e7c0f58083022e0cc403880f903ce395a198c5130a3a185484a41eb873e076c15e80f90782136c25189bd0ca60534096810903d6368c390909901a20d141988d3309ee3a92699c16f1ecd1dc628e851906a21dc20f5c4a3025a042407c84db03d6100c72b8b818a1a14542b544038a16144c2b541eb894604b4084848701f226f432984db09f207ac84c8ea5068a07b41a88599066210c412a825708050ef61a883bd1c4d1bce2a6856a872313a45c08391224a0b243798a1c9703285c517855f1a6a34cc1e48b80873f0af41e089bd222e0cfc0ed80f1073e17dc3298d17a2222dd651785931a7528be1858f8f145d2bb60f28e0103dd0af625181251e3601e404181e7057912162fb8bd7050e449215ec4f71d91076e4de865305b221b47da80f116ea128c26d84f903b60d14275810b025a0c540a482bd0c26121409c84c301f203d42fb8aed074e3432576c5f7029a0f0489e85731a2e2bb421884030b86141c2bd8de3045a29ba68bc3c10b3239c4286816d02e2)))) (q (q (ReplayFast.packedGroup 6 0x105c2088a429a6b3d24257897a83b70b4c0ed4a4b899e1bd42678497148a18ac3a18e3b09ea101420984091476292c252807f1e4525e608a8d351a6e25e40348f8f141125e626789a3217e01a451b89790c561b862b282d3214901a621d84cf092e18ac03487390e861c2c83d86f909ea0f0c3704d37899e125c5228f8f0c56282c3a190bf1c763ef451d4d35899e125c27d90af0dee3b0c03b80e51a67101486c4d0d8b02361a5f3cec51c321c4a5dac4e109863a8c6cd4b0189860522575ce3b1fe12b962c6904f042608646344add892e2a1e26a862b0e8638ec7e04a83a07641042028b0094df288c7bc8a7a942b126478644758b5611d2503cf1107b527d603e812d03de07940848f44933f10ac2d448ed8a16009245fc611064629ba44bc5950c510d8e1b187271f6e011240fce351a2d1c4e269910e83b7159430c4115917e0b440ed814d02be0454712889720d61d34249849909921c0c30c855b0e26420c46688c506b613ea389c49909261c4c86f85fd14f51c4e5ee871311da207c34448ed86b601fc7d147138dee298208ac15f022a0ccc45f865905a2076c0a68a8311c2213442786890bee424469188ed1a7e1c4c16d832c8e27124c27087130852129a476c15f0666239244cc3331131225e1688896917f0ccc08a88998cae26f244bc2ff1d2d1e7e269837709321e7c30c82c3025204b40788061221e38841c7479f89a6126439587311b2a36948878e6f01e20184093471389a610ec31587390e8641ec37c83b51e711b6e2698619142a1cac1a98d9507b6443c2618ea08d6f12bc13788ec8d133f9c24f80fb09f604e409b8367004a39c478c43ed8ae6335208ac3ed022a053435b81db05a204541f68689066619742fb8d2305be069c698814d00fa2ca417982eb1a7e081c1948b8d01ba08bc014825504b6028c6328d6f0cee012c33090128d973e3c511468987da04540a686890d6f3e3c843468983b6057c1f686890666045438984fb215e04241b28367227d1a26199882d119a1b9407d868887db04540ed83ed0d963a347fe8f8f0d6d1b2e16886cb0e2a3e3c509899f14411ade16888a9133e228a1f6c11505a216a420283ed1d1a3ff420e90750932157c07d86191b4e1ca41bb86b71b06229a1f6c1db07da1b2e7c788a487db135c25183331b461c4c27d90af0f521b6c84781091b960e9c6c282df0236052c0d282ea872f01fc1d64115822a0b440af81db0666053432e83ed072e17dc69182db094e17f4841887d09a63a1425745fd80fe3ea2253c57322390e5e0ed811507da1844168815f09de1104085849f0916129c43680fb09f60e5c44c82db024e0d9c3cf44a7893e042c83b84a708ae0d6c03f84291d15129e24f84dd1fa6186439588991c460ee420f8b010c510fb6199865d05a2057c416810b07da17dc53d8d2309a60b6c31589910e7e1c0c25743ed8dca10fa08ac8bf0bee045426c8e8d05a2128c7fe84f9080a107444b82fb04d217f485086c90d961b343738e230e06129c30c855f0b96230405583ec912f0b444fa889b133e225a4fac3231d6215cc85182f31a6d270e269862a917f045430885a9093610740858d9f113342bc07d84fb074e3fe40934391894e2f9c314411585a2076c08a839111323d242fe86cb0d9a388c381862b095e134c4c7489985a2128c2fe86cd0e0618644b4855f20ee22fa1c8c1150bee184427781db1386128444c810b1e920c8c1798add09b61c5427c887707320e424e1c2d1138627e44cf89f493870c8c758857305e625a469b499f89a6438a44cc715113125a62b0855f130104562778115133d17f617d8269067511d626c841d08ea17f2442c4dd20e121e620e84f890eb10b42d444a7894e18aa3d3c4971eb11d6e7fc86dd9d9204246cf41998c22066208ac0fb0229186e1fa848a8bc71354316436188ca38220edc15f06c1029e15e84a3014e03ec1e084fb09b613e46fe854106de049c085835306c210140ed85e30c363fac575461b9f1e281a2f1c4a301f60f0427d84db09f237f42a0836f069a3d1c251812702121e9a053c361014e0af40ed84a309aa3e3c3158a0b0e861cfc08586dd0e0612bc4bd8f4905b628ec882812c895f0b4c1df436995ca197a1b0c2d10c360af426d84a303b60f0425783610eb613ec84780fb1bfa1b6c6e58009007a0da40a183a70ad60bac0d285e320e906960f480dd044e092c0d2475b86c2186c0538d0d142d0d8625782bd0946136c3ad8f4709f603ec6fe8bdd06c23c6c3d3c5f50a3e3b223adc2bd09b6368c30d80a70eb512be30d82bd0946136c27c81db07820b7c3d387a9095e109483e47a989f6423c07d803d02491e9e0ed861b05be0af425184db09f2368c25784fb01f60e84092475b9f1e22a230dc2d107820af426d84a30216186c85580a70eb641dc68688c28eb7186c15e84a309b60f0408590ab014e429c3acc55f2229186e16882bd0946136c27c810b1f023d246d184af814e21ec2b090a6814f029c15e84a309b613e420281db095e186c1ba871f085a0b24503471f8592228230dc2c309a2124c085871e895f076c15e80a709a210ec25184db09f212bc21684251a660edc2c990f0895f1344224843b0b2634d439088851169029e16882bd0946136c27c840506ea029c257861b20e912be2c980a7057a1344249843b09b6) (q (ReplayFast.packedGroup 6 0x2441278204967b303459e4d4983fe431c1014483824a04b407c847f090604246a44f2389e204d46c14f2181f2050a4d5c6e71c5626aa78cc6531f993c5616c886c9c2f3a9c0a3833d1c2d3c4e10e817e9e2307048014c2b809a08e40c74c21981630840da8bf4981b30ac8958c0c9857086c10b8b5c967b30ac59e8c0c8ab315644e04f0d8b1207fa781c1071b3126fe27284cd137d3bfe5f88d230516311a166c441088a17ea14ec603059a0a7277ec46d0c613bde0bd81e89deb0ff4779c48702a93bb616c879c9dcb041c0ad45718a6a0e9c2b84ed9801a002c10e82030a2e0a02761c21f0171015602a80590242122a2c5c58b04013b061648e729d5f133c24b86011d8a1d1c876874d0bae0faa751cf49087138262d88ee306ee1d3472f84ab1d15207e0658e0880eb391440f405f80ea017a750c48f1ec92a0e2478a829bdf125c86f444d89221132489c9131ded0ac62c5912285070ac41248def05060812745c4991e413a1e2488ed89ce7124c77a4e5789323c52717c34f227138961148de504492cf610c8b3c9c4314e41eb4dfd88aa37f270ccedd213938261dc90ce932310644c84dfd9c160f826e2c019003e0d3c06783fc9b4f125c7b24d9f884641126c9c4cf0c55360e2218f3a9afb133c3164d499b36131a69ac419116134ce391808495bb0ee41ff4a919b2618b2541c4cb089529be2ca862c94db12741d4495b89da256a533c36708b1299606290c494c313842ce822d0a8a0f82521c3b908363c7a51cc275141528de81e81db9c26076a504cefd1fe127ce25b80dc85cf0b9c3a549f18162389a4c8c411147125be26181448c3b1594169861c92bb03ec092484188ee3bfa416c5611cf11e7e0c981e485cf1afc17343738a7a0dca36dc7150db51c0624f8f1b08b20d9c01246f7894641da36dc42b1eaa130c50346cb8082408231bc4591d86116a253c03f02fd11ee20f8f1286c7129407e8362887b180c21e8d8288cf124c71743cb8c0241fa1c4c03f21a50e1e153864a86cb03c47a6406986ca3ff40344365822a13a4034838706ca2914251843b09261c5451b855f0712282408186030c2e1ca437d83771486109475f43898abe128c0858ebf09461014212879f14850e1e03481150b521014216842506ca28dc521855f09320ddc1c38a09059203ec6d343878b5210b426b849b0e010d9603484f3014d0c3602b81a2853b040c186829c86bb14f429d8e3c8627107c31b42bd860e27ca13bc31313e101a60348277057a0d942fb835d070e3bec3ce80f102163d44739438780d20af413b83650bee0d741c484d3070e16641b285f7218605dc53387ca8713437c1ae8599108239cc5368177021603e407a855f1d022a4418c8611056e38441408d890a12144432883710ad639045d8825920c90d7616c82dd1ce61bdc7a8842901e2439425342bd84ee01a415e882d07121b941ae8efb0f3a03c40858a6f0592288a1c4c069057a29841c487a914f6134c24c862b1e9a1cfc07887031e16076c4c8438984ee01a415e835d85b21b2a13bc11500d20af4523827708ce10a403f84a5101e20343448a5109a6124c27086db0ab60eb41d8835306be0d7423d848106fa0dec4ae8ea51b3618041dd8a591c8a131a13bc11500d20af4523880d101e1a2452884d304ee05dc1c3c0f10de909de0348115147a0af4523880f101a1a2452884930bee134c21d84e9058609dc32e84a70abe01f416d83cb0c322ca45068729070e180c08186fa84ef0b0c407880d0d122944269849309c2101436d83890aca25744be860305b62832034c0690bfa09da370c50f0b4109de13b806906ca17dc267849712de299437090d894cf14340b681710a3616847ef46e18b321384202897901e21b82532c4cf092e34cc37bc6f714ab0474072496f84ee01a41b284cf092e25bc86c8599080a25e407c8f13147710642088a6692f3138474f812502ee130c03b850d206d25be1b284cf092e0b6450b841921b11bde16e82d909c23a7c0a184c3026e0d0c1ed827b17e2340434e86f18512311a370c7130de210ec267907b076a2a0a0bbcdc51d3d01a613b8069094a01fc37b81770dc23bec3ce80f101f2121c858903a8dc312942678497058618ac7a687430e7e03c437c87031f72049a0bbc17700fe129426784971df61e7407c84871a660eaa0bbc4cf092e0b6416e8f8f0c5625c439f87031e2d01a613b84cf092e25e403486e102ee133c51d417794aa18ac6a48f4d0e7e299407886b50632430c7858e11138e2604139817705a60a32370c4cf05b20b7452a8f8f0c561b844b74a559f1e284a4bcc277099e2b744bc87a914be28ee31587431c76396a4bcc4cf05b225e47c78a2092f30b7416c82c309be13ec857849f1fce42dc8478f032156372c2a083a7098a0cf40048077091215c40d180e50c961c1420290f50f4d1a0e2068a7484ef25e413b80f1099e1bd41b284cf092e04547c7862b14161d0c39f8e3b0e0613d469a8419147509de4bc83650bee13841e084cf092e045474f8f4b0286130c09c813705d6081c32e8bf1171a00bc05186770d0609dc4058a4b8e8618aa405ce3b0df213d422584051e6d09de5f8880b101203cc7388f8f1a9209dc09289bb14162954680829f0c950d9627084fb215e2f7434483651f8d25e608a897901e203ec07c8a4a9a6f) (ReplayFast.packedGroup 6 0x3f416d8d33024d09161228b9e8c1f241c18189ec848b26f432988b71546128c26d82451732183c262813f0339091626d82450c1f051407d82958bee2e92122c9bd0ca622dc5d084db0c1e2e8c1228ee5098a04dc328860b04fe2e7414a89ed05e62412307cba109de18ec46181370272171c5cd82e104f62e720cec4ef0c1e3c6c0ce48c3954605142c18dff145e2e741708b9a916f22a46ce83289153042c0838328913703d407c811d010601c40f38025077a0eec218415382a6442243fc52f0436400a43dc6e71c563bf46d9487989b221e2432c3771e8109ce46d89f510ca22a443f827311ba2f7c6a34273951622dc46d887f05b204cc18c8e1104e6133c31581eb0e7e0c1c381889b1d6212bc43d487f91b6236454588b710fe237432990f7096a258a43fc8d9014e232c74688c3093221fa454c8a913ea2192454c8a91f1e236a035c27500d60c5a4faca8b116e398c0838e3111b2391c45489f511b92f7e3a584cf0a411d163a5874d0ea61afc72686cf05c61d1414b4a8b8d9a236454588dd099e2f7c44d82fd1c36236a5efc6cd21062a2c8338bde951730b443286cd026a059454546cd8d9a2194616c11511b51d16118833a8d9b1b3409a816511311b365ef88a911b60b2c17786cd119640643a286cf067609a408a8ceb11351b3645488db05960bbc3668d0706751b3636687031859341e134889b17be236c08a8ceb90ca33a61938ea6985b22a446d860305962a2c72e8e8d11852f7e44c8a8b9152236416288db137f180c383499384ea07aa4c4c4a31d7d25d60898d7690ff3a047c785610abe22a44618f4910f5210608480731b3118de39386368f4f135c3938d0682af044c0ab479d88123f2c4df87088d4f1a9c11f405d8a6e0dc202dc05d0346016c24546ab823a050a033cc2d17c20a24677402d805a3dcc03346a18d421aac0c7800503e91b8e1748e2c8db7267c36d43798dc6268442088f302be21fc4bf837912ea042c16c879d13121e9c4ce848f099e365c4c984e10c562a2c3a189970772202a1bcc6e313420de44cb8a8b8f4e2674540ca81082240f2540c4cf19d50de637189a10f4e267426783790d0f3d5c52543798dc6268442088f30d0e0de420c89888d0f101426785210d0e300405283fd0772105c4c9484190fe1b8c42089a093eb133c7308316908327d442089969357040c09982750535259e71585b11356053c7fd46e38dc621fa3dbc0f11f691b8e26d84a309f210144b187b90f6e3ff46d18425132626244cb84d506ee0edc2c987a7133a0d5437186df01e216c483789a5024e049432989668ccb164c13486649413041c0968f9101b604ec0aa49f58f721edc09a87a7020e39f46d0899d1b3a262474f84cb014a264c49aca091d05210678080bd10fd1ebe7138144816b042405a81548f5704a479281248f4f1edc3dc87a70d1221fa3d3c7b90f6e1e9c08586f510fd1e9e85780fb09be127c3db89750f4e0b7c70b88f304ea0c0c43f86e520f23aa40a18343067a33c23d3c0fb024a1ea403f887e8f4342bc27d854101f6137c24f812506de16a2391c4ef0c221c8a37ac49f0dca1a2483c468b81f63aea2b4c11510fd132614f827a88bf117c145828919d1117e5ef828517b106b60d681bf18a510b6734843687570dec1d743a58ba617646b5437384f637fc07581268203430c08082dd1ad21e9c08c807f01ba0ba407c80f51eee389425b893482031e9c03f84a51b3204240808d690f55040603f812501e236640858109090e040478183730f4e1e847d484a5074a27d40bd8e01075610b417485991b3605241a284c905da117c4a88a8b15023d74500445f8dea252c0538a7a874b01fc7d487a11b32042c084810510823c0c1b987a701ba0394058842d00863e942b4868b02f63e4c012437386e601fc7d487a105ba36640848f03094a1e9c072842308be0e92345c1e504aa092c1a387af044d117e0728405024a125c174859901f2366c0a484c921b10e9616e812501e241dc22f893f129a123c1d2445f820a040426780e5080a0374052812505d2166407c8345096e0bb4345845f14511a2e22f8133144a1a2c4f743738f4e01fc2528d6906e604243d5c0dd21860ba407c8fa31d49117e271813318021a1c342870909ea40f422f8a7d1f122a221b9c07f094a049c07c8d690f4e1e8403f8fa9094a1eac7cd8373075e0df41748ea501ba3e8e0488e249f371e9c7bbc07f094a049c7be881d01ea03747b380911b8d1eae3d585390a663df2538c411082e24e23d5c07f1f52378c3d584851ef91ebe7bb86548f5701fc7d484a5024e1e847b487a705d203d406e8e250ada024453847a782da05c417482248f4301fc37287ab10ea1e843d347ab82da05bc16e81e48f4f05b40b785150a1a1ed42b687048f431b940b6816f0a2a143403f8fa9094a257416182dd05b215b474e87050f5e1e843db87ab0816180c26687a69f271fe44258f8f0f253de60008f738d3200da7b3c69d1bc614e41d74f65812208127aec1330d1514a6294838b000240041ab4f599bca08a40bf4e13892e157c72d8e130c2d3d5e71d903c91db05b44768de29e7b00ec0c24f3b812207f207ec49f01fa42a279cc5e904f93006099810306060542115cc01045610e279bc0490052019a606cc0d045a44cc1124c0d807e37946f182290a0e))) (q (q (ReplayFast.packedGroup 6 0x5540a286410c7a04b407c80f501f6425402980550e5d01764c4842700f6017479590ae80bb262421389bd00f6100c01e90930ca6128c26d84ef0bee2d9c58980fd01f20174095812d02123be46cd83bb02920f845ba82eb0aa2088c0f2412b80522b240d3811903b2077c2a68c51182a2dd40258cdb00c61a6443f40fd824e04940958bd1020a077c60a827b0512328203dc03d1312109c0d3807b01f203ec2fb83c116ce335458980290a52330c1e9837119b6151460a821b0e5a21fa03dc9bd007a262421390931ffa194c25184db024e05140958105027209ec03d8779115a1c0413a85f7194101ee03d885b10be09d4357407b822a01ce7c788a080cb0bcc17782f1120900f601e89bd0ca601cc25182df025a041c71b80fb0bee03e45b38cad162601ec34e8de51986019466d407b962613cc03d8c150e2a3a340e180fc80cb00a429683c9033240141ab80050daa19c40324199870a0e2c1f64073894626f4329803d1c6e03ec2fb80f501f201cc0b68de30d3a37942928199070a3d9c6e3808716ce330c2ab8cda84571b4c0504199937a194c251803d1c6e03e4039810b01ea136c115909911da42646f185090a0e05247ac8db7040a0c8c0cc422b937a194c251803d1c6e03e40398de30a4a14146f2869d030a03ec2fb80f513123c4c1158053009e090c2188383078201640158b6719aa17dc0448b1319860a561c5900484870fdc681838111d908ae01e898909463ff421280dd1e5a1844085804f157e2a645618ac507921c7a039c4a3137a194c01e8e3701f617dc039822b027e059403d422b937a01cc251803d0ca638dc07d85f709b6052409a807b8ae6335460a8b130aea071c1bc8069214501ce25189bd0ca600f471b80fb01f2136c4c48e8d00e6415c308810b09de014c0a4804f073204e41be8ea50a1a05bc0b8851b0e0a167c11540739d1a1c54308810b094626f4329803d1c6e03ec2fb898909e613bc09f816500a60e6466a8c151626071c07e40538bee2b2201ec4db00a603c40a284a300a603c44c4803d0742383c2fb807b00e60e6c4de8653097e04e409b88ed009e0b7c13d80f117ae3fdc042c2891849013e277904a807b014c0788989226e128c01e8ffd0f4e0f944de84a300a600f47fe80f10f4e01dc1b6898901b600ac38f865309b6051409a857500d2053c027837900da04dc09c913711da17dc60a81c505120a642648ca0809f2d7c65c83c9197a2f6c65f403d80a603c426d8145097e26f432984a3007a02143d5872305bd00f6027802b00a603c426d8145026a15242ba814f094613cc39382430e3e00f47cb4243814e0de42b188c6807b26f4321803d0946136c393802700a603c40a281350a92013c01581390986050c7a5865313120f0420e83e1052a141428785a1040e14442f982430d5219ec0518b66852b1904321803b0e4e002425f84ef06de122c08588a9052a016c11082608487141428785110b4217cc103822118e6090c66f4549809e00ac02980f109b6051425f8989137a44dc25184f309de2d8401780890a920f0404e86790d2605840a78cbb0c8216dc042872707c916de084871a8a9303c43d383e58bee335207ec37910aa029c43b404f80a603c426d8145026a04e425f8989137a44dc32984a309e613bc317804f0dc23dec04283e507f210741fb822f007603f4320824f04aa122c08d86510eb62d846548c4f19a631bc0d585490af2083c2db86c70d411d6e2ba871f014e0de40d781c518991c7e4b483790ac6298a328cc1118162fcc2ba81b906f2091e053896881fb03c47a58d170ca20b7c747405381fa014c122c4db1312128c07d90af21961c9c84783a70bca107412240538bee03f43ad802b131226f489b8653094613bc5648cd517a203e408b811d1b3a32b42ba814f197e19042458053010a01a421283790ab206e462840fd931226f432984a309de1c541cd83a109f617dc07e84bf17a2045c08e813f0916091c65686110e3e22ea07ec4a313120e8427d839b0eb600ac4de865309b605142fb8117023a230c07e424789de32943208abd091503f62778ac9195a1bbc24584c10c82184431f8cbf01fa337c0a78335048e241a3adc989137a128c26d804f01b61d6c1cd83a1084213ec37085f7028a045c46180d101262b2437748c3822e13bc6bb86411592122a3adc04f0072021439385f717a11b86047813501a1155e1e49004852b15d46d88557166e30547cf82950406304c36ec21317f5155e25f84ef0aae1b7410d821116963f6c2e58b648dbb2d8c1078c711b0e3e7c66d45579a1a155c194864304c2068c340c5050dc1155e2ab820f029e2d7a2abc14f18d90a567cf8e0a81fb19441328557204900ae07e89bd09462624277802b1746190c2dd85bf0c7e1b7414a84fb15fa03ec09386811e8e0d9c06e84308dbb2a8c4c484a306de122c08b824505291a0608480f3213605bc12e436f8736014c1c1424589b6128c27d8afd21961c9c7fc851f0db903ce0848ec8805703f411789bd0ca6128c26d89890b5609145d283a70bee3f1422484fb01f6432c2a085e50bd22e74015872706de10743ad402b971e039c57c8e37024a00ac0d380f30d02375c80b8b9903a20a245c9424582de05c413040fd9546128c26d898909de09143089057052a03ec865851f02163e0443680fb0dea) (ReplayFast.packedGroup 6 0x29c42e404789de04d4753810702aa030c32080c9212a1eba021c02b000a26f432984a309b626247fe8715005a01547fe8715005a262421284050086204c5248a3f149e164c26a83b706ee011c529849106aa1b5c2e986de808f1c547fe84db094603ec37a8245028604240858e37013a0baa021c069124a248c49083b706ee164c26a855d0932157c49386d706a613ea016c00f0ffe2044401908f0aba2022015c989080a014c015850d02da05c428d851f0bea42bc0168ffd0e2a167c11387cf0f861f1c1ba87c4805b00ac00282690eee1d7c08a8ce90ea900ae002802d04d200ac09a8ea702ca0c9c17688930086227a015c005005a128c26d802b04d2011c0318eb1009e0172031c11510b1017608a885a809f0bbc021404784de09a44348779113e3ac4179807b115a04cc13a810305ca0a6c36086c30d7a182435a8e4d0d1a1ce414b8c012032013461588cf0d3e19bc02381451e3604dc6cd827b004e01e4031804f02721c02027c5f7162d011e0788d8080870b4413a8603008612a4315873b0e72119476640438c060b9414d83610d8100b625184db137a194c00280531ffa1c544c4805500ba010c016909f00fa01bc06e80b11c4e0bac0a140438946136c4de8653000a3ff438a898900aa017427780431d62184482b8323008e037471b80b713e1011e0858989084a1c54251807701b601b4837804701ea047471382b703ee156425d80988087001413784f30946136c4de86531ffa1c544c4805500ba13bc027807d048a01dc06d806d0086011c76481171c4e07dc04c84bb130a0984321825c809f1c547fe84a309e6037405b80b1009e38dc07d8e270087010c3d687b90aba1eca027c4db0e2a3ff425184f3013a013c7528043015201a43fd82ef012502a63c587970aba1e3a027c7151ffa004407c817b01520dac50c804e813b42bc8478fb7074e43f479581a480bb017483b807d0652027422080fb215e423c7db8f4b033a3cac0f4409d80ca09a404e8911121a24242ae890a813b01a44f780939eb604cc4c9405d84d209bc473806912d5015627781351d4e1f0431e8d8280a709b40024047827204dc01ece7113e500b63e881150f0100ae137856910a9001601e89bd0ca6128c26d84ef000a00ac2fb802d022e0474023834f088614741a89057212a1bbc6db8cad0c8204fc6508cb1197e0a4c3f44047937a00f40028083005a04740f3811701ea03c4251802b0bee01f403c80710ca6136c4c484ef1b36226c5648cad098e011c31e8d89197e328419a8293141e3d44505404789de131c377863d1b120aea016c4a3137a00f4002802b0bee020c03c80710ca6136c4c484ef028a050c09c82eb005a3b246d6909b0a1a05b428d81e7044e046c2cf841d1a7219046508c7305c232fa016c5f70a3a36dc5e88ca1050e32b40ee8289182900ae0418244800b00f44de86530946136c02e800515fa03ec85790cb1e3605140a18e0721fa147c09c8d9b05d63edc1b182271e5608140f48249049a0342002c05d007a26244de8653094613cc02a802d005610942fb81a716ce2c4c014805300d20584348868f0cd619d4031800501360274103804680a717dc5898b67005241dc0298a6314922894419883114fa29e424882c506ee24fc5638acb05ee040c65f833b2142190c364858f0b2a164466f86fb014616bc302850280a717dc5899077008e0dcc650805319b6121450c8b75198633541c582751435014e5b3858d0792330c1b6836b1b960024027c5050a6e0692023cb670b4a336c1e48cc305d644f2015c03d0bee01740d3804700562d9c58980890052012403186690cea026c04e82070b4a165c66d4047808e26f402e802d131210c41fc809307e60fdc02980550ca613cc02780d590ba029c459404f894617dc26d89bd05a232b40278cb701a2046409f86ee81a326ec870404f937a00f4016909300aa128c2fb865309b6262427786410c7a122c2638109023204e46cd814301fa3dec17582551ded011e2518053131200b402e89bd08620fdc02780550ca6233c45d8869115a01ec17b80468153011476440938bee142c28c84030b3e337c66a85cb19b5010e40c8823014e1e22016c055007a069c4c484f3070a1c542108f49012600ac0168019003e0342016c4f3007a069c02a83850e2a26242108f49012600ac029805d09b6010c016407b85a201ea049c5f701262d9c589808900523cdc334866d0cea1a4c04e816102c6029c03dc2c51159010e08484ef01a21b8403d801d028a188c31081190ace010c82d402d894600f438a8053131210841c280550bee01740d389bd0ca6136c27984ef024e04b407c82c3012600ac01684c1098a18e40a486ef07320bac1c9837b1f76081c722817d1626330c7bc8c14812717dc5b38b13011200a479b86690cda19d4349809d02c2058c0a780478b264282016c053034e13bc06a807b0026005c0238e3906fa065430586410c7e097c05486ef027e00b47f185671a9205f40f4402d870a17dc28381f90b023da46e78b3d1626330c0168c1480f703443708da880ab017401e89bd0946136c4c484ef026a3a9c0838155028a0c9c320863d025a425403d87150842014c02a84c70126034a03dc107026a055475390930f82014c0a9843080bb00f44de84a309b6262427784272126017409a8ea7020e)) (q (ReplayFast.packedGroup 6 0x142c2cf80c30b41019e011851d01a638c413f84f1069a004428584fb1d4e041c1b9831f0b320cc416e833d0242378c2fc806681a7059419a812b01a60f7c1558f3102363a343b2876d0c060b2c8318f850d990aae3c982ab09e204d42138e93009e1fe208dcf3102361d5a1efc0a705563cc457342ab8eea0fb441740d3866a05941fb83df094a034c15543df8256059419a83ed092e0d3427d807f07be41742ad82d10852116638687030c3110a67e5903d10550fde0b2833507ee046c1554427884e213a069c01f003213c40838ea71b3a034c1984427888618bc3a0877109be210a069c32701a50fde25290771ad104ae0b283f700de0cd42358845094a212c1a88443069e104481e87090e1638ac711812b10a6057c3cb8135020e3a9c322901909c220d21fbc3350e2a1de219ac33500de0e341fb884b150221121fbc51d0a160cd432e838d0be6100c1fb8fe51acd0fde0378335071a10446f78428871b137c5ee433589d6110c26d8005066a0d9609a8770866b00140b2806f066a208c429812b0e9e1bb439a88351ffa1de219ac5190a2600142e0840300de0cd43c4879b081e157c2d889c51aa21e2c2158756866b0594002836500d201bc2af840f06ee13941a684a309f61dec36690470c0210ec19a436589e6029c40c8ffd0ed50aae0af875682cb1da4213881306ca203c15583f70f4a204c0378f3102ca158440087e909320ddc2078a150e6236941c68ffd20c64122155c81306ca203c15583f686cb204c03784a908220fdc22c84cd100a04d41b244599026205c30084970e8e0c1418484588953204c24b84270f4a01bc20884a9099e13d43868703105a1fa40b2c5190a2605742e2816489530fdc409446b893a2bf222cc7e902ba1f52213c06f0ed2109c40784111026113e24b8429899e4362213c81309d6128c37b80690f0e041c0028330881b40fc7b6905887ef01a43c343f38c56388c73f43ef891e365a1f6c34d06a2138475e436589e2110c1b242f19aee0bc46ce40d981b2209a1b9c10706e50f9609f8dd286e7007c00c83e486cb13843b842ab8a32147431284db1e4504ae17a8ffa8237044c00f801920ce034c6ce406f80de046c3c6883d00d21dba08dc365025620ec25184eb020e42541f687f112ea367408d82ab06e50fb6095883b09d6128c083836505220cc21b2c12b000a20ea095c83d069a13ec41c806f100e04543c68ea705da04ac039883e825701bc40381150f1a3a4c09587f0810b127c22c406f810a20e428e850b06ca1fc42fa883d069a416441d84971b26133c3a1873f1c761c0c27a840507da0fbc16987b117ba042c03784dd20a90fbe41e86190bba32b21f6c83d069a0d3c16182d70c321ec42ad856514da206a1b2cfc5107a0b24301834d20b21c1c41d408580461474140883d0022144c28580190892209404287f1059209d467382dd0f62068c6f18c55183606a46504085907a124c011851d0502134c16c836508922094008850b010a373c1748d0517c20a1c677408597ae2efc143808483c3078479e43e59d4e367418d80d287bf10148289054878b15dc7ff439d899e1a1a1cdce2313850e6624983c48723134c73043838922157c30b437d96b62cec1048b4e86f70c5c03583758e9612a429043738946393c4c4436f820e43021b6c1e51e8a07ba0d5c1ab19510dae34487a886c7180c760436185b23c7219ace8b0e990a4e205859305250aee15d8e8d000a136c38a8721111e22244488fb111150bc605d832a8577273c27982b50f7e398c47c80a7138e3ff444342b58666032214dc493130d0a4e2d8828f90f63cba136cf09056a36aa126cfb71ed509166f0855883eb134c0fa4243821204b211fc315068d07e662c81c1189907d6248844e83cf10a41ef41a58d720a5a0cec19d081a39ea0cec9cd0812271a0ccc49f1c7906460258547037606420bed12d0c2905ee0a18f4b0686192a0b2c165098a3ba20aec0bb02b9058e763848a82c301f406e415389be03ec24f8e168257180c1658706823736742788019003e0cc483380d281fb110c3b840f389b210741ed40d580760492068c4d309223d32064c9bd000a195a015c02b215d030e27086e281533be409640a189c204d46d08144813b1a24372908e8133138458083e08127122c1ce812c80f7375c1f18dbb0a0208fa039c4d31c3501be0418d9880c736fc2c08fd880bb0a1467d402b9312109c25185f71f8a03ec015851f2195014e2bb808b00a302846e681f4808f24641ba891680870c0c4c9403989aa12441aa844b1c3e1cfc2f1402b894600aa016c10b057e04b40948051007100ae27d80fb048a0d9c0798126800b262420289bd0ca6128c26d80050056010c02e804700a600b202ec043005626244de865309e63a3402e80d51175017609a810702ca42247c080f11176228430182c91ea609ca023c043005600144c48405137a194c25184db008e014e20e8053026a059445d88a100ba1264458405d85920f1439586b31b2a051407880fb051e1c4c51c405390ba22ec029807280ab03c47a74053916222d424c837700a6225475888731e2e1ca439586e71c460e42029c3770266157c2748307015616d443283ef08d611bc74586ea808f010c01589bd0ca6128c26d89890862011c45d8043137a00ac32988b309e626f4329802b0086) (ReplayFast.packedGroup 6 0x21d44cf84d7025e1b9c1ae8f1907da16a4212849b05ae02ac6e58615081a145c174881d213240a410240ab85ae02ac0f789550e4e05e2097c4d709363cac29b82fe81572a3430281ef025e281406d80aa873f21d44cf86e709ae0d7478c83ed0b5210947e6849b0dc612b45358a79128e13542c986f714520b647da836120ee148489b89970ac60e7a37bcecf1c5112b62d48875133e10142d8828f14c60ddc78a8a250c0e397c256899f09363f342d48f1907da21d437386e3127e0c44035428f8b6213542c9828e8ddf0c2c7fd46ed9f6e148486990b28dcf14347e482fe8dc709fc1a08a0886bb126c87e835d05fd1b862618ef28dbf338c62381bf16511b7624f811d0c6d017636e86db042e017236ec2851fb913462688d008db72ce46048219183119a616e8f0a89a319a469143fb97fa2d321bec37d0cce0a1435d434f869e0d441fd806687df13441f7419d833a27744e984131391155e501890f0612254a15fc557057e1b6c1058b7c8db7322415fc219041a2d4215bc17f007603720c9c10b0e92064c15b82bf01d23a3a338c17f094e1a1a2a2c5450ce11b5e01d81d302fd1b566428bc7050e31f2366cc7316aa086464841ff83fe082c1098bce83ff2cb41068b2e830f07fc0fe8507030d153634f8ed91b9d15262a685488413082410a8b568d8f305c63a820f16d119c633886c704361b72363cb3704222d2a35dcb47041630122c8c08b0b2221fa30bc6bb0d8e2a5a22fc45f0c2e2f02364c21716da0a145bb46c78d8e085c568828515ad1b1e55d828515711aee81886bb155a086455446bb850a086c56846b9920626e413a8afe8d6f1adc35c8bcd0512325a35cc28b050a2f2a35bcc0b1fee2eea359cb49182e082c60346af8362302a350c21918451a7e28385091d56080a34cc03b02fd1a5613e827b0a2e006c1014693988a085c10a8b8a8d23180c709468f8b262652343c077024911ee4bc80f908f519f62528e9c8cf30b747ea81248ceb041c37a4631820e049a2efc6310e3a177a338c545182631c41078b628cdf18047c1466d85e60bbc48e4669850a311a26ccd87223d019603284d906020c1c48a4667995a32841428c148ca317a421842ffa0b235fc6f942fd8a5a00cc1ab42fb85f60bf417f890885f727dc17d89368c9b00a4333464589ba256a31fc4dd1d3518e603385c50c9a1702311c1d503990f5e29f822307ad092e12580dc834b18843118e351f5506261638275060206240d2461d823a1c1230bcc27050e307230ad0bb225102d608380b51d31183e54884f4853b39e46f4829c8c0b0b5c79945b59a7e34241a18d248477194c4b1423599da326411a823b0b6914de29b85351c7917e60858eec8b9339c409345c7893e255a0c2c03f0309056629f81588b6b2ea47b28c768b5f1af43644597849e3cea2c8c695204514062808ffe8b1f406c354458b846a40422bcc2352029014611a857900a1161e36a867d014515a62a085f88ab311042fb8ab4859b14d41664281888a111c1404557996a2d741098c6a8a9b2b94827820b190515265728caa8a8b151410a82190416300a2a2c545168608245a94545841a085c59a4529842a086455545219b960e2471e45038a760b3227bc4412199033e00c801f019d0fbe24886ba86fb0df41f78c0b04162ffa1f7c215041e31a2037c3ef09ee1f64037876089ef0fbc03387e309b6418c39087db0aba1f5a1f7c76100ce0fbc211905087df1d84033834d1c821f5c3ef87d9069a13ec1f787da89b3019430744a98052407a235c21d02c9113e16489be88870854788443d89b21b6a1f7c4cd07dd06e610681b8843f087c6f34431853e09f2214c5e51be9109e12885c685570d4415543f793fe019a1f6cd4300cd0f7e1108d0c87b3025c2c543739a8a019a1b2c24b1bba143c8034335891e202a198c587145d0b5616a86b68597126430e42ab9b8a019a0cdc19b057d09fe0838fe9015d07e6251865c839b096480441b98466023481140ed81da370a0dbc4dd14cd06d62188e75086906c66118219167506be0d781b10b92072c0e48b08836306bc5838c4d039a31620d7c1af036206cc0da8b1a836306bc58781bb195106be0d881b9036e2c420d5c1af035630840d881b9182106be0d781f9037a071462741af97ea2fcc0e58bf6835706a40d781aa822305c4005801f012204420b2c18102fe141c00582028257094c807411b8a123a5206cc4dd1bf9034e053882e81871d3477140ab815616d45d9406f869a0d4421584d907b5019e08d812b109601bc1a680c3106a019c09984fb108a10ec247879c80cf046c03387968187046c06980d90f2e030c413412b81a6046c0b2811b01a6136c28c851d0c4a3c8c09541659c9204ae27b87968237046c06984f7069a13ec069812b0b320b746b482d90586046c0a6806f1f2605944df87f482cb10f43d187eb082228da095c34d09f6046c069806f02ca13dc095877a82cb0d3427d800502ca05347c98411073a09ca0b2c51d00460b6418c82811c2104ae3008133069a0d443ba8273092e132c21d90ad0f3a351c202876d0e9613841ec8e230e2d046e0698443023613ac26d812b1c920d92095c0d30236418c03785190a3a144c28585f302561e24201855f1ace194c2e0879b0b62358a095cf310ead046e03780670f26104422740c38a32))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c329812501f617dc26d84eb027e03f4251812d021203d407c836105d21b7438a8e51222e44942b98b811c4227cc1b646dd824a03ec2fb80f109460d8475382e90dba0aec2ca86fb1d1a445c68e46fb8b6a40e442f46f7860a2452375c6eb0e851b9e373874a8dd71be41f746e79c46178a226ca6b1512113453c442b88560392371c73f138510fe43488c705fe22b40858127087e03c436ec0d104e51a9e3008e851cd5135626a817888f3136c6bb847909f119be269866e8d43105c45943878c220e1a157c2ad055d19962aa816f0b7e1992347c5bf00ce05c4347433189de191c19840eb81d609ea302ca5d0c09080628285070402068206bc35b01ad1a6e25a8eea8d1f09440d242fd87160bf220dc41b0ad5058e2788162897b3b1c6ce420180260802051c4f70bed027e2f385828007027c00180a288fb11f425e86488c9f0c8c32746839e4e192233ec2171a4d083e107867c806f19f434b80368cff15dc10986a68cfb00c46f84051811601420e6c1d10399199612b86388b0f1c3c7e142af855e122a1abc2070b0908ae019822b06ad0bf601982190792161c17e465f807e050a313c20701710a5629383c905290e7e2cf8dfb073d09de49082771481185625381428c27141c89d460fa08e1d4c3678e6c8b1316247b246078176038a302cff514d2105453b45e1819a3c022efc85f0abe21a22e4c8e30b73029c46845b38b020ac470282048b6336d426345238a46253a2d7c2b11ae516a66e685788a47148c4aa45918a12380a2c1c5890c490fce30083f28223044488d456f83662fe22b1c2150d4114de34c817f007e0492126c49f0b0a09340cc419b8c26066a25bc28516b1116e6f1822c86ef127c25b845a815f18042d8853706ee02ba29bc60109ce157c06183771d1514ae2e083f904b9148e4a0855d126d14862c98a4889ff086c66e44e9913a099c43e44e588161992149c4d50525135e18189aa875b0eb445d42118422164216bc31905ad0bf61e482fc888714ac2214093894a024a180c3010e890cd626583348537134c14d406b860a01aa25bc5e90b8d12b619381a4876f0edc256413d820e04f42e441a5834a16e2256c4071db512ae6da8582893717c41b543118b260c42238cdd50b41103603384b6804b1f94037802487d70424036812c8643033456e41578642055a056c67f01590fa62ce8522875b09a444f439f8a7a0eb2082c22121b5005600a810513810d76288835c86d716fc0338e3484770b1411d436984d2224a1aec5170b890c4e05e83128623105c2f042d785b23842147d0b9086509b6267860e84770bbc13a833b0b5e0b920dfc07f0add05e616b8a4504da29fc0bc82d7148a06fc49d826d14fe08ec53d8a210c0e133c147827285af0d74188893a851f3a9c176810704da29fc11d8a7b105620a416b8e7d21820a3c3a3435d84da29fc185823b14f63abc53e42ff861604cc035426d94fa08ec53d84cf05fe24ec0df8a4504e63e3c3158a210e8617e471d826c85ff29f411d8a7b1d4e0c9417f4311847629ec53e8e3105ff113c510426d9cb6297a11dc23b137a29f4329826c847708ec49d88991cc62912136ca45047624ec749804f144108ee13981bf148a128c27482ff14fe08ec32984b509fe3e2c87b8405084a288453a810304da1bac52f837714fa180c2af849906220b2432f431189562ba456683e92206173c577426d94be0ddc53e86030abe126438186d908e239e472e8e6f15d2263c16180611c2a09b217fca7d094613a430087151312297c20284250abe382453a42d7905620a424a8e7d14bd0a3e3418a5e84ab01fc33e417984aa05e44fc425584e6057412a417982f2095649d81bf822a29f20bcc2730b6606fc0bc8a7a837f20ac41484a30f8226220bcc82b1052133c08382f51cfa430431a8a5f14ea2bac3a8412f84aa3772057c4ab1cbd02ae2d48425080a267c43a80ab073e180405782ff025e0b4c0bc84d5051e189c4c1873f0932157c1f541798c0225a44c685b10bbd04be43a84d7133e0bfc05780ab073e04bc1ae85a9084a10147e681bf12d205e20dfc4d5051e189c39f87031d1212bc4c140af81560e7c3008875133e135c1ae85a9084a126c2c9836920ee02bc1648a1305ae287a057c8750936267c2d4842509ae02ac1cf859306ba0da483b86e71e320fb4057855f0b96284c34d84650a9d02be2c981bf0c323edc3948e2b1dc63b1450f82ed062202bc49c42d78932157c16b43698b2618043768969037e0b4c4c6898109320b5e1f580c2837f164c2ca86190e5238ac7718f7d13a502ae78a80ab10ea267c26b812f06ba16a42128f190936110427582ff0dda0b5c78c80ab05fe0dac43a849b09ae267c376812f0dce0d741f685a9084a3f3437186dd037e164c5138f8f128106fe0df898b133243d44bb88f50932157c1bb84e502060da20dfc56119a22c8c0df8c3a85af0dac16b912486d70b4c164897685af381c1d391270b82016c0d5868f12ee0b2468d40ab90ea267c26b812f06ba3c647e68a850b2602ac51a82d705ff0b7478c8875133e1b9c1f6836a85af2a142c98a73134a158c16381799a2a0d0c69340ab9e3216a42128a8d133e2a141db887514e60ddc26b812f06ba101424d844109d602ac4d286ed0ac61c9461d85ab19a206a40de8c5f1a360abc15682448157) (q (ReplayFast.packedGroup 6 0xe607d81f5181a038c2028fed014e0e62015c2e9015e136c84c802b03d640a42798e31068a0bb418c80cf05723ed478a80f104e601c41fb8be7119e00e4463407189b642640fa9119094601c471342b989e638c474683f71f6a1e8442080f104e6389c5f38776844b0e744a641f589c23d540a1845b097e12e42628041007e089404c40af85d207ac2d782e9005607ac18c834480570ba415c84db1c5a0ae401584f3115a148c251800513123a3420e88af080a228c05788a680570ae426d82e91c5a00ac0f582b909e60ba43d0800506da0fdc1a282ed1e0e1d2c7118eb505fe2182015c2e90572050c0788e8d03d617242ff834505da3c1c3a58d95005609cc0fa8be7118d17fe4718f8f10d5172617486530b910fde1fb88e28bd7270c13945c983d60d222d7c65506910ae617481eb069216bc15c86548b5f0ba485b42b99cce16bc15c45b9859217222d7ce670b7216bc24b844f150e22922d7c2e91eaa130c27084cf04e60cd4525456f863a195222dc4e11eaa426471284c3040a1604530845a8733288c1cc8178858f0b4c163891c848716bc102407180e2090a2a7c2d31e69070e61f8d1903862c92266c2d30e0d024e049857288cb17942454459899a132c0bc434191e623c422788e8857315bc46f41eb85d207ac75381531f4107ae16c82e9216e0b7417482c303d6136c00289bd21320d0422c82b921863c841f6911901ea0474712803d01ba08143098f8c857317dc15c854f115911666ff8f7f04f50ae615c8d252072216a15cc6031f1e11947c3894e83d70b7417482c303d60ae486180f11bfe0474072840508b2153c1ce8a2c8a9f09d42fb8cee88b340ec2278971099e11620f5c54f1462319c4a88a8f02660c0c26981ea8a9f0b0c2e485b30a9e28aa2e4c6031f1e3e1c4a542b985ba0b0c15c85b9915a133c43480438266010a15cc44f057221c22d9c2dd05b225ca2b0d0e704f9153e2b086f688cb0c142a784651d2d0ae66c982b9077d15be70e8866835b16e42d981ad0add16e62d98b0303522c2a2d9cb15035a305a22cc4970ac2116427a452390b6029c45243f78b7221aa067c0cf07ed0c262af8e570e19066e227891680eb066c03a413d8612216200ac015027904ee2e58cca802b041c278813b01de055413e80bd0a2217b400a44ff981a037223bc4770c16255a27cc4410c890d8617a836086630944198405184160142275c02d0cb910f6016843c846b08bc11a4015888e00520c9c2db032512ae14084aa89ab06ec32644a19ede1aea243c0cd00ce3c3a23fcf7122362cf2112c5b3044911c608382f0889b1a4c62284ff16d1082636382090d6510ae17a86dc83e704cc0f943f387e610ac033431389c2256c75b4307a182121c1894299853230f40de8cd483e70c1c0f9443f8416324a215c5bf0c9d10965b4842519b90f265908af707922c9a212c3c9198900b601689bc87970b441e543f386460692084c91f02110db626984d4848b10946a040398b2600e2016c005005904b64af89c2822f07dc68140fda056098a023c10b05b604a2016c65701fa00b4174865306860cfc023806113123a9c202802b0bee045c12285950e2a01f47fe80db0c52148c09691370eb22ec2122c989080a0cfc75380fd005a0ba4329804700c217dc08b85950c5209140418e8d0d32445c6218cdb042a2e22122c273025b1d0c37c873f1d0e1c4c49b80f108ce3ed450e41178576279c74386e281fb00b41748653068600ac47187151ffa11c2015c02b0f4100b601680ab0e2a0ba43298343067e011c279807d094626247fe8ea70ce210142129117022e03f40bc80a70855045e4c4807d226e0fb4055812d1312109403684a300ee01f438a84db09d616542a2836d02e236fc1bc906f1b36131c0d581170b0617ac122402d86860cfc174802d087e445c3d085f704e6124c26989c307e61ce42af8e2b05763b842ca85d319b510fe75384a31d1a21e401580fd04e510ae4a180af126100b675382e9005a445c3d0842b025b04b44f2442b9d4e1654215830b10d110ae2fb8d3a805b3a9c016802b04e500b625188791d1a134c0968a6f0e7238ac43483171dce0c2c377863313f628a42ff8193005904b615d843f0f6e034207ec4d30926270c1f987390abe38ac7718d47125d011e06480fd067e194c174812d01561134161870f08561c5416184f313123a9c092840501e23d440bc80a70592011a226c42b0e2a1134238ca8514e627ac54986eb0da11136161870f058610ac38a89891d4e0494202842501e203740528f5b087e165431687390e86395437c844c887f240417f89b6825b0ba4329833f01fa04b488b843f05861c3c23882c309e63a9c4ae85f708fe0e1415d85951a7640e4435447f92ba3a9c2e4852288e30b0c4ae812504e603c4830443f81fa0b0c19f865305d204b426d88e3087e0e142508721057613e42028ea712ba3d6c2ca862d0e021ce221fc4a31d4e10fa096c2e90ca603f41618e8d09b613ac251898912ba04940968879027e03e423f806708e236fc1e783bb015205b42a2875c88e3131c897837108e20f8238dc97f00d223aa387c4a31e391c06434896711a91bee053817881fb001407e46f7a14a270a36ec30b0612241a1b6cac50a522a7a084c109204e28421b0c30b10b903f607e865682130c2c37b40fd867e) (ReplayFast.packedGroup 6 0x9341a6809d1c2e3c543348f390872043402180b30dca1a2406180eb0f520bb41a186b8808702ac26780430f7503ae27d834d01f61b9407586f4821b024c07d809d0cd210e424f84df1c2e13ec1a6824d01421dfc48186e50dea1a24075c0c30f521224176817a813b024c05587bf02be0bac04e40938156024c03082eb216a20da049c0610156133c050809313860e743a18405106e38ec37c80f115060d4c07589d1094a01fc4b240eb86a6028405583551fe2276472089e08127018407585f70bf20b5c16c8611021613bc0558281106e03c433484390a6e024c6d8829881d7018405584cf021a010c21d80ab099e138c4e1839d02661ce43a186ff0df20ed454183c301d626ba086ce6711ee02ac227890081d7138419a40df8072037204ec10d02961e043bf809c817b02ac0788ea08167052c04e4047893e03ec02340a18142018427d834d01661efc78a80fb093e137c05e830b01be1eec44186890dca19a437680c30871037e17f80bc818703ec33484fb069a42bc24f84df0d121b9404e87a90c6e052c1a1833d0ae22c7a05ec0a100c213ec1a680b30f7e3c540a980fb093e137c3bf88f710ae1a2418286e5013a1bd433486ed0f52052c0758343067a16b2059c0a100c202ac199815f018602cc05e40c38142018427d810b069a030c3bf86f510ad030e050806109be0bac09d40bd91ee1eec3de8675110502ce05584cf05f1028605584f301663c0406f87cf0fa2223c73e80a1017a06741ce40b381661efc06180ab091e0f2c48040df81661efc055848f09961a9a061c0b30f7e057c05540b3818602cc06f89ce8187030c05582d902163d2425285f9025210e4078888f0c020b4c73940df81be05dc0554179899639820bbc60102660c2c6a3874b0e9a1afc6ca87031b4e3cfc84040df8166030c71888f90156240430084cd1d45030e0bc888302f21ef43dd80b3135a030c73e88f6818702ac24784cb0876138c1858133018613d4856870908de1a1437f896702a20ed476f89b0818701fc3de87bb0156101420b841101be26bc76a89b08167030c05988830156132c72d8e650e1102ce05980ab0996396c3848e2b018626dc1878e291352211c48040c3815613cc31786550166132c72d87091c5638c44808e3305b208fc4d440b38156132c72d870d0e0618041c140ab815605dc15d8491016502ae0618177057606640a480ab0336029c2af8e8113b1030e0bb82bb03323ff4448888f0c0202cc1c187290e0638ac0618ee108ea222a0cdc1770576240447d855d016502ae0bb819b0f7e0aec1c28199005a27ac4478ffd0156275c2d2913d00c210542c9829306aa09144ef419b856a05da0ccc00502ed06260168eee82ef22343e587cd02ee04d40508e7d1e023f9c4ea89cd014a02f403089dd076e1ba46ca83ee82ef27a447f888d0f961f34053806913aa1a240308467092626d47a782d901e205da0bcc391062d051e18582e71d8902ce030802d216d0186059814700c2278c0a4c4db005a38b2059c06113c61efc0598e6311f902ce03080b304e5051e47e811513c90186139806111fa3c0405287c90f8e39f405080bd139605e422c893513b501864f2827300d2125c6c9844f0e8626cc71d85f900c228ec7f640b393c63ff437d89e480c30b644f287c90f8e062405987c70f92066c4e585650932051c0bc812500c241bc4f184131f961c3438186d9071e11b416540b38f8e1f240cd89cb0aca069c0a3817901f2368407a88fd0166066405382d31366104c0a489a7062a15cc5d6419b90823bec6cf8e2683330e1424c8a15028e1ccc0bc8e3b1f7e029a0a4c7c90f8e05240c4c4390cd203e407a80b302c1052624a83850f92159414e89b305b2051c22c81db09e9051e20f847a82030404081413b81f6051a098c131198e33442e68cd2826304c42eb85d119b104c609d8cc88207417c2ea85db1ab904062e985dd1aa9033e1098c74815f137427c84ab0b8900ae174802a813313740cc402b83d600ac1a2831f069204d42d34039817e1032015c099015e00ac0f5834506921954321831d063200e488c90c31e42166407a80fb019e040403e816101ca02cc21741019bfe446460684ff1c4a038c73881fb080a040408181330449040e1ce89fd133a062451640cf8056430c0f583450692195418c8dff01f6166479080af0c860c7401c82ed01e24464270845b1eaa426472c81610262366c0548fb3014a015c2468dab0a1e040406782248203319c11a8a00819f133c27a87090e161a146ca815102063a8451640af820200aa01cc039013307ac01590c322320d2432983ed09b6052426184c509b6128c72c848280e30d347208066807300ac0f58349068a195418c90c301f600e47cc81010c860c74267807112321a440cd40718056430c07d8def01ea07ac2cc8f21068a0bb488c8a1700e201f40b080e5014a02cc202842f013204c47aa4099899e13d4384868502a211bc709407181f637bc07a911903ea303427f817901c6018473880a71f86105c21787590e1a364436c8e52807300ac86180fb020237bc0f583450692195418e831901e2134c3898d951c3e1cac385873f007201c403e80e5080a3fb42dc891a80e30d0416383be807300ac86180fb1bde03d40f585991e420d1488c803900fa05840728aed0166372421787170131))) (q (ReplayFast.packedGroup 6 0x52e27082810b6104ee2ac84c707ca36dc36a410d990a0a1463e40f385f609da075c21316cd02f605e802b00ea161488b80eb1a9604ec68f833d19ba34f407981df03ba0432075c02b00ea445c049834302963db47b58dbd0016381c101854902a60a1c075414b868601d488b802b029605c42a6816f82de34720b8c02b222e0594049416f97d60a1c67d414ba22e00ac049814b02cb336c5c4820b1921054e64f8b6d041631ea0a5c075005638846ba9117005a36fc0c382030122052c0a990b9051e00946aa8ccd0ba6353a0a9c02d0caa00b427785bf0c7610cc0128ae107c9052e01580751aea080c04881871c42129c19f8343005a054c0718d49226a052c21741538dae092a0a5c5bf0ca904ee6b68f6d1b7a043e5f6828719f903ce015809302ca03ca086c1d117162c9c6b08c63071608dc26a40f3887e2e2a075c1ff1789027e36d8c9f042a2db203ac02b013e03ac34a80f300ea445c015869f1ba200ac038809281e700ac18a8eac814312c425c814480eb004404f802b01d61a7c34a9117001e00b405083430caa03cc00d810f04f201d40fe40f38056024c6e18fdc81d7445c06ac02b0a8a024a061ceb90bed027e0158093222e027c2a240bd80561654049409f813e0d0c050c02b222e1134049409fa22e00ac04980bd013e02840158dbf222e024c06a8141027e185c0618347098e179c2c18df50c7603ac2ca8c1281d7445c015809301d608645a285cb168103ae62085d31875035601580930d6e0354672821916720a1c59d40d58056024c5de8219165502f605e80d5043612dc5ad40d5993e0a1465540bd842a1b2204fc33d014200ac6df91170126027c05e80d50c2e028a06ac13f0d6e085410b8ce5165502f6050809f00560cf419f91170126185c36d80bd02822f0435b8287036102f60158093222e030c70384d8813f00ac786831d013d028601591170126017405080bc81872a9c2948a94817b445c015809306863112050c02b0126445c038c071042a086c66d40719712085c5b3405d8cce01742b18b7880cf0f5c06a80b8809f0df41fd40258dfa009420888cc804b1bf4464402189423dd460a401d844e010a007c071001e2044038800f00ce147c286801d0bea3a9c17690af1012008440a8e93089e1f9a010c1791d890076038800f0f0a01a43b34017899e125c353400f8142019c00780c319d200740278016803b04d43e981071e021d8c86080a50fde1044272839d0fda22143f94017899e02f467482c50fc209a44b0833a801f02840388067017a133c279817102da05bc0b9865b001e0b14027827510a231fc60e8c57062e1d2c3a983011c461b3c316833b16e206a4108400f8142041c038806709e6196c05e851b0a2a00748338fc90b86003c0b8816f192a31941208d6e801f003c7578016803b0bc43b14017a0ce1f82007c021001e007400b87fd20ce009205ec2ed1d4d028605e80a102de05cc07582ed05de1e0c308810b058103ae03384f300e21974033816d02e63f243ca84d1089e0b543c182db0ef9028603380a1017a1e647578794817b057c03340a185e60bd43cc406780ce028405e80eb0f22030c3fb804f109103ae08a8848818718440b78173064a044c16040bd800a019a050c0710ece01c440680a102921e12050c071101a003c21e80c31005019e03880a1017a0b0c0b8816d01d6010c113858d01e61ed4426880d05ea0b0c85082690ee61f7403382db08e20cb2079c84d101a0bd42c6826f214103ae03880a102e205b432c820881a71bc45f840c3814e204205ec0bd014300b405040bd80e2147c0b6850d02e61964268845f01f617ea050c17102da44647b8804280e3146c286802b0b4201c2033c17102de019a038c02b012605c40b6854480df3dc40494067a08602fc12e4061802205c47a140239f9e027200fc1ed1c42079200cc0110cd201f407a80f913e500461c68011137a0064008850b0a3201842cf40198022019c28c8373003e100c798842100320aac1a78ddf08f1007e0088373005a147428585f3003e164c696401f8a1600440338d5f005a14742f988351032157c69440198a1614642cf8011005a019c1a884211b160d3c129809c8023004400c8023003e201200cc0110cba142c01185190b3e0064037851d0be6019c1a88ce31ada17642c98d670eda41a42014019814216ac011801900e2045424b806704d202f43c5836f0ed902f62c3831081430d3c008865d0a16008c28c859f0a3a17cc03385130142108c2b58dae81430064267807104e6125c1a7840509ea0e6c3854071804600644228835091e2a1a011c8270b1a0064033834d06a2390427080bd0046211419a87430c51008e28e850b0be6144c2b580110cba13f46b34019908600643ba401f8a3a142c2f985190b3e197472540199096019c1a88071018620bc721855d10410046015801f0022146428585a10046006481a80a08187212c0698792817b019c1a6835109c23d82055c697041d028601580930022142c6e78544813b0afc114804280c3019c1a6835101e5010e021888f0156010c03080a111223a9c192844f1105024e0308e31008602ac441844f111d018602180ab0126223c0af87bf099e113c31588830e86042c16c8f151c761be40308e5b017a2564443409390ae010e050809309be03ec27d90af093e) (q (ReplayFast.packedGroup 6 0x536096840b029903862df857b080a00b407081ab02be181403f802481c316fc007802b033e05fc12d82270452101407080e302290386202841101c222d2114c02b0b7e003c0cf822702fe096c20280350452038408a4229880a104443180e180fe0382113c02d02f200d40168227029a103c499422788321044497415f83560e7c302414d805a251401a8a4c825b00b449e8035148d04560168867006a22e202ac2c505a2247201ac15f022a089c016803514620bcc007810b029a02e454780550259081e153826080ab00b400780351462042c0a680b9044e0ccc02a8a01040e09bc4d04207805a0b6c7588659040d0156016800f021602e45478267134241dc02a89a2829b00b40a68d78844f00b416789a1006a28c4085800f11be02e483b89a3151e01562468054840f17dc691404d81f6171a01ac2c505ee04cc13a820709ae08ec17286090d821b0c35e86b51c9a1a3439c82971802013411c8531051a18a401a81a90a5e37e2103c33300dd01f603e80de82c70cb413240ff80da0512049c1eb07c1016607f84410126068c02c8162836f03fc0db41318dce0c5a081c96f07c103ae36680eb19b5040609881010bb2040a011c2070045045e103854c8087045c021402b8056010a0cec19d00850896103869e8447081c7104187840e061a110c2071fad087e103869480c7081c031421d840e165a10dc2072235084610384a6841f081c6ec4203840e0f6206cc20701b108061038f6a83ff081c89841fd840e425a0fdc207205907de1038fce83eb081c7b641ef840e3ab20f5c2071b7d079e2cd804283cb088c02141db840e361a0e7c2210085071e10e8042838b07dc0214183840e060a0e1c20703f906ee1038202836308b402141ab8b3a010a037c20705d50056037801482c30c8c759401582c20052086c10d18090446015811106360412011d0330045051e09981468023004413f41a58022299205ac01101690056008801482c700440b141a3802212f20cfc0110959067600883e88337004433c417f80220692054c011015105860088e7c8173004437a40b380222ed2049c011213901de008856680df00446d0406d8022389a030c0110e2100f60088e44803f00446cd40138022003c2fb84551c31001600282dd00250016002806f06f10016037802b0126003c01e801f00260b0c16c89710926225c269866f0e861cfc4bb8e3b0df21c0c002844b0c3216cc1a9855b0abe40f44b68405072d007e015809300c2007c01687151ffa398c79085730aea16940bf8076803f01bc007803d003e00ac036809280c301bc007803d003e00ac049806100db266c1648595053501860158093005a1c547fe8f210ae616940bf824700ed007e015801f012500f60088689017a02ca00fc4970592180c2ca84cf1da1004e008802b02c203d407c800f003e004c6cd8f550b4a00ac03080928027007c1a2834907d6128c009816101f200ac32a831d03fa02740158093017211fa00fc011033601b40098161001e03e407a802b012600f406e81fd00ae007c25380190a89066e05e801102c2003c71383bb02c2050407c80fb0056024c00c81e707c237241b886cb0a8a1a7c02e416180221a1c092806d028602f40078ed280c32cf404e853700c205820c0c02b0c2904ee01585a480eb070c03a81c5038e2c7203ac1cf184d01be0158075034e06047e782d900de02f41a1813b012608242c083df0b423a7c0ce861c830301d403783430056024c226807505b201bc01580bd068604ec0d38093056e1a640c08505061a09ac58a8c530376335a09dc1a70bfa15ca037c1a7005601bc2b9807f02763ea42d1413b834e01bc01586a3033501be0d3802b0c2a01ba03bcc290cfa32ca037c06f00ea069c01586ab0e0a0d9406e406f834e00ac011806e80eb069c015853700ea00ac0498b3d00ea069c01586810b4a3ff403b813b0356444c0cf413b8d02383203bc02b0b4a3ff403a83450ade0d2203ac01103460cfc00781a7005619c403a80930d12138409d85451b7e165c1f081e701ba01dc1d183710356092410041a38022003c0d3802b0ce201d40168093068e00640d181ab0d1213842a28dbf06ca0f840f380dd00ee0dc40ce869f05ae19520d1c019034e00ac33880750056024c27085451b7e079c2b9407180e23f720cec5050a0e080c00981a283372cf4049419981ba03e407a803882fb00b432d417b88560af44964179932228f42078a4c82ef196c22f41718a7636e20a9c02d09de196c2fb8af4810734d445c40678cb61342027cad9155e0a14569402195b62ac41428ad4803300ac2c880bd09c205f400c8e3f0b0237d40498067009d00660158591017a00642c283d702a6008200cc02b012600642c880bd09c205f46fb804e804300ac2c890d10032024c010802b00cd006601580bd0b02168488d813b09c2024434f8105067e044401686551c16087c3408093001e38440b8801903de020c3338177042a2e546178c3d029e177a0bbcb4702e72de41428b6e82e3446c00984ef0b02068c6a4863b00c6199c5578215153a0a1454d413b805616446fb813a8297131c4ad84ef0b8104ee05e802b09c204ec2c8809304120f7c0b88144827700ac2c880bd043e14fc2d0857d0afe00ac0498acf09c2052c7f0813b04162e320b8d12d09a1054e26e8df708b9) (ReplayFast.packedGroup 6 0x73c007802b09c204fc140912d1bfe132428885ef01c6256c021c4eb0c71000e02280390782005c11781cf03ca00ac027804300061c6402d40038006307c6538b731902028c687400381562cfc6078c350672072c0018ddb04e102ae1428c9b16d631e467980a38156110a033c17d1ab630e46898719050a33da021c039008a079c00b81e500560f3c033817d0086016c268404382fa140c38c804280cf00e41e7804503ce06ac0f2802b09d604fc00783f302fe37fc26884ef018a191c051404f808a00e409f81e703560794015804f0a061c642758067079e010c2778f2700ad010e010804280cf00ac02784eb008a1c6400b81e519ee30e41428d12809f00e402281ab0782005c0e781e5001e00b4015805b021a199c033849b0be2067405b804f186e05cc01880511a220a1467a404f805a019c277804f027e015c31e84d080b704fc140912d1bfe17bc02d817d15ea015c6ad405b805a22fa022c02b09d6011202bc3d50e79011601c81e70356073c0f2800f01de0f541e7804500ae374477f805b0a2211142f780d3193a052a069c2a107e60a7c295405b807203bc1ea83d3035600ac0f281cf002e011402b8dd11dfe003c0ce84310aaa152c2de825d00b6023e00780cc80b709f422e82a300b6049c06d900d011e051202dc12300b5015e1ea83d300ad016e0f4805a808b00e407783d507a6079402280578d8a02142fb4045807203bc1e783d507a6073c0f2802b01a6144422285ef0bd217b43248eff01c603dc12f826300ae0c340eb804508e6421426340f7865a13c482940d3807206ac0e781e5001e00ac0ce85f51dfe038c21880d304bd03be01c81ab002e079461c8be50512356c6e88cf681c70a8414f825e81a7065c16f40cb8212198a062c00f00c21a0a059c20704c502c62fb86df00fd00e60158017007243f42758d5a80f305f46ad405b8e0a01fa01cc0391bf615fc03c80b303ca00b4015805b08660a3c06580c509d6003c0368e070d89016e01c9103005600e405981e5001e1b942758533090a06fc873800f21a20664362403981660794007802d005600e432e90fd00b6034c3628121023a42f40f48195085a0374058806c81a743f4857405ba1fa134201cc079039e00e41308263016600ac06981f900b5034e87e80d280b71214016817d0c8213bc191805b204a12ec070c0dd051d034e0f2802b09a20a9c070403981660794016802b0072197405dd0fd0d8901fe116807f006a0e744bd407f873a23ba01cc00f005a03d407c8039034a10ca03cc4850166073c0f2802d005615ec7f98dfb0a7a14ec03f8ef104b602ec1fc8f9501b6170403c8fa501a60386016865d05be1342069c6110581031e01580c182fa030203fcff30a7602cc0f2802b018e01fc27580d280ff3fcc29d857b090a439c03f817d0b82189427683f115e60f92063cff30a76031a03fc02d0b7e10bc219807f01b9031e2758d00818304241968d3e817728cc21b40b78a96154412f40b38ac2005c0e781e50056439c242912d1b6e3ae47a580b302e213ac0b08eff0542097412f857b0b820fe46ad40b386460a7c0be90fd1dfd01e612f81591fe5009606080c7001e041c833806d01de04a40938025090d010e22f84d121fe0f92020cc3917ca0a2467b402580f20b7a00bc0b3004a02ec01a8041002e1014016802b119a0454190802d0056045420288d3081e231402185eb04521ce417683271c563fec0a94043801e12740db835b07663b7407b848703450096020802b008602dc0218041005a009400784e1019b04d478080c7018203fa021c017080a010c06683ff0dc21002021c0b3017600d402080170086290c43040b3802e101400780e101662b0478f80cb0966130c1de81448167038c20480bb006a0104202858d10c633a483380b30262229a071c0e10782010400b8405005a00ac08a8d8d0049038602080bb005a03840158115118a101c2f088d281c300d420484131182178442f40bb805600b400b8041017e02ec04140bf882e22e205dc0bb033e290c35040bb948e290c0cf4041880a181c01580e3017e089c02080350bfa057a020c4050c0e00ac2fe814c802f038400b802b046a03f4202800f01760ee427083db21ae08dc69a80350082051409a80438832217a020c4e10772010450380f7034a010c71783fc846f13840078d8f06be032c0d2801f01ea051205dc5ab080a02ec86b86a08177163401a85e10176250211ac0fd0056005c202802d046a04b47d388cc846b00ac2028017005a03842d5858d046e296411c892911ca08d211cc307117108de1dc8237019a04d477a4237806a16ac2c6802d12a60bd411ac6350e96388c31440fd802e03842028417082a0f042bd85ab1bf600b401580fd147a095445c40bb817635f2059c8d70c0e252200bc0e1002e02ca07ec58d006a03f40a9c02d12a6181c47040fd8bc602ee39c8e2b05ea18d2059c57b090a170200bc0e10af6170428886250056101400b825b01c6096c78080b6802f0384016802b0166067c114841111aa005c46b40b7805a067c01a81150822218a059c1cf01c215ec07e85c10aa6152c01584050176089c1d38457094a02dc00783a907620d7c01c844702a602cc1e840e1805613ac070422d805a23c401a897c845300ac7538114833f22e420888b4829b29c40a6415f9a6e)))) (q (q (ReplayFast.packedGroup 6 0x16e02d84c681072284041814911763e3c42e40839176000e45c800301e203ec41b82728007029445984e11172125c00182730766020c0424003814a22cc270865d117202ac037839d0006101474d819e8157112432e8f9c8107020c458835306123fb2052c593019222e405f849704d901ce0168176808f011c45e406b808e21aa033c66d12560c0c507401f8b6e007a023c04709ce019c039830b026601ac267862b0e721d0c3428e2b1c7618cc31a846f08c611a42d581511fda1bfc05283e7080a0ed41ff88a680e7019c039885b008e3a9c1768eaf115901ce18b837500d5019e3178067005a19640378013008e133c085807304e617dc24789c3073a35b43a184050df2112c1a983c7015635dc1768eaf07ba233a055c047005a0d847578d7a80e7011c016868b10da35ec1618e9080cf019c78a827280cf011c718848f13861cfc381806700e60c2c09e407385da0c2c43481930a9e2152033c047089217dc4e187391c561af441b8e3100563b14434813303e63cfc44f83150b69011e016804700ce09cc4e187391c5601bc18b88ab1c62219c6a388de80cf00b426f849f01f6019c70b886705fe3c54455406781f63aec08a4047805a00ac45c82f5008e0dec4554047805a00ac08a813511720bd40ab88df00e6019c139804709d1012611981b9009202b435440a982ce05a40b58c488147035404cc343003102567aa8139038501e632f818280ef070c04a818880cf0bd4307406180de004a02dc5ef0b05016608b81c680af088401540518a8a0072027cb3d0361011604e81ff1ee1010e5b8828716650036100800d0016083c0fa816d033601ba020c13f0226419c0aa82b10b120f9201ec03d0baa176c6b5403d9aae173c6ac402199e22f8c1438d0a802b00f442a4013805613ac001c1e50086005405d84e11d9600ac0f28003002a010c01080bb0b5a1b1429d802d002637dc79385f70082179432583b30aae1064079402183ca010c00a86c50a062a940108003001e00ac00990fd1bee17dc02084e10bca0ecc02284c3026a0f6c194822708a20d9c154848b0702007a022c01503ca010c06186c480870054010800300560a0402d80431f5e011414f843106563d7c28885ed0bde439c1898648808b34fc753804300ca0a9402281448087131409b8135193a03b426482a50c96010a022c4b509be192c0b8804399c634fc19b817a802f40746b8401580b6005c6ff80fb01e20084001800f005604740908043002a039403283291a7e004e00990fc8087000c016802b0bee338c68083ad04e63d8c1b183691141005e01584eb002d00f601a8872802f008416d802b03ca000c01080fb008617dc00b803d19c5010e2fb811d0dbd00f6437826910e5005e07a80fb005600b432e813f0042079408e80e5080a005c07c800f05b602d403f403989e213bc489832f15bd009607c806d0b6e02a2010c00303ca00b4015865d004a137c0108039006e13442f28df6806f17b48964025805600b432e81cf03ca17dc77f84d119c62bd409f8281225a17bc87383d11a4632546238d4d171a0f040de8036804300b432e84df004a00e409f802109a2338c57a912d0bde13dc28890e7015e13e41e78b751ab643bc19c8178804300b432e84df007204fc220800f0a7643f47938df71ba2114c27c802106ba13dc02b86490776019c02c822680733bfc22f90e91ba10096016865d01f63bfc1d990fc80270f4c1e081cf03ca004c2fb80171a9a325462380371719005e2fb8ce30bee069c62386df038244dc6b3401387aa0f4c5824003808a000c08e803900260f4c27d8003008a048401e804f0072004c1e783d507a6079c0e7800f005a00ac00b80f501f2033406f8025033a11140218435075e12041f2862121fe0302021c0f901ea207c0d28d0300d90096007802d075610d41bf81a51e09005e0f281cf007a000c071802b005a197402280b30242009416d8017016100f60f2804f00a2010c3828003008a0464090802b007206ac0f38013007a05f41e98017001e0b7c03b819d0b821114306806080ef00ac2de83a7075602640da815d00fd0186276861a807b0f3c00784ef06d616ec01e844507c9010e00180450242004c01c81e70356003c01582570aaa0674021844509da0fd415782de80a3013c0098003008a00e40f381ab03ca003c016802b079a07a412b855504b206742228121023219740ad86650c7213b41fa848b0bca031a027c039005606ac0f38045000613ac0278013039e018403b805101c637fa03bc3d309f617da028c1e5005600e400184eb0356079c022804f002601841e98017039e0474090809900a20b6c059856d004a15440d6807e80c3152c20d85c080a3000c01582df03b200e427581ab03ce01140278121039e098412f80250659013e00784ef07e637fc16f80fb024204642fb849b0be211f403b86f28027011401c81e70356005c0e781e5001e00ac270813f009e13ac02884ef00c2356c00983a70bee187c6c2405189d60f0403c8c39170a32346678ae321fe00c4028895b074e17046ac404f80720f0400b81cf03ca00ac027817d18722e146468ccf0146354a027c045009e02ac2f880b781f617da055c05b001e00e40d581e700c21384022801706d6192426083db1ab61154868405b805613aa027c04501d2000c01c81e70356) (q (ReplayFast.packedGroup 6 0x1cfc71d87030c323fb42eb85dd19b900462678005005602c2001c03909be1104019801b000a004c01580510006283c008803d008229242908a8715e2123424a8a3f215e13ec026810b07261192020c4cf000a004c015805100821a6c05d83b505620ee40b08a4f08c2296a020c0050056004c00884cf06b63fbc51f403d999e355c01e85d90a42354c1ee854b01ad004620284170822292431f8a4e800700cc2678039002a0014015800f005a125c6c987430e7e38ec3818e5b09ea12bc202800300221c6c03480e50102248201cc005038e004c02885f7006f35b4623852f171a338c2ec85cf0bb6359c6b78d5b02562ee40448017034e44dc36f4033800a00ac016801b141a00540f880511d4e295c49480a7028e04b452c84e10c22192c310804d012e294200dc015000a00ac016801b1d4e295c7c78928804b176468c401b8522006c00a8005038e00ac00780511d4e016426f80fb215e0ddc27d806500ee15040bf401b8522005400281c7005601442248ea70bee34fc06080671f5a0d8c07886c4802b00cc00281c7005601442fb8af3003600dc09f8141002a2bd4268804500820acc0e2824f064600940424015800a071c01580330bee006c01b805115e60a9c6328af519c6010462382db0352005403f840514a900de0288eff053e1b1200dc0330bee001401581c700a2027c01b86c504f610c4141801b0a12145c2f785ed084e0814052824f1e02058a01bc0050056071c04f82df00a22bcc09f814115ea00dc45b8091048500de08c80f901ea050407882c3000a00ac007802d038a093c047807d00da35ec055827300be177c05f8866806700cc128803701f6137c02884770c9218842e34037800a00ac0198073049e137c0e38037011e02140f1811b009900ce26f8441000a071c01582b1007200cc195832f026a010427b804500b900ce26f8441066200cc002801300a2016e04e8d651ac2173c66b403989e213bc1974033800a00ac0288039000a071c01b802b00b600ca02ed0fb0159016e00281c7006e00ac0f182db013100ce00590ae806300cc1ac86d30135005e0188016808b0ac402d8243098e1884755400b8bee10a42b882df09f6042c1ca8dea800b01bc022813b07be0144270805d067a04440a280b700160b64002806b207234fa005c045043601741ef813b09c2051408280b7067a0144007817f044a14f416c85330a4a04440058ec30122021c1e08ce300e2024c61f8c31169230cc5cb814f1fa2157c802409380a208545c6407196e2085460e405d803201160228071067a025418a821f00ba02bc1ab8093017902560f7818700b901160f585f71c0e110426f81db0146025427b8621008a02f2051c0b7014101c6028834700e20b74235409f80a213446ff8efe80cb0144032409989be014407d849f0c620ddc032407381f6004c128824f038e137c780832d00e60a7c0288099013a33e41448c3e80e70ddc039409d874a33742e585d919c102665f68bef0b962fa204ac1bb21fe07ac70240798192008c7e685f7004600b46984065865201942d6407780a2032a031cb8b00af17645c3404f8bb2323a010c05100410116260869b1e9603642b44023804601440228181009d008e0118051008a015c0ee804e80af01441a2809900ee09440118057005607ec0228051005616540314077805602640c3805780a20114027402380a20114027802300560844028814280470b7404c805100560d14011821d01b9008e01581250446015c028834505da02640f881ed035e008c18e831506362154440887102660b9c18b40238056014401140578056014402b853903aa01e202bc09900a20d14124802b012a02640288345049200ac03b8099008a015c080809900a20d1404e802b0492080c02b80e0813b0874015409980a2011404e4063996a349c2e98d2a808b014409d802b02863d5427084bf097213140318044812700ac0a0809280a3027c275802b028202641ab800d07ae00fc02881fd1e5202f204cc099017a13aa04cc4eb0056028c0f580c3013e05041a1809907c21cdc02e4099813213aa061c09f09d60d0c0158719003201c204fc4eb0686006405e802b018613ac1a1802b0146027c0158225019a01c2061c357018503366dc80ed1d71016e140805a8013434c85d80090a220682058c013006a01540338fd10c561ce439f86bd0d6a0b8c14681f102ea007204bc4d3002600b452b80a70c56124c0968f4f0e8603c437c8ed701850166529844f141501460b280b1043203aa01bc03700b2014405b84d0806f016489685ef050200dc38c8dff028204fc0288af5098e031c1588097004a1e7c08d4025801e047c01240c78026007202cc0511dfe37b422f805189d6016401583430132031c028805d0c2e027c0f58535059a3c9c1f240c78132031c01540599bda13ac0158099019a016403840cd89d602640158051018f088c1ab80c5817a030e2708102816700a404d40af82de02bc10c80b31959027e04f86b6815f02bc59840bf8c3239dc6d340bb89c20f8205ac693016a2dfc0068b8c816b0864697800d1ad9027e04f8bd50d5e1b6c10c82871655027e10a821716ee0a1404f40b397a20a1c65040b182ca2d9c10686cc815f2dbc1438b78815b00b432d86c4815700d416d8082814b1a3c324408581ba011e023803500d5) (ReplayFast.packedGroup 5 0x9455b8c9318ea322c0058038804b022c0128cdd1ad616a402040258116408c354867b00810086009800f0006014464a8b29171a338c6b6808b008219cc1f181b9078a15e45dc8c65039a35ba00fc3c900a5005e0378016803b082c67140178036004c00b800300a2007c0248043004a011c016801d00420a1c63f808b008219cc1f183c50af2315c3118cfe804300b4009800300a22f245ec804503aa1544170812f004100760e48013004a000c0288035050e2f2400e8b90806b000c0288c7f175600762bb801d006a402a024c017003e012429c80cc8093004c007800300a232545948ce3171a35b40458041039219dc339866b07c612a41e28579177231943118d6e803f004c028801f19c6359c2ec8d6c803f43ac009801f004a1764023402d801e01440168afa808f01445e9828719450096028810e803f014400f8be8802f003c00180511a462c74643806f0026347c5bd808b002e32bc020867307c60f140dc857918b600945d7401780a2004c68f8c270a5e117c0018c8716f6022c00780cd0a6a01d400b404597a62fb401b8bc2804b348431180248083022c059403d96d23374660808b047a408a01dc04b031606441188cd6806700a400180510bb2323c0198c6080730bf46474037805200ce1e2808b0b1d00b60078051163a0a1c58c401f80a234641438cf8803b02340244011801e000c0288b0d04262c9a007c01100a2003c01d81e116d200540098062801f0044007805116f62d241458285171a2ccc38c8b70801f004408e8051001e2e3200dc00300a2082406340118006004400d80c6801f003c2fb81230882432c26f87271d7202842f2801e8037004400180510411004601d801121a6005400980511ada004401d90d300a2338c0f0803b0022434c02885d91acd004601d80150026078400180510022323c64985d918e9004601d8011002b189c002401183a601440088c5303c2335c2a3808b034e00b40098cdd00b6149c33f85d7174e333c06d83f91f2a10d41e08385074208ac662401183ba00440d381e100a2082c0158013002a08c419c801b0bb2151c2ee8d5704e21ac4356866100f606345db829101b6020a00dc2310416004c04580511ac215dc35240158416004c0e981e100a231842ec8c628023000c0288caf190e082c009801d1a3e078401240058006014405a8cdd019e2da2001c0151d4e0044001801500a217dc26f80050c22192c310804c800b000c2fb80050056003c08580b9008d004600281c70026014401b4003800600d400a8051005a004448d82ef04ea33c479c80511a7d00462678003006a0154008862b092e001400980510e86))) (q (q (ReplayFast.packedGroup 4 0x2ee42ec8d6f18ca188c6b3400180c2003c0288b2719ba001c0018051003600fc1eb8015192635b439b80410712352c33b8673034e198433583e30012318c0ea8d6107160002004c04b0462002a003c00f0006014403780130012007c0038b27192633746318041046206cc02586770ce619841f1800b8a02063a003c01f0012005c037801b0042000c02880250d3a00a40038ab318963174005808b052a3182003c06f0026006c004801f002e009434e80290042434c01390bb0bd2001c0018051006e00b455b800a800f000c054805118ea2f4c2128cc518a6328c0458dc10696012c0738006805b000c0288037009d00a6009800f000601445868afb162a2c2c1e48231005e014a012c1df001e01440128b150bb22c92012c02103be069c00180510052009463a8c530116026c028800318ea004c33b86730cc20f8c01d803d04ea1944651402583be00ca00fc06f0036004c00b805116d2007c0ef8062803f01bc00d805116d2004c5c58aa1002e008400580568013005c00d800300a2074416f82a1054e00245ab8b8305c22dc2004c0170036074416f806f0042002411782a7055a01442a1838721a6009c34e800f003e009412c815b0109007e009800f00060144586801f164d009600b806f003600840e88009045e1a74009800300a2) (ReplayFast.packedGroup 2 0x4006802a800300040038051016e2e32000c01b0002018400380f1001e000c0288009161a2ca4008808b0e6e2c841e4852d045603440184009800200240038051030a0e246b385d919c500260378001034e002405b80068013000c0288c9519c6008404580411a4619dc33983390cd60f8c254858b078a)) (q (ReplayFast.packedGroup 1 0x50c000c01b000200ac002800100560d5c00181f5018a00640004003800e0004015800300a2007464a4005800a0b740fb4007800e01445c640078036) (ReplayFast.packedGroup 0 0x300f2001407d80011f390016011865c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23398 : (runProg 6 (evenMask 217) (s23398,get4 s23398 0) p23398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h29 h56 h58 h62 h64 h70 h76 h78 h88 h90 h93 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u30 := (R u62 (R u29 (R u26 Z1526 26) 29) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s23398 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4556,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,(R Z5578 u124 124),Z1091,Z1091⟩,⟨Z2047,(R Z7414 u30 30),Z2047,Z2047⟩,(R u43 Z3005 43)⟩,⟨⟨Z186,(R Z4798 u8 8),Z186,Z186⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5829 u124 124),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2235 107),Z7591,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3412⟩,⟨⟨Z512,(R Z5219 u124 124),Z512,Z512⟩,⟨(R u29 Z1583 29),Z6788,(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u49 Z2495 49),(R (R Z7732 u58 58) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3733⟩,⟨⟨(R Z931 u90 90),Z5382,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1828 107),(R Z7011 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2714 113),Z4196⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4604,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1130,Z5681,Z1130,Z1130⟩,⟨Z2080,Z7448,Z2080,Z2080⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z272 u14 14),(R Z4839 u8 8),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1388,(R (R Z6100 u64 64) u70 70),Z1388,Z1388⟩,⟨(R u107 Z2273 107),(R (R Z7641 u58 58) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3506⟩,⟨⟨(R u76 Z607 76),Z5268,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1615,(R Z6868 u64 64),Z1615,Z1615⟩,⟨(R u113 Z2520 113),(R Z7767 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3829⟩,⟨⟨Z985,(R Z5409 u124 124),Z985,Z985⟩,⟨Z1876,(R Z7110 u88 88),Z1876,Z1876⟩,(R (R Z2782 u120 120) u126 126),Z4266⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4674,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1161,Z5760,Z1161,Z1161⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7483,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3244⟩,⟨⟨Z340,(R Z4869 u8 8),Z340,Z340⟩,⟨Z1412,(R Z6468 u88 88),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R Z7666 u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3593⟩,⟨⟨(R u78 Z716 78),Z5291,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1658,(R Z6941 u70 70),Z1658,Z1658⟩,⟨(R u113 Z2556 113),Z7819,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3877⟩,⟨⟨Z1002,Z5467,Z1002,Z1002⟩,⟨Z1943,(R Z7201 u64 64),Z1943,Z1943⟩,(R Z2834 u120 120),Z4332⟩⟩,⟨⟨⟨Z141,(R Z4776 u8 8),Z141,Z141⟩,⟨(R Z1197 u88 88),Z5791,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u43 Z2212 43),(R Z7560 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3322⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4897 u8 8),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u29 Z1477 29),Z6658,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7686 u64 64) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3672⟩,⟨⟨(R u16 (R (R (R Z799 u8 8) u12 12) u14 14) 16),Z5320,(R u16 (R (R (R Z799 u8 8) u12 12) u14 14) 16),(R u16 (R (R (R Z799 u8 8) u12 12) u14 14) 16)⟩,⟨Z1771,(R (R Z6977 u70 70) u88 88),Z1771,Z1771⟩,⟨(R u56 Z2646 56),(R Z7845 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩,(R Z3996 u8 8)⟩,⟨⟨Z1031,Z5493,Z1031,Z1031⟩,⟨(R Z1994 u70 70),(R (R Z7263 u30 30) u58 58),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R (R u56 Z2864 56) u64 64),(R Z4410 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,Z5664,Z1096,Z1096⟩,⟨Z2051,(R Z7423 u88 88),Z2051,Z2051⟩,(R u43 Z3019 43)⟩,⟨⟨(R u1 Z195 1),(R Z4805 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1315 26),(R Z5840 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2240 107),(R Z7601 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3463⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5226,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u29 Z1587 29),Z6801,(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u113 Z2508 113),(R Z7746 u58 58),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3758⟩,⟨⟨Z941,(R Z5387 u124 124),Z941,Z941⟩,⟨Z1849,(R (R Z7032 u58 58) u70 70),Z1849,Z1849⟩,(R u113 Z2725 113),Z4220⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4626,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5690 u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2088,(R Z7456 u30 30),Z2088,Z2088⟩,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z318,(R Z4843 u8 8),Z318,Z318⟩,⟨Z1392,(R Z6304 u88 88),Z1392,Z1392⟩,⟨(R u45 Z2301 45),(R Z7647 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3524⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5272,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1619 u93 93),(R (R Z6883 u58 58) u64 64),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2525 49),(R (R Z7789 u30 30) u58 58),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3858⟩,⟨⟨Z990,(R Z5428 u124 124),Z990,Z990⟩,⟨Z1884,(R Z7119 u30 30),Z1884,Z1884⟩,(R (R Z2786 u120 120) u126 126),Z4279⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4698 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1185,(R Z5765 u124 124),Z1185,Z1185⟩,⟨Z2155,Z7490,Z2155,Z2155⟩,Z3258⟩,⟨⟨Z344,(R Z4876 u8 8),Z344,Z344⟩,⟨(R u26 Z1417 26),(R (R Z6486 u58 58) u88 88),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2329,(R Z7674 u88 88),Z2329,Z2329⟩,Z3614⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z5297,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R (R Z1677 u80 80) u88 88),(R (R Z6945 u64 64) u70 70),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R Z7828 u58 58),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3881⟩,⟨⟨Z1006,Z5474,Z1006,Z1006⟩,⟨Z1962,(R Z7226 u64 64),Z1962,Z1962⟩,(R Z2838 u120 120),Z4348⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4781 u8 8) u124 124),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u56 Z1210 56),Z5797,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u43 Z2217 43),(R Z7568 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3352⟩,⟨⟨(R u65 Z440 65),Z5196,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u78 Z1559 78),(R Z6685 u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7696 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5326,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1777,(R (R (R Z6981 u64 64) u70 70) u88 88),Z1777,Z1777⟩,⟨Z2670,(R Z7849 u58 58),Z2670,Z2670⟩,(R Z4012 u8 8)⟩,⟨⟨(R Z1038 u88 88),(R Z5500 u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2017,(R Z7286 u64 64),Z2017,Z2017⟩,(R u113 Z2928 113),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4578 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,Z5671,Z1102,Z1102⟩,⟨(R u56 Z2057 56),(R Z7429 u88 88),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z232 65),(R Z4812 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z5856,Z1360,Z1360⟩,⟨(R u43 Z2244 43),(R Z7628 u58 58),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3471⟩,⟨⟨(R u107 Z556 107),(R Z5232 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1591,(R Z6824 u88 88),Z1591,Z1591⟩,⟨(R u113 Z2512 113),Z7756,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3762⟩,⟨⟨Z960,Z5392,Z960,Z960⟩,⟨Z1863,(R Z7052 u64 64),Z1863,Z1863⟩,(R u62 (R u56 Z2745 56) 62),Z4234⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4637 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1149,(R Z5699 u124 124),Z1149,Z1149⟩,⟨(R Z2098 u120 120),(R Z7467 u64 64),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z329,(R Z4859 u8 8),Z329,Z329⟩,⟨Z1397,(R Z6348 u64 64),Z1397,Z1397⟩,⟨(R u109 Z2313 109),(R (R Z7652 u30 30) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3547⟩,⟨⟨Z618,Z5279,Z618,Z618⟩,⟨(R Z1624 u93 93),(R (R Z6915 u58 58) u70 70),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z7796 u30 30) u58 58) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3862⟩,⟨⟨Z994,Z5447,Z994,Z994⟩,⟨Z1888,(R Z7165 u58 58),Z1888,Z1888⟩,(R u56 Z2795 56),Z4288⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4726 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1189,Z5774,Z1189,Z1189⟩,⟨Z2195,(R (R Z7510 u58 58) u88 88),Z2195,Z2195⟩,Z3263⟩,⟨⟨Z348,(R Z4882 u8 8),Z348,Z348⟩,⟨(R u26 Z1426 26),Z6520,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2334 45),(R Z7678 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3620⟩,⟨⟨Z750,(R Z5304 u124 124),Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6962 u30 30) u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2605 113),Z7834,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3885⟩,⟨⟨Z1017,Z5480,Z1017,Z1017⟩,⟨Z1975,(R (R Z7236 u58 58) u88 88),Z1975,Z1975⟩,(R u56 Z2846 56),(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4787 u8 8),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1222 u8 8),Z5810,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u43 Z2225 43),(R Z7574 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3359⟩,⟨⟨Z459,Z5203,Z459,Z459⟩,⟨(R u29 Z1574 29),(R Z6700 u64 64),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7711 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3707⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5357,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,(R (R Z6991 u64 64) u70 70),Z1781,Z1781⟩,(R Z2678 u124 124),(R Z4028 u8 8)⟩,⟨⟨Z1042,Z5542,Z1042,Z1042⟩,⟨Z2025,(R (R Z7292 u58 58) u64 64),Z2025,Z2025⟩,Z2942,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4592,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,Z5675,Z1111,Z1111⟩,⟨(R u56 Z2066 56),Z7440,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R Z244 u70 70),(R Z4818 u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1382,(R (R Z6054 u70 70) u88 88),Z1382,Z1382⟩,⟨(R u43 Z2250 43),(R (R Z7634 u30 30) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3495⟩,⟨⟨(R u76 Z594 76),Z5252,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1605,(R Z6838 u64 64),Z1605,Z1605⟩,⟨(R u113 Z2516 113),(R Z7762 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3823⟩,⟨⟨Z979,Z5402,Z979,Z979⟩,⟨Z1869,(R Z7083 u88 88),Z1869,Z1869⟩,(R u62 Z2754 62),Z4250⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,Z5754,Z1154,Z1154⟩,⟨Z2102,(R Z7478 u64 64),Z2102,Z2102⟩,Z3238⟩,⟨⟨Z333,(R Z4863 u8 8),Z333,Z333⟩,⟨Z1408,(R Z6452 u88 88),Z1408,Z1408⟩,⟨(R u109 Z2321 109),(R Z7660 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3574⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5285,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u16 Z1642 16),(R Z6935 u70 70),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2552 113),(R Z7811 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3873⟩,⟨⟨Z998,Z5453,Z998,Z998⟩,⟨(R u109 Z1918 109),(R (R Z7172 u58 58) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2828,(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4770 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5782,Z1193,Z1193⟩,⟨Z2203,Z7526,Z2203,Z2203⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z352,(R Z4889 u8 8),Z352,Z352⟩,⟨(R u76 Z1445 76),(R Z6562 u58 58),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2357 109),(R Z7682 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3654⟩,⟨⟨(R Z774 u80 80),Z5315,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1756,(R (R Z6971 u70 70) u88 88),Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z7841 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z3985 u8 8)⟩,⟨⟨Z1024,Z5487,Z1024,Z1024⟩,⟨Z1990,(R Z7247 u64 64),Z1990,Z1990⟩,(R u56 Z2853 56),Z4392⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4792 u8 8),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1296,(R Z5820 u124 124),Z1296,Z1296⟩,⟨(R u107 Z2230 107),Z7582,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3376⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z5213,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1579,(R Z6736 u88 88),Z1579,Z1579⟩,⟨(R Z2483 u80 80),(R Z7726 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3713⟩,⟨⟨Z906,Z5374,Z906,Z906⟩,⟨(R u107 Z1815 107),(R (R Z6999 u58 58) u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2694 49),(R (R Z4040 u8 8) u124 124)⟩,⟨⟨Z1072,Z5560,Z1072,Z1072⟩,⟨Z2032,(R Z7410 u64 64),Z2032,Z2032⟩,(R (R Z2996 u90 90) u124 124),Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4558,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1093 u93 93),Z5580,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2048,Z7419,Z2048,Z2048⟩,(R u43 Z3009 43)⟩,⟨⟨(R u76 Z187 76),(R Z4801 u8 8),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1306 u93 93),Z5831,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2237 107),Z7593,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3415⟩,⟨⟨(R u43 Z531 43),Z5221,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1584 29),(R Z6792 u64 64),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2505 49),(R Z7733 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3735⟩,⟨⟨Z932,Z5383,Z932,Z932⟩,⟨Z1833,(R (R Z7015 u64 64) u70 70),Z1833,Z1833⟩,(R u113 Z2718 113),Z4206⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4612 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,Z5682,Z1139,Z1139⟩,⟨Z2082,Z7449,Z2082,Z2082⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4840 u8 8),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1389,(R Z6122 u88 88),Z1389,Z1389⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7642 u64 64) u88 88),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3517⟩,⟨⟨(R u76 Z611 76),Z5269,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1616,Z6874,Z1616,Z1616⟩,⟨(R u113 Z2521 113),(R (R Z7768 u58 58) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3830⟩,⟨⟨Z986,Z5411,Z986,Z986⟩,⟨Z1879,(R Z7115 u88 88),Z1879,Z1879⟩,(R Z2783 u120 120),Z4268⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4676,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,Z5761,Z1164,Z1164⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7484 u58 58),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3246⟩,⟨⟨Z341,(R Z4870 u8 8),Z341,Z341⟩,⟨Z1413,(R Z6474 u88 88),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R (R Z7671 u58 58) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3595⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z5292,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1664,(R Z6942 u70 70),Z1664,Z1664⟩,⟨(R u113 Z2557 113),Z7823,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3878⟩,⟨⟨Z1003,Z5468,Z1003,Z1003⟩,⟨Z1944,(R Z7214 u64 64),Z1944,Z1944⟩,(R Z2835 u120 120),Z4334⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4777 u8 8),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1198 u88 88),(R Z5793 u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u43 Z2213 43),(R Z7563 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3325⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R Z4902 u8 8) u124 124),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u61 61),(R Z6670 u64 64),(R (R (R u29 Z1488 29) u30 30) u61 61),(R (R (R u29 Z1488 29) u30 30) u61 61)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7687 u58 58) u64 64) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3675⟩,⟨⟨(R u16 (R (R (R Z803 u8 8) u12 12) u14 14) 16),Z5321,(R u16 (R (R (R Z803 u8 8) u12 12) u14 14) 16),(R u16 (R (R (R Z803 u8 8) u12 12) u14 14) 16)⟩,⟨Z1772,(R (R Z6978 u70 70) u88 88),Z1772,Z1772⟩,⟨(R u56 Z2647 56),(R Z7846 u58 58),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R Z4002 u8 8)⟩,⟨⟨Z1035,Z5494,Z1035,Z1035⟩,⟨(R Z1995 u70 70),(R Z7271 u64 64),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R (R u56 Z2866 56) u64 64),(R Z4412 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,Z5666,Z1098,Z1098⟩,⟨(R u56 Z2052 56),(R Z7424 u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u1 Z200 1),(R Z4806 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1321 26),(R Z5844 u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2241 107),(R Z7617 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3464⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z5227,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u29 Z1588 29),(R Z6805 u64 64),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2509 113),(R Z7747 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3759⟩,⟨⟨Z957,Z5389,Z957,Z957⟩,⟨Z1853,(R (R Z7033 u64 64) u70 70),Z1853,Z1853⟩,(R u113 Z2726 113),Z4224⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4628,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1146 u70 70),Z5693,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2090,(R Z7457 u30 30),Z2090,Z2090⟩,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z320,(R Z4844 u8 8),Z320,Z320⟩,⟨Z1393,Z6334,Z1393,Z1393⟩,⟨(R u45 Z2306 45),(R Z7648 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3525⟩,⟨⟨(R u76 Z615 76),(R Z5274 u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1620 u93 93),(R Z6902 u70 70),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2526 49),(R Z7791 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3859⟩,⟨⟨Z991,Z5444,Z991,Z991⟩,⟨Z1885,(R Z7127 u64 64),Z1885,Z1885⟩,Z2787,Z4282⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4700 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1186,Z5768,Z1186,Z1186⟩,⟨(R Z2176 u58 58),(R Z7500 u64 64),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3260⟩,⟨⟨Z345,(R Z4877 u8 8),Z345,Z345⟩,⟨Z1420,(R (R Z6487 u58 58) u88 88),Z1420,Z1420⟩,⟨(R u45 Z2330 45),(R Z7675 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3615⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z5298,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6959 u70 70) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7829 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3882⟩,⟨⟨Z1007,Z5475,Z1007,Z1007⟩,⟨Z1964,(R Z7227 u88 88),Z1964,Z1964⟩,(R u56 Z2841 56),Z4350⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4783 u8 8),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u56 Z1214 56),(R Z5799 u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u43 Z2218 43),(R (R Z7569 u30 30) u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3353⟩,⟨⟨(R u65 Z446 65),Z5198,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z6693 u58 58),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7697 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3683⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5337 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,(R Z6986 u70 70),Z1778,Z1778⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7850 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(R Z4016 u8 8)⟩,⟨⟨Z1039,(R Z5507 u124 124),Z1039,Z1039⟩,⟨Z2018,(R Z7288 u58 58),Z2018,Z2018⟩,(R u113 Z2930 113),Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4580 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,Z5672,Z1105,Z1105⟩,⟨Z2060,(R Z7430 u88 88),Z2060,Z2060⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z233 65),(R Z4814 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1361,(R Z5861 u124 124),Z1361,Z1361⟩,⟨(R u43 Z2245 43),(R Z7629 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3472⟩,⟨⟨(R u107 Z557 107),Z5234,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1592,(R (R Z6827 u58 58) u88 88),Z1592,Z1592⟩,⟨(R u113 Z2513 113),(R Z7758 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3763⟩,⟨⟨Z967,(R Z5394 u124 124),Z967,Z967⟩,⟨Z1864,(R Z7070 u88 88),Z1864,Z1864⟩,(R u62 (R u56 Z2748 56) 62),Z4236⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4639 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1151,Z5701,Z1151,Z1151⟩,⟨(R Z2099 u120 120),(R Z7473 u64 64),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z330,(R Z4860 u8 8),Z330,Z330⟩,⟨Z1399,(R Z6400 u64 64),Z1399,Z1399⟩,⟨(R u109 Z2315 109),(R (R Z7655 u30 30) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3564⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5280,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1625,(R (R Z6916 u64 64) u70 70),Z1625,Z1625⟩,⟨(R u113 Z2549 113),Z7798,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3863⟩,⟨⟨Z995,Z5448,Z995,Z995⟩,⟨Z1889,Z7167,Z1889,Z1889⟩,(R u56 Z2796 56),Z4292⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4728 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,(R Z5776 u124 124),Z1190,Z1190⟩,⟨Z2197,(R (R Z7511 u64 64) u88 88),Z2197,Z2197⟩,Z3300⟩,⟨⟨Z349,(R Z4884 u8 8),Z349,Z349⟩,⟨(R u26 Z1428 26),(R Z6526 u58 58),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7679 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3635⟩,⟨⟨Z764,Z5306,Z764,Z764⟩,⟨Z1731,(R Z6967 u70 70),Z1731,Z1731⟩,⟨(R u113 Z2613 113),(R Z7836 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3886⟩,⟨⟨Z1018,Z5481,Z1018,Z1018⟩,⟨Z1981,(R (R Z7237 u64 64) u88 88),Z1981,Z1981⟩,(R u56 Z2847 56),Z4374⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4789 u8 8),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1254,(R Z5815 u124 124),Z1254,Z1254⟩,⟨(R u107 Z2227 107),(R (R Z7576 u58 58) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3372⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z5205 u124 124),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1575 29),(R (R Z6710 u58 58) u64 64),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2435,Z7718,Z2435,Z2435⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5358,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,(R Z6995 u70 70),Z1782,Z1782⟩,(R (R Z2679 u120 120) u124 124),(R Z4030 u8 8)⟩,⟨⟨(R u29 Z1044 29),Z5550,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2026,(R Z7399 u88 88),Z2026,Z2026⟩,(R (R Z2993 u124 124) u126 126),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5677 u124 124),Z1114,Z1114⟩,⟨Z2076,(R Z7442 u58 58),Z2076,Z2076⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4820 u8 8),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1383,(R Z6058 u70 70),Z1383,Z1383⟩,⟨(R u107 Z2269 107),(R Z7637 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3498⟩,⟨⟨(R u76 Z599 76),Z5253,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1606,Z6843,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z7763,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3825⟩,⟨⟨Z980,Z5403,Z980,Z980⟩,⟨Z1870,(R Z7095 u88 88),Z1870,Z1870⟩,Z2770,Z4252⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,Z5755,Z1158,Z1158⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7479,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3239⟩,⟨⟨Z334,(R (R Z4865 u8 8) u124 124),Z334,Z334⟩,⟨Z1409,(R Z6456 u88 88),Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R Z7662 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3575⟩,⟨⟨(R u109 Z657 109),Z5286,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6936 u70 70),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7813 u58 58),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3874⟩,⟨⟨Z999,Z5464,Z999,Z999⟩,⟨(R u109 Z1925 109),(R Z7190 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2831,Z4322⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4772 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1194,(R Z5787 u124 124),Z1194,Z1194⟩,⟨Z2204,(R Z7530 u64 64),Z2204,Z2204⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z386,(R (R Z4891 u8 8) u124 124),Z386,Z386⟩,⟨(R u76 Z1447 76),(R Z6568 u64 64),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7683 u58 58) u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3656⟩,⟨⟨(R Z775 u80 80),Z5317,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1768,(R (R Z6972 u70 70) u88 88),Z1768,Z1768⟩,⟨Z2628,(R (R Z7842 u58 58) u64 64),Z2628,Z2628⟩,(R Z3987 u8 8)⟩,⟨⟨Z1025,Z5488,Z1025,Z1025⟩,⟨(R Z1991 u70 70),Z7253,(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u56 Z2856 56),Z4400⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4793 u8 8),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5823,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2232 107),Z7584,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3378⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z5214,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1580,(R Z6763 u64 64),Z1580,Z1580⟩,⟨(R Z2484 u80 80),(R Z7728 u58 58),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3716⟩,⟨⟨Z921,Z5376,Z921,Z921⟩,⟨(R u107 Z1818 107),(R (R Z7000 u64 64) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2708 113),(R Z4048 u8 8)⟩,⟨⟨Z1078,(R Z5569 u124 124),Z1078,Z1078⟩,⟨Z2043,(R Z7411 u88 88),Z2043,Z2043⟩,(R (R Z2997 u90 90) u126 126),(R Z4504 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4560,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1094 u93 93),(R Z5585 u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z2049,(R Z7421 u58 58),Z2049,Z2049⟩,(R u43 Z3015 43)⟩,⟨⟨Z190,(R Z4803 u8 8),Z190,Z190⟩,⟨(R u26 Z1309 26),(R Z5836 u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2238 107),(R Z7595 u58 58),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3460⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5223,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u29 Z1585 29),(R Z6794 u88 88),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2506 113),(R (R Z7739 u30 30) u58 58),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3739⟩,⟨⟨(R Z933 u90 90),Z5384,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1837,(R (R Z7026 u64 64) u70 70),Z1837,Z1837⟩,(R u113 Z2719 113),Z4214⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5684 u124 124),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2084,(R Z7451 u58 58),Z2084,Z2084⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨Z300,(R Z4841 u8 8),Z300,Z300⟩,⟨Z1390,(R Z6232 u64 64),Z1390,Z1390⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7643 u30 30) u88 88),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3519⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5270,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1617,(R Z6877 u64 64),Z1617,Z1617⟩,⟨Z2522,(R (R Z7774 u30 30) u58 58),Z2522,Z2522⟩,Z3831⟩,⟨⟨Z988,(R Z5416 u124 124),Z988,Z988⟩,⟨Z1880,(R (R Z7116 u58 58) u88 88),Z1880,Z1880⟩,(R (R Z2784 u120 120) u126 126),Z4276⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4684 u124 124),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1166,Z5762,Z1166,Z1166⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7485 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3250⟩,⟨⟨Z342,(R Z4871 u8 8),Z342,Z342⟩,⟨(R u26 Z1414 26),(R Z6478 u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2327 109),(R (R Z7672 u64 64) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3596⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z5293,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R (R Z1672 u80 80) u88 88),(R Z6943 u70 70),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z7825 u58 58),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3879⟩,⟨⟨Z1004,(R Z5470 u124 124),Z1004,Z1004⟩,⟨Z1949,Z7223,Z1949,Z1949⟩,(R Z2836 u120 120),Z4338⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4778 u8 8),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1199 u88 88),Z5795,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u43 Z2214 43),(R (R Z7566 u58 58) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3337⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z5193,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u61 61),Z6673,(R (R (R u29 Z1489 29) u30 30) u61 61),(R (R (R u29 Z1489 29) u30 30) u61 61)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7693,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3677⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5322,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,(R (R Z6979 u70 70) u88 88),Z1774,Z1774⟩,⟨Z2648,(R Z7847 u64 64),Z2648,Z2648⟩,(R Z4004 u8 8)⟩,⟨⟨(R Z1036 u88 88),(R Z5496 u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1996,(R Z7282 u64 64),Z1996,Z1996⟩,(R u113 Z2921 113),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1099,Z5667,Z1099,Z1099⟩,⟨Z2054,(R (R Z7425 u30 30) u88 88),Z2054,Z2054⟩,(R u107 Z3041 107)⟩,⟨⟨(R u1 Z206 1),(R Z4808 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u26 Z1329 26) u30 30) u58 58),(R Z5851 u124 124),(R (R (R u26 Z1329 26) u30 30) u58 58),(R (R (R u26 Z1329 26) u30 30) u58 58)⟩,⟨Z2242,(R Z7622 u64 64),Z2242,Z2242⟩,Z3465⟩,⟨⟨(R u107 Z551 107),Z5229,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1589,(R Z6817 u64 64),Z1589,Z1589⟩,⟨(R u113 Z2510 113),Z7749,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3760⟩,⟨⟨Z958,Z5390,Z958,Z958⟩,⟨Z1858,(R (R (R Z7036 u58 58) u64 64) u70 70),Z1858,Z1858⟩,Z2734,Z4228⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4630,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5695 u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2093,(R (R Z7459 u30 30) u58 58),Z2093,Z2093⟩,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R Z321 u8 8),(R (R Z4846 u8 8) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1394,Z6336,Z1394,Z1394⟩,⟨(R u45 Z2310 45),(R (R Z7650 u58 58) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3545⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5276,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1621 u93 93),(R (R Z6905 u70 70) u88 88),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2528 49),(R (R Z7792 u30 30) u58 58),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3860⟩,⟨⟨Z992,Z5445,Z992,Z992⟩,⟨Z1886,Z7132,Z1886,Z1886⟩,(R u56 Z2790 56),Z4284⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4706,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z5769,Z1187,Z1187⟩,⟨Z2177,(R Z7502 u88 88),Z2177,Z2177⟩,Z3261⟩,⟨⟨Z346,(R Z4878 u8 8),Z346,Z346⟩,⟨Z1422,(R (R Z6489 u64 64) u88 88),Z1422,Z1422⟩,⟨(R u45 Z2331 45),(R (R Z7676 u58 58) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3616⟩,⟨⟨Z724,(R Z5300 u124 124),Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6960 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7832 u58 58) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3883⟩,⟨⟨Z1008,Z5476,Z1008,Z1008⟩,⟨Z1967,(R Z7228 u88 88),Z1967,Z1967⟩,(R u56 Z2843 56),Z4352⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4784 u8 8),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u56 Z1216 56),Z5802,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u43 Z2222 43),(R Z7570 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3355⟩,⟨⟨(R u65 Z449 65),Z5199,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1572,(R Z6694 u58 58),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7702 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5354,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1779,(R Z6988 u70 70),Z1779,Z1779⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7851 u58 58) u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,(R Z4020 u8 8)⟩,⟨⟨(R Z1040 u88 88),Z5522,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2020,(R Z7289 u64 64),Z2020,Z2020⟩,(R u113 Z2934 113),Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z5673,Z1107,Z1107⟩,⟨(R u56 Z2061 56),(R (R Z7432 u58 58) u88 88),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z237 65),(R Z4816 u8 8),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,(R Z6042 u70 70),Z1371,Z1371⟩,⟨(R u43 Z2247 43),(R (R Z7632 u58 58) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3488⟩,⟨⟨(R u107 Z558 107),Z5248,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1603,(R (R Z6828 u64 64) u88 88),Z1603,Z1603⟩,⟨(R u113 Z2514 113),Z7759,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3765⟩,⟨⟨Z968,Z5396,Z968,Z968⟩,⟨Z1866,(R Z7080 u58 58),Z1866,Z1866⟩,(R u62 (R u56 Z2749 56) 62),(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4640 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1152,(R Z5706 u124 124),Z1152,Z1152⟩,⟨(R Z2100 u120 120),Z7474,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z331,(R Z4861 u8 8),Z331,Z331⟩,⟨Z1403,(R Z6442 u58 58),Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R (R Z7656 u30 30) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3566⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5282 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u16 Z1631 16),(R Z6933 u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2550 113),Z7808,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3866⟩,⟨⟨Z996,Z5449,Z996,Z996⟩,⟨Z1890,(R Z7168 u58 58),Z1890,Z1890⟩,(R u56 Z2797 56),Z4294⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4768 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1191,Z5778,Z1191,Z1191⟩,⟨Z2201,(R Z7520 u58 58),Z2201,Z2201⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z350,(R (R Z4886 u8 8) u124 124),Z350,Z350⟩,⟨Z1431,(R Z6532 u64 64),Z1431,Z1431⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7680 u58 58) u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3641⟩,⟨⟨(R Z772 u80 80),(R Z5311 u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1742,(R (R Z6969 u58 58) u70 70),Z1742,Z1742⟩,⟨(R u113 Z2614 113),Z7837,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3982 u8 8)⟩,⟨⟨Z1019,Z5483,Z1019,Z1019⟩,⟨Z1983,Z7244,Z1983,Z1983⟩,(R u56 Z2850 56),Z4384⟩⟩,⟨⟨⟨Z177,(R Z4790 u8 8),Z177,Z177⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5817,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u107 Z2228 107),(R (R Z7577 u64 64) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3373⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z5207,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u29 Z1576 29),(R (R Z6712 u58 58) u64 64),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R Z2456 u64 64),Z7720,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3710⟩,⟨⟨Z883,(R Z5360 u124 124),Z883,Z883⟩,⟨Z1784,(R Z6996 u70 70),Z1784,Z1784⟩,(R (R Z2680 u120 120) u124 124),(R Z4032 u8 8)⟩,⟨⟨Z1065,Z5551,Z1065,Z1065⟩,⟨Z2028,Z7401,Z2028,Z2028⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4600,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,Z5679,Z1126,Z1126⟩,⟨Z2077,(R Z7443 u64 64),Z2077,Z2077⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4821 u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1385,(R Z6062 u70 70),Z1385,Z1385⟩,⟨(R u107 Z2270 107),(R Z7638 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3501⟩,⟨⟨(R u76 Z605 76),(R Z5255 u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1607,(R Z6847 u64 64),Z1607,Z1607⟩,⟨(R u113 Z2518 113),(R Z7764 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3826⟩,⟨⟨Z983,(R Z5405 u124 124),Z983,Z983⟩,⟨Z1873,(R Z7107 u88 88),Z1873,Z1873⟩,Z2779,Z4254⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4664 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1159,Z5756,Z1159,Z1159⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7481 u58 58),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3241⟩,⟨⟨Z335,(R Z4867 u8 8),Z335,Z335⟩,⟨Z1410,(R (R Z6458 u30 30) u88 88),Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R Z7663 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3589⟩,⟨⟨(R u109 Z659 109),Z5287,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1652,(R (R Z6937 u30 30) u70 70),Z1652,Z1652⟩,⟨(R u113 Z2554 113),(R Z7814 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3875⟩,⟨⟨Z1000,Z5465,Z1000,Z1000⟩,⟨(R u109 Z1931 109),Z7198,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2832,Z4324⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4774 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),Z5789,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2206,(R Z7551 u64 64),Z2206,Z2206⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4893 u8 8),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u76 Z1456 76),(R Z6622 u58 58),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2360 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3658⟩,⟨⟨Z776,Z5318,Z776,Z776⟩,⟨Z1769,(R (R (R Z6973 u30 30) u70 70) u88 88),Z1769,Z1769⟩,⟨(R u56 Z2639 56),Z7843,(R u56 Z2639 56),(R u56 Z2639 56)⟩,(R Z3990 u8 8)⟩,⟨⟨Z1029,Z5489,Z1029,Z1029⟩,⟨(R Z1992 u70 70),(R Z7255 u58 58),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u56 Z2859 56),Z4402⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4794 u8 8),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5825 u124 124),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2233 107),(R Z7586 u58 58),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3380⟩,⟨⟨(R u76 Z500 76),Z5216,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1581,Z6779,Z1581,Z1581⟩,⟨(R Z2485 u80 80),(R Z7729 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3719⟩,⟨⟨Z922,Z5377,Z922,Z922⟩,⟨(R u107 Z1819 107),(R (R Z7005 u30 30) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2712 113),Z4190⟩,⟨⟨(R Z1089 u93 93),(R Z5574 u124 124),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z2044,Z7412,Z2044,Z2044⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z5663,Z1095,Z1095⟩,⟨Z2050,(R Z7422 u64 64),Z2050,Z2050⟩,(R u43 Z3018 43)⟩,⟨⟨Z194,(R Z4804 u8 8),Z194,Z194⟩,⟨(R u26 Z1310 26),Z5838,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2239 107),(R Z7596 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3462⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z5225,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u29 Z1586 29),Z6796,(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u113 Z2507 113),Z7743,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩,⟨⟨(R Z934 u90 90),Z5385,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1841,(R (R Z7030 u64 64) u70 70),Z1841,Z1841⟩,(R u113 Z2720 113),Z4216⟩⟩,⟨⟨⟨Z35,Z4624,Z35,Z35⟩,⟨(R (R Z1144 u70 70) u88 88),Z5686,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2086,(R Z7452 u64 64),Z2086,Z2086⟩,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z315,(R Z4842 u8 8),Z315,Z315⟩,⟨Z1391,(R Z6302 u88 88),Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R Z7646 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3521⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5271,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1618,(R Z6880 u64 64),Z1618,Z1618⟩,⟨(R u49 Z2523 49),(R Z7787 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3854⟩,⟨⟨Z989,Z5425,Z989,Z989⟩,⟨Z1882,(R (R Z7117 u64 64) u88 88),Z1882,Z1882⟩,(R Z2785 u126 126),Z4277⟩⟩,⟨⟨⟨Z88,Z4692,Z88,Z88⟩,⟨Z1168,Z5763,Z1168,Z1168⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7488 u58 58) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3252⟩,⟨⟨Z343,(R (R Z4873 u8 8) u124 124),Z343,Z343⟩,⟨(R u26 Z1415 26),(R (R Z6485 u58 58) u88 88),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2328 109),(R Z7673 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3613⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5295 u124 124),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R (R Z1676 u80 80) u88 88),(R (R Z6944 u58 58) u70 70),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z7827,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3880⟩,⟨⟨Z1005,Z5473,Z1005,Z1005⟩,⟨Z1955,(R Z7225 u58 58),Z1955,Z1955⟩,(R Z2837 u120 120),Z4346⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4779 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1206,Z5796,Z1206,Z1206⟩,⟨(R u43 Z2216 43),(R Z7567 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3351⟩,⟨⟨(R u1 Z414 1),Z5194,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u61 61),Z6677,(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R (R u29 Z1490 29) u30 30) u61 61)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7695 u58 58),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5324 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,(R (R (R Z6980 u58 58) u70 70) u88 88),Z1775,Z1775⟩,⟨Z2664,(R (R Z7848 u58 58) u64 64),Z2664,Z2664⟩,(R Z4010 u8 8)⟩,⟨⟨(R Z1037 u88 88),Z5498,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2006,(R Z7285 u58 58),Z2006,Z2006⟩,(R u113 Z2924 113),Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,(R Z5669 u124 124),Z1101,Z1101⟩,⟨(R u56 Z2055 56),(R Z7428 u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z231 65),(R (R Z4810 u8 8) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R u26 Z1330 26) u30 30) u58 58),(R Z5854 u124 124),(R (R (R u26 Z1330 26) u30 30) u58 58),(R (R (R u26 Z1330 26) u30 30) u58 58)⟩,⟨(R u43 Z2243 43),(R Z7626 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3470⟩,⟨⟨(R u107 Z554 107),Z5230,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1590,(R Z6819 u88 88),Z1590,Z1590⟩,⟨(R u113 Z2511 113),Z7754,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3761⟩,⟨⟨Z959,Z5391,Z959,Z959⟩,⟨Z1862,(R Z7041 u88 88),Z1862,Z1862⟩,(R u62 (R u56 Z2736 56) 62),Z4232⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,Z5697,Z1148,Z1148⟩,⟨(R Z2096 u120 120),(R Z7466 u58 58),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3211⟩,⟨⟨Z328,(R Z4848 u8 8),Z328,Z328⟩,⟨Z1395,(R Z6342 u58 58),Z1395,Z1395⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7651 u64 64) u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3546⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5278,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1622 u93 93),(R Z6913 u70 70),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2529 49),(R (R Z7793 u30 30) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3861⟩,⟨⟨Z993,Z5446,Z993,Z993⟩,⟨Z1887,(R Z7136 u64 64),Z1887,Z1887⟩,(R u56 Z2793 56),Z4286⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1188,(R Z5771 u124 124),Z1188,Z1188⟩,⟨(R Z2178 u58 58),(R Z7507 u88 88),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3262⟩,⟨⟨Z347,(R (R Z4880 u8 8) u124 124),Z347,Z347⟩,⟨(R u26 Z1424 26),(R (R Z6492 u64 64) u88 88),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7677 u64 64) u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3619⟩,⟨⟨(R u16 Z732 16),Z5302,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6961 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),Z7833,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3884⟩,⟨⟨Z1009,(R Z5478 u124 124),Z1009,Z1009⟩,⟨Z1972,(R Z7234 u88 88),Z1972,Z1972⟩,(R u56 Z2844 56),(R Z4358 u124 124)⟩⟩,⟨⟨⟨Z173,(R Z4785 u8 8),Z173,Z173⟩,⟨(R u56 Z1219 56),Z5806,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u43 Z2224 43),(R Z7573 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3357⟩,⟨⟨Z455,Z5202,Z455,Z455⟩,⟨(R u29 Z1573 29),(R Z6697 u64 64),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7703 u30 30) u58 58),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3686⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5355,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,(R (R Z6990 u58 58) u70 70),Z1780,Z1780⟩,⟨(R Z2677 u120 120),(R (R Z7852 u58 58) u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(R Z4024 u8 8)⟩,⟨⟨(R Z1041 u88 88),(R Z5529 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2021,(R Z7291 u64 64),Z2021,Z2021⟩,(R u113 Z2937 113),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4588,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z5674,Z1108,Z1108⟩,⟨(R u56 Z2063 56),(R (R Z7433 u64 64) u88 88),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u65 Z239 65),(R Z4817 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,(R Z6044 u70 70),Z1381,Z1381⟩,⟨(R u43 Z2248 43),(R Z7633 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3491⟩,⟨⟨(R u76 Z593 76),Z5249,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1604,(R Z6837 u58 58),Z1604,Z1604⟩,⟨(R u113 Z2515 113),(R Z7761 u58 58),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3773⟩,⟨⟨Z969,(R Z5400 u124 124),Z969,Z969⟩,⟨Z1867,(R Z7081 u64 64),Z1867,Z1867⟩,(R u56 Z2750 56),(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4648,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1153,Z5753,Z1153,Z1153⟩,⟨(R Z2101 u120 120),(R Z7477 u58 58),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R Z3236 u64 64)⟩,⟨⟨Z332,(R Z4862 u8 8),Z332,Z332⟩,⟨Z1407,(R Z6448 u64 64),Z1407,Z1407⟩,⟨(R u109 Z2317 109),(R (R (R Z7658 u30 30) u58 58) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3572⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5284,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u16 Z1633 16),(R (R Z6934 u70 70) u88 88),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2551 113),(R Z7810 u58 58),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3868⟩,⟨⟨Z997,(R Z5451 u124 124),Z997,Z997⟩,⟨(R u45 Z1892 45),(R Z7169 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2813,(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4769 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,(R Z5780 u124 124),Z1192,Z1192⟩,⟨Z2202,(R Z7521 u64 64),Z2202,Z2202⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z351,(R Z4888 u8 8),Z351,Z351⟩,⟨Z1444,Z6556,Z1444,Z1444⟩,⟨(R u109 Z2356 109),(R (R Z7681 u64 64) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3653⟩,⟨⟨(R Z773 u80 80),Z5313,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1754,(R (R Z6970 u64 64) u70 70),Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R Z7839 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z3984 u8 8)⟩,⟨⟨Z1023,(R Z5485 u124 124),Z1023,Z1023⟩,⟨Z1986,(R Z7246 u58 58),Z1986,Z1986⟩,(R u56 Z2852 56),Z4388⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4791 u8 8),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u29 (R u26 Z1260 26) 29),Z5818,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R u107 Z2229 107),(R Z7579 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3375⟩,⟨⟨(R u78 Z492 78),Z5210,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1578,(R (R Z6730 u64 64) u70 70),Z1578,Z1578⟩,⟨Z2478,(R Z7722 u64 64),Z2478,Z2478⟩,Z3712⟩,⟨⟨(R u26 Z894 26),Z5362,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u43 Z1789 43),(R Z6997 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2688 49),(R (R Z4038 u8 8) u124 124)⟩,⟨⟨Z1071,Z5558,Z1071,Z1071⟩,⟨Z2029,Z7406,Z2029,Z2029⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4602,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z5680,Z1128,Z1128⟩,⟨Z2079,Z7447,Z2079,Z2079⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4823 u8 8) u124 124),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1387,(R Z6086 u70 70),Z1387,Z1387⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7639 u88 88),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3505⟩,⟨⟨(R u76 Z606 76),Z5257,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1608,(R Z6862 u64 64),Z1608,Z1608⟩,⟨(R u113 Z2519 113),(R Z7765 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3828⟩,⟨⟨Z984,Z5407,Z984,Z984⟩,⟨Z1875,(R (R Z7109 u30 30) u88 88),Z1875,Z1875⟩,(R (R Z2781 u120 120) u126 126),Z4256⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1160,(R Z5758 u124 124),Z1160,Z1160⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7482 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3242⟩,⟨⟨Z336,(R Z4868 u8 8),Z336,Z336⟩,⟨Z1411,(R Z6466 u88 88),Z1411,Z1411⟩,⟨(R u109 Z2324 109),(R (R Z7665 u58 58) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3591⟩,⟨⟨(R u78 Z703 78),(R Z5289 u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1655,(R Z6940 u70 70),Z1655,Z1655⟩,⟨(R u113 Z2555 113),(R (R Z7817 u58 58) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3876⟩,⟨⟨Z1001,Z5466,Z1001,Z1001⟩,⟨Z1939,(R Z7200 u58 58),Z1939,Z1939⟩,Z2833,Z4330⟩⟩,⟨⟨⟨Z139,(R Z4775 u8 8),Z139,Z139⟩,⟨(R Z1196 u88 88),Z5790,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u43 Z2210 43),Z7557,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3321⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4895 u8 8) u124 124),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z6628 u64 64),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7685 u58 58) u88 88),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3671⟩,⟨⟨(R u16 Z787 16),Z5319,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1770,(R (R Z6974 u70 70) u88 88),Z1770,Z1770⟩,⟨(R u56 Z2645 56),(R Z7844 u58 58),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(R Z3994 u8 8)⟩,⟨⟨Z1030,(R Z5491 u124 124),Z1030,Z1030⟩,⟨(R Z1993 u70 70),(R Z7256 u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R (R u56 Z2861 56) u64 64),Z4404⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4796 u8 8) u124 124),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1304 u90 90),Z5827,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2234 107),(R Z7587 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3388⟩,⟨⟨(R u78 Z503 78),Z5217,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1582,(R Z6781 u88 88),Z1582,Z1582⟩,⟨(R Z2486 u80 80),(R Z7731 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3722⟩,⟨⟨(R Z930 u90 90),(R Z5379 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1827 107),(R (R (R Z7008 u30 30) u64 64) u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2713 113),Z4194⟩,⟨⟨(R Z1090 u93 93),Z5576,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z2046,Z7413,Z2046,Z2046⟩,Z2999,Z4554⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23398 ok23398)
