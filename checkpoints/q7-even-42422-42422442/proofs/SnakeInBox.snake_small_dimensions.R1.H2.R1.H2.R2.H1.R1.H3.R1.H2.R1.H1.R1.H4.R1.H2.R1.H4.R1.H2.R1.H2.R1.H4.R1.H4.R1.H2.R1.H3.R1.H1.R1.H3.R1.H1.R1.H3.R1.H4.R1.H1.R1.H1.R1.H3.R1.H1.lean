import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s28467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 123156577386536) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 1044909887320358920) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 846770199574429734) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325703) (lf 10940039198) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335497) (lf 138553498501216) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 882782497342357516) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960209) (lf 1540144) (lf 16040960209) (lf 16040960209))) (node (node (lf 13892722831) (lf 94567664025616) (lf 13892722831) (lf 13892722831)) (node (lf 35737416605713) (lf 1098994317488193556) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432137) (lf 90169885884436) (lf 14027432137) (lf 14027432137)) (node (lf 139104664527037) (lf 129757942218856) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 204823) (lf 139648178307096) (lf 204823) (lf 204823)) (node (lf 3825639449) (lf 1044951124375568440) (lf 3825639449) (lf 3825639449)) (node (lf 1827023) (lf 134151156957232) (lf 1827023) (lf 1827023)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 6912794631) (lf 114358336749576) (lf 6912794631) (lf 6912794631)) (node (lf 15638241481) (lf 103365501911082) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379454317793767399556) (lf 864790095440904244) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10994736873683535806474) (lf 9372081002112122585152) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323533) (lf 855787292689154060) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 1098981675117740082) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 7379562399781945344016) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 1004403882979688484) (lf 1482805) (lf 1482805)) (node (lf 22817964052) (lf 7010564470111323176980) (lf 22817964052) (lf 22817964052)) (lf 1148555360443547838)) (node (node (lf 1261038683667202056) (lf 9371873814539030609944) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 106115288703129) (lf 1728700) (lf 106115288703129) (lf 106115288703129)) (node (lf 942181) (lf 15839002732) (lf 942181) (lf 942181)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 105565196386356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 9002677717688710758412) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 855787294702420010) (lf 1941613) (lf 1941613))) (node (node (lf 1140957195) (lf 17046683683) (lf 1140957195) (lf 1140957195)) (node (lf 103915460059301) (lf 950340894631034892) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 6272559595874242691086) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908639412) (lf 104465953177656) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 720655664502898824) (lf 86871619387416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702859460787) (lf 950357389050527782) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101272265) (lf 104463537258516) (lf 15101272265) (lf 15101272265)) (lf 3178761)) (node (node (lf 7969822190145161576584) (lf 7527082316872943042590) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1135012671898681516) (lf 720652915320127496) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925283) (lf 103365099257892) (lf 1925283) (lf 1925283)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 109964048269376) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 6272640659568023879692) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9298226494919463764140) (lf 855781789896425520) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 7084234350616960499728) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11476983951) (lf 950363984509779982) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 1062952875682791438) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114833147) (lf 13960183888) (lf 17114833147) (lf 17114833147))) (node (node (lf 3556974613) (lf 7527046284777389129752) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759956) (lf 127558314950704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 855775199403425830) (lf 1728715) (lf 1728715)) (lf 3490073)) (node (node (lf 10551960982613777399830) (lf 9298059819944828796958) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047669808) (lf 855771899257929736) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 9002839860469435924516) (lf 16443580645) (lf 16443580645)) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 7527136365566029725736) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 9002839845076273135624) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 1044926379994775590) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454789) (lf 11274616867) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160357) (lf 7600959383852160712768) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162573) (lf 9395634188) (lf 59928820162573) (lf 59928820162573)) (node (lf 15973843176) (lf 13153894448) (lf 15973843176) (lf 15973843176))) (node (node (lf 13892706439) (lf 7379508356586416799760) (lf 13892706439) (lf 13892706439)) (node (lf 1369121227708629008) (lf 122606956314666) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027432081) (lf 8707628896098669903892) (lf 14027432081) (lf 14027432081)) (lf 1139548161054703804)) (node (node (lf 10268893331) (lf 8265006119719660945432) (lf 10268893331) (lf 10268893331)) (node (lf 532537) (lf 1099000916973879352) (lf 532537) (lf 532537)) (node (lf 193520556818512) (lf 12349341752) (lf 193520556818512) (lf 193520556818512)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 9371756731943835041836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 720654015100207116) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 1098971775351783466) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 12885450816) (lf 2885804043) (lf 2885804043)) (node (lf 1053936882281627786) (lf 950337595827666952) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629901) (lf 1062952875548573708) (lf 130306960629901) (lf 130306960629901)) (node (lf 958579) (lf 9003074055346641010738) (lf 958579) (lf 958579))) (node (node (lf 10035389090457605750796) (lf 9298023783451228373008) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 950367284521107492) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827033) (lf 846777894947979284) (lf 1827033) (lf 1827033)) (lf 3162371)) (node (node (lf 101715094462601) (lf 7600815249972386922526) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532881048) (lf 1062965523690389572) (lf 105565532881048) (lf 105565532881048)) (node (lf 942147) (lf 846768000416923684) (lf 942147) (lf 942147)) (lf 3227955))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 10847144904496058220550) (lf 123157382692916) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12101532530700077023240) (lf 87970325856268) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 110016824868412175078228012) (lf 1062952877561839658) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217707533) (lf 918841539252813888) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884139) (lf 950350790235832332) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297862) (lf 738668407435853838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852597305) (lf 129754720993336) (lf 7852597305) (lf 7852597305))) (node (node (lf 936836693155233928) (lf 7600770210677578252312) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916265447589) (lf 950367284655325222) (lf 103916265447589) (lf 103916265447589)) (node (lf 1007691) (lf 129752305074196) (lf 1007691) (lf 1007691)) (lf 3178765)) (node (node (lf 221203) (lf 109961766567966) (lf 221203) (lf 221203)) (node (lf 69823350956063) (lf 846753704886501384) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 1098968476816900132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 138551351017536) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 91268860657676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1648386740300103782) (lf 103366441500720) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1171471) (lf 9297843639466133225488) (lf 1171471) (lf 1171471)) (node (lf 16040419471) (lf 950349691261059092) (lf 16040419471) (lf 16040419471)) (node (lf 12396576851988690042896) (lf 738678309751390228) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114816747) (lf 15839232108) (lf 17114816747) (lf 17114816747))) (node (node (lf 434197) (lf 7084360455804573614104) (lf 434197) (lf 434197)) (node (lf 4228325427) (lf 1004403883919212594) (lf 4228325427) (lf 4228325427)) (node (lf 1663131) (lf 828755800662409258) (lf 1663131) (lf 1663131)) (lf 3440925)) (node (node (lf 105014166282383) (lf 9298086841542593069086) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691389089) (lf 846766899026231304) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676933) (lf 936852087592583204) (lf 15906676933) (lf 15906676933)) (lf 3440975)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079184) (lf 9371810772940340330536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412634141899923931268) (lf 1044938476770623496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274537) (lf 101166210285606) (lf 7047274537) (lf 7047274537))) (node (node (lf 110511187435657) (lf 11543085091) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962468516) (lf 8265060184905422045248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124497688531386380) (lf 9002812825677532119052) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15839592656) (lf 15838576688) (lf 15839592656) (lf 15839592656))) (node (node (lf 9346855575561) (lf 9371756716550672252944) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 127557510103144) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 828743699055116308) (lf 15101206673) (lf 15101206673)) (lf 1139544861982818492)) (node (node (lf 10671546503) (lf 8265042148516679974936) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542169) (lf 122608298721342) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622460577) (lf 1540256) (lf 123709622460577) (lf 123709622460577)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 113261241024556) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 6051198665889813790732) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 7010564482205951082538) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 13691805772) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416811) (lf 950357387037261832) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 9002893890470824935436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958517) (lf 882808893406216248) (lf 958517) (lf 958517))) (node (node (lf 114908697059469) (lf 9298077826646756917264) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864357) (lf 1062965521542905892) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728711) (lf 9002839851673342902292) (lf 1728711) (lf 1728711)) (lf 3260675)) (node (node (lf 101715631349897) (lf 7084324430306089467934) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557138605) (lf 1062977069569114216) (lf 106115557138605) (lf 106115557138605)) (node (lf 1990885) (lf 6567806592340562624548) (lf 1990885) (lf 1990885)) (lf 3522869))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 7527136372163099492404) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 6272631652368769122316) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484325) (lf 107763548586026) (lf 16980484325) (lf 16980484325))) (node (node (lf 112709673787531) (lf 1008913531800387648) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 122608164110348) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 846770197963816974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 25233784888) (lf 936856487249707076) (lf 25233784888) (lf 25233784888))) (node (node (lf 10109040946669330530323) (lf 7084306412609045069848) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 134702591025317) (lf 14161330214) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 801730904363253796) (lf 1827037) (lf 1827037)) (lf 3162383)) (node (node (lf 86871821664394) (lf 138549069316126) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200686117023) (lf 720654014831771656) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258181) (lf 7010564478907416199204) (lf 7047258181) (lf 7047258181)) (lf 3375433))) (node (node (node (lf 40134926016521) (lf 864780748316999696) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 139651399532616) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996939) (lf 846770197829599244) (lf 5167996939) (lf 5167996939)) (node (lf 17114718439) (lf 1098979471933243440) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593089371192508422) (lf 7379409277394614468624) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 950357387842568212) (lf 16040583311) (lf 16040583311)) (node (lf 114912858316945) (lf 10738630676) (lf 114912858316945) (lf 114912858316945)) (node (lf 208915598884980) (lf 114361960628286) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 83572884127876) (lf 9297969744653746339864) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228325399) (lf 1044951123972915250) (lf 4228325399) (lf 4228325399)) (node (lf 16980386013) (lf 1062942981286101034) (lf 16980386013) (lf 16980386013)) (lf 3359007)) (node (node (lf 8191210140627843104910) (lf 98967321215016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115624304800) (lf 6789149491433807593480) (lf 106115624304800) (lf 106115624304800)) (node (lf 15369543845) (lf 12617809956) (lf 15369543845) (lf 15369543845)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 9371846801737359360040) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 104462731952136) (lf 5302198343) (lf 5302198343)) (node (lf 13282128667113555558440) (lf 127554489745446) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379382255801213173892) (lf 900827139401121836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 9298086860234290741312) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 7231952416195958210572) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 8707691962986127622194) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 113259361976336) (lf 44531361898505) (lf 44531361898505)) (node (lf 133052988022946) (lf 122606552743972) (lf 133052988022946) (lf 133052988022946)) (node (lf 1728659) (lf 1098959680723877908) (lf 1728659) (lf 1728659)) (lf 1720444884026638398)) (node (node (lf 1261021641035644936) (lf 9298077831044803428376) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362543145) (lf 129756533588076) (lf 4362543145) (lf 4362543145)) (node (lf 1013431976714698912) (lf 936856485370658884) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 125906229469349) (lf 7527172396562072010796) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 6789068428839538032652) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 846777896424374314) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 15033172035) (lf 11476885643) (lf 11476885643)) (node (lf 26941055082509) (lf 1044951121154342920) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 127552744914956) (lf 61028331806735) (lf 61028331806735)) (node (lf 138554908754148) (lf 1098981675520393272) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 88520417976457) (lf 9371954874934276915216) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916265447603) (lf 1099000915631702052) (lf 103916265447603) (lf 103916265447603)) (node (lf 2023623) (lf 1098981673104474132) (lf 2023623) (lf 2023623)) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 9297933719155262193694) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105565801316524) (lf 15839420524) (lf 105565801316524) (lf 105565801316524)) (node (lf 1990887) (lf 9002776810074652622884) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 9371810779537410097204) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 846766899294666764) (lf 119311039013001) (lf 119311039013001)) (node (lf 16980484269) (lf 129753781469226) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552868493) (lf 1144019869408149568) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 950350790370050062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523155985) (lf 846774596010393614) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389615731) (lf 1044949475376562256) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 9297915701458217795608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 116010825220144) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810587) (lf 1098968479770247204) (lf 1810587) (lf 1810587)) (lf 3391763)) (node (node (lf 156132396138508) (lf 7600923336363444011038) (lf 156132396138508) (lf 156132396138508)) (node (lf 35738356228145) (lf 81372987424776) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564549) (lf 846777896021721124) (lf 7852564549) (lf 7852564549)) (lf 3539273))) (node (node (node (lf 79791760605869319544422404) (lf 864780748853870616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 139651667968076) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 9002776796880513089548) (lf 15772278987) (lf 15772278987)) (node (lf 2089199) (lf 127555966140464) (lf 2089199) (lf 2089199))) (node (node (lf 9731956871) (lf 7084306408210998558736) (lf 9731956871) (lf 9731956871)) (node (lf 130854635782286) (lf 950367283447365652) (lf 130854635782286) (lf 130854635782286)) (node (lf 15101206735) (lf 6789140490831622602772) (lf 15101206735) (lf 15101206735)) (node (lf 139105067245805) (lf 114362363281476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237015) (lf 112160387203096) (lf 1237015) (lf 1237015)) (node (lf 1396146674166186006) (lf 14161428530) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 778319) (lf 101165807632432) (lf 778319) (lf 778319)) (lf 3490079)) (node (node (lf 106113677910169) (lf 105564391079976) (lf 106113677910169) (lf 106113677910169)) (node (lf 581699) (lf 846770197561163784) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 9003074047650059616292) (lf 7449927719) (lf 7449927719)) (lf 3539285))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 106113677861009) (lf 138549740404776) (lf 106113677861009) (lf 106113677861009)) (node (lf 5167980613) (lf 9127198728) (lf 5167980613) (lf 5167980613)) (node (lf 15638257831) (lf 8707628905994274553894) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370119) (lf 13087522846) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160359) (lf 139653010145376) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710733) (lf 1044912086343614476) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927441) (lf 12751192112) (lf 16040927441) (lf 16040927441))) (node (node (lf 10671480971) (lf 7379472327789397770256) (lf 10671480971) (lf 10671480971)) (node (lf 35737416572945) (lf 14161182740) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912724066449) (lf 765693303735009300) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664395965) (lf 134155988795496) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 188435) (lf 7379562404179991855128) (lf 188435) (lf 188435)) (node (lf 466997) (lf 1062965522885083192) (lf 466997) (lf 466997)) (node (lf 2089183) (lf 1310768) (lf 2089183) (lf 2089183)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 7379508371979579588652) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 127552476479496) (lf 13893181639) (lf 13893181639)) (node (lf 15638241449) (lf 882798990016774186) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 1008905283517022260) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 9371873840927309676616) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 882808890453426188) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315699) (lf 12617924658) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398537) (lf 7527136352371890192400) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579237) (lf 116011094540324) (lf 31339638579237) (lf 31339638579237)) (node (lf 581655) (lf 8707664924895688933396) (lf 581655) (lf 581655)) (lf 1148555359906676926)) (node (node (lf 84122774184073) (lf 9372080980121890029592) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973658265) (lf 1540191) (lf 101716973658265) (lf 101716973658265)) (node (lf 876647) (lf 16375873652) (lf 876647) (lf 876647)) (lf 3326257))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 109963242962996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 81373255860236) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 882808892466692138) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957189) (lf 17046986878) (lf 1140957189) (lf 1140957189)) (node (lf 95119232770189) (lf 116009215295500) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 846758103335731214) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114783987) (lf 107764488110136) (lf 17114783987) (lf 17114783987))) (node (node (lf 7674566190327676371080) (lf 7084261376612771282968) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 99517816152213) (lf 950360687585460262) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272217) (lf 7674728321559367811092) (lf 15101272217) (lf 15101272217)) (lf 3227913)) (node (node (lf 7969822190145161560200) (lf 7600869293167915466782) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 6124949611188743929864) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 882795691481890852) (lf 1990851) (lf 1990851)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 112163071557696) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 747674507178983436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 1062947375842476080) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401546) (lf 7379382255796850196496) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040419495) (lf 1098994317085540366) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 1098981672701820942) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980599027) (lf 1062977068025610344) (lf 16980599027) (lf 16980599027))) (node (node (lf 204821) (lf 7600833261072361553944) (lf 204821) (lf 204821)) (node (lf 9002839869819446395028) (lf 134154579509296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 11141382182) (lf 2056403) (lf 2056403)) (lf 3522841)) (node (node (lf 10551960982613777367054) (lf 8265060166213724373022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926222979120) (lf 10738532360) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638241477) (lf 101166076067876) (lf 15638241477) (lf 15638241477)) (lf 3539277)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 864779649745617040) (lf 7600923341861002149928) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 112713432342661) (lf 101164197019656) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 11140464678) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325701) (lf 11274838056) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 8265042170506912530496) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 6789203536828359393292) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857723298000) (lf 13959299120) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 13892837519) (lf 7527082309176361648144) (lf 13892837519) (lf 13892837519)) (node (lf 1369129474381414416) (lf 14966587440) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101206729) (lf 9002776801278559600660) (lf 15101206729) (lf 15101206729)) (lf 1139548161054572732)) (node (node (lf 10671562903) (lf 9298023787849274884120) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 14161477688) (lf 3825541145) (lf 3825541145)) (node (lf 193520556818512) (lf 114361827065936) (lf 193520556818512) (lf 193520556818512)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 105564659515436) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893165191) (lf 846754804666581004) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 11408900138) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 13087801408) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 950340894362599432) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1098981672567603212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1024117) (lf 129754318340146) (lf 1024117) (lf 1024117))) (node (node (lf 10035389090457605734408) (lf 9371810759746200797200) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987412517) (lf 950373881590972452) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777863) (lf 7010591491709087449108) (lf 1777863) (lf 1777863)) (lf 3187075)) (node (node (lf 88520954912905) (lf 9297915704756752678942) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716906541208) (lf 1098994320709419076) (lf 101716906541208) (lf 101716906541208)) (node (lf 106994141370981130044981282) (lf 8560036937906308562980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277107))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 11342766215) (lf 138550545711156) (lf 11342766215) (lf 11342766215)) (node (lf 12101532530700077006856) (lf 103364831576076) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16980484331) (lf 1098981674580869162) (lf 16980484331) (lf 16980484331))) (node (node (lf 5167751181) (lf 1008911876090232867) (lf 5167751181) (lf 5167751181)) (node (lf 130303739125901) (lf 950357387305697292) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191291231262545068174) (lf 846766899428884494) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 25233883240) (lf 134152767569976) (lf 25233883240) (lf 25233883240))) (node (node (lf 936836693155217544) (lf 9297870665461944008728) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916265447573) (lf 1044957720237375526) (lf 103916265447573) (lf 103916265447573)) (node (lf 614427) (lf 134150351650836) (lf 614427) (lf 614427)) (lf 3195149)) (node (node (lf 221195) (lf 112160789856286) (lf 221195) (lf 221195)) (node (lf 8523341855) (lf 8559919828922833928200) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 11006246948) (lf 1876069) (lf 1876069)) (lf 3227973))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 139650862661696) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 765688905688498188) (lf 1663051) (lf 1663051)) (node (lf 1648378493627318350) (lf 855785088431358000) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 43431850270731) (lf 6346391609265000529936) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819161231) (lf 1004392886789505044) (lf 12819161231) (lf 12819161231)) (node (lf 114912858317001) (lf 765699907515662356) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144052860663513322) (lf 15973449838) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 99516071190675) (lf 7379508360984463310872) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825623079) (lf 116011094655026) (lf 3825623079) (lf 3825623079)) (node (lf 2056347) (lf 103365502828586) (lf 2056347) (lf 2056347)) (lf 3473693)) (node (node (lf 87421577519247) (lf 9298167906335885885470) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557171361) (lf 8560027915313891016712) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676901) (lf 1044938478649671716) (lf 15906676901) (lf 15906676901)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 1008911880453030032) (lf 7527172394363048755240) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1026930679425286276) (lf 1062952875280138248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258185) (lf 936852087726800934) (lf 7047258185) (lf 7047258185))) (node (node (lf 110512261177481) (lf 11543273516) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 9298077853035035983936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124497688531337228) (lf 97865930522636) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1990771) (lf 15972810800) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854093) (lf 105562780467216) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289920812058490978322) (lf 134154579869812) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8265082710607389065360) (lf 103364025516052) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2089087)) (node (node (lf 711652314142883974) (lf 9298059816646293913624) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362543157) (lf 116011631607876) (lf 4362543157) (lf 4362543157)) (node (lf 1013431976714764496) (lf 882809991307231294) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552453) (lf 123156845821996) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 6272559594774731063308) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 8707664936990316838954) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403045515) (lf 13826023502) (lf 10403045515) (lf 10403045515)) (node (lf 24741897609229) (lf 950360685572194312) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 107761535320076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566517) (lf 936852088934760504) (lf 8389566517) (lf 8389566517))) (node (node (lf 88520417992841) (lf 9371864802941729341456) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325255864341) (lf 1062972118612672548) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023635) (lf 101165002326036) (lf 2023635) (lf 2023635)) (lf 3285391)) (node (node (lf 119307817394313) (lf 7379472335485979164702) (lf 119307817394313) (lf 119307817394313)) (node (lf 139101174472885) (lf 1099005866588143720) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876163) (lf 6789167521225479897124) (lf 1876163) (lf 1876163)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 7600923348458071916596) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 738667307924226060) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 114360618450986) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835723) (lf 1135012667535654947) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884109) (lf 1098994316951322636) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 93468018163726) (lf 1712209) (lf 1712209)) (node (lf 206715971502136) (lf 1044942878306795588) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10403094675) (lf 7379454317788934766616) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 122608164356138) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 103365100175396) (lf 1810643) (lf 1810643)) (lf 3293455)) (node (node (lf 156132396138508) (lf 139648580960286) (lf 156132396138508) (lf 156132396138508)) (node (lf 17114325151) (lf 846754804398145544) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 8707664933691781955620) (lf 7047258149) (lf 7047258149)) (lf 3408201))) (node (node (node (lf 40134926082057) (lf 878307490117713936) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061833) (lf 113263388508236) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214411) (lf 7231889365801174908940) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 12348489776) (lf 16040911055) (lf 16040911055))) (node (node (lf 87420906365067) (lf 9297870661063897497616) (lf 87420906365067) (lf 87420906365067)) (node (lf 104465014505614) (lf 950360686377500692) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085573321) (lf 6272631656766815633428) (lf 123709085573321) (lf 123709085573321)) (node (lf 208915598884972) (lf 127556100358206) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 98966248267922) (lf 9371756720948718764056) (lf 98966248267922) (lf 98966248267922)) (node (lf 4228276263) (lf 1062972119552196658) (lf 4228276263) (lf 4228276263)) (node (lf 16980353229) (lf 1098971778305130538) (lf 16980353229) (lf 16980353229)) (lf 3408159)) (node (node (lf 8191210140627843072142) (lf 7084360464600666636328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115624272032) (lf 8560036922513145774088) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892455) (lf 104464611000356) (lf 1892455) (lf 1892455)) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 9371873823335123632168) (lf 417827) (lf 417827)) (node (lf 6912811079) (lf 7674728314962298044424) (lf 6912811079) (lf 6912811079)) (node (lf 15638257865) (lf 129753513033766) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454313395251101828) (lf 1008900885470511148) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1342096881098178570) (lf 9371873836529263165504) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 130306155323589) (lf 8707691942095406694412) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846332147) (lf 9002839868166017318962) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398543) (lf 123154966773776) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089970077883973778) (lf 950357388916310052) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 7852302357) (lf 9932505108) (lf 7852302357) (lf 7852302357)) (lf 140204578824383)) (node (node (lf 1261038683667218452) (lf 9371864807339775852568) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543129) (lf 129757338894444) (lf 4362543129) (lf 4362543129)) (node (lf 1013431976446263456) (lf 13154648132) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 9298059827641410191404) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 846758103201513484) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 8707691958588081111082) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 15033983072) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416805) (lf 1062965519663857672) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465414) (lf 9003074034455920082956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135041812513980596) (lf 12617973816) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 114908697043081) (lf 9372080975723843518480) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973740197) (lf 14161313828) (lf 101716973740197) (lf 101716973740197)) (node (lf 1630359) (lf 12617678868) (lf 1630359) (lf 1630359)) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 9371720695450234617886) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138551351550132) (lf 1099009165123027054) (lf 138551351550132) (lf 138551351550132)) (node (lf 1892547) (lf 93469494558756) (lf 1892547) (lf 1892547)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 9298167918430513791028) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035209) (lf 8707601870102859120652) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906480301) (lf 134151828045866) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 1144021520621748288) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 950357387439915022) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 846777894545326094) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389615723) (lf 1062963873886077008) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 6641602569237720039448) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 122607894986800) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 11007164452) (lf 1827019) (lf 1827019)) (lf 3375385)) (node (node (lf 19059081228) (lf 9298023791147809767454) (lf 19059081228) (lf 19059081228)) (node (lf 1441187619047669808) (lf 765699906710355976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 7010591500505180471332) (lf 7852564517) (lf 7852564517)) (lf 3375437))) (node (node (node (lf 84122371432583) (lf 900827138058944536) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168335525) (lf 123159127523406) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893197963) (lf 93467883945996) (lf 13893197963) (lf 13893197963)) (node (lf 1958095) (lf 129754989428784) (lf 1958095) (lf 1958095))) (node (node (lf 113809185431687) (lf 7527028265980833103888) (lf 113809185431687) (lf 113809185431687)) (node (lf 130854635749518) (lf 1044951121959649300) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085573265) (lf 846766899831537684) (lf 123709085573265) (lf 123709085573265)) (node (lf 139105067245757) (lf 127556503011396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1677910035) (lf 113259898847256) (lf 1677910035) (lf 1677910035)) (node (lf 1396149973103722518) (lf 116011094704184) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1040479) (lf 12617777200) (lf 1040479) (lf 1040479)) (lf 3522847)) (node (node (lf 123705863954585) (lf 109962437656616) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 8707628889501600137224) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 129753378816036) (lf 6912794663) (lf 6912794663)) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 90119) (lf 90119)) (node (lf 123705863905425) (lf 139649252048936) (lf 123705863905425) (lf 123705863905425)) (node (lf 5167947781) (lf 846777894142672904) (lf 5167947781) (lf 5167947781)) (node (lf 16040911015) (lf 828753594659766310) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111943) (lf 864777994168983582) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402121) (lf 139654889193596) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 1062926485121531916) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906709713) (lf 936856480001851440) (lf 15906709713) (lf 15906709713))) (node (node (lf 13892706443) (lf 98965710602256) (lf 13892706443) (lf 13892706443)) (node (lf 11215908654132547092496) (lf 116009483894820) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206733) (lf 6567806583544469602324) (lf 15101206733) (lf 15101206733)) (node (lf 139104127525053) (lf 134156257230956) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 253975) (lf 7527136356769936703512) (lf 253975) (lf 253975)) (node (lf 4362543145) (lf 1062972119954849848) (lf 4362543145) (lf 4362543145)) (node (lf 1826975) (lf 11946688562) (lf 1826975) (lf 1826975)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 7527082324569524437036) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 129751499767816) (lf 15503794375) (lf 15503794375)) (node (lf 15638012073) (lf 1044928579018031146) (lf 15638012073) (lf 15638012073))) (node (node (lf 2885787659) (lf 12885426211) (lf 2885787659) (lf 2885787659)) (node (lf 15772000427) (lf 9372081006510169096264) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 936852085981970444) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 8707718984583891894322) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035244958226898321416) (lf 7600923328666862616592) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339638579221) (lf 122608164306980) (lf 31339638579221) (lf 31339638579221)) (node (lf 188022797156374) (lf 9002812830075578630164) (lf 188022797156374) (lf 188022797156374)) (lf 1148553160883421374)) (node (node (lf 88520954929289) (lf 92369580261406) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288604825) (lf 1827004) (lf 106115288604825) (lf 106115288604825)) (node (lf 843843) (lf 747687701318516772) (lf 843843) (lf 843843)) (lf 3162419))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 112162266251316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101532530700077023300) (lf 738678309214519308) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13429788191944845590572) (lf 936852087995236394) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3020038157) (lf 17047249022) (lf 3020038157) (lf 3020038157)) (node (lf 130303739125925) (lf 122606285062156) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813078204559) (lf 87970460073998) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114783975) (lf 127555697705016) (lf 17114783975) (lf 17114783975))) (node (node (lf 936828446616682632) (lf 7379409281792660979736) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322573477) (lf 116011094556710) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564270233) (lf 107762072190996) (lf 14564270233) (lf 14564270233)) (lf 3293449)) (node (node (lf 1269787) (lf 9297969747952281223198) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 6272523563778688778248) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 1044925280483147812) (lf 1990819) (lf 1990819)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 113262583201856) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 8560036924712169029644) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826438324303) (lf 1098976173398310960) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 918828891447050372) (lf 7526956208386795044880) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819193999) (lf 14161133582) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395921) (lf 12617629710) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980599019) (lf 15570796648) (lf 16980599019) (lf 16980599019))) (node (node (lf 3556974613) (lf 9371720692151699734552) (lf 3556974613) (lf 3556974613)) (node (lf 9002857884217955877012) (lf 1826864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 93469226172458) (lf 1728667) (lf 1728667)) (lf 3375389)) (node (node (lf 86441664369572064459407374) (lf 9298077834343338311710) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691421881) (lf 6125057697579801018376) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241445) (lf 855787294299766820) (lf 15638241445) (lf 15638241445)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 1008894837821472912) (lf 8265006128515753967656) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026932878649893058) (lf 882808890184990728) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 846777896155938854) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370117) (lf 13087604776) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160329) (lf 9298059838636526469184) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124497688531386436) (lf 7010564465713276665868) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15973843152) (lf 15570108464) (lf 15973843152) (lf 15973843152))) (node (node (lf 7600770206283894702214) (lf 7600869285471334072336) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369129474381381648) (lf 14161510560) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 123709085524113) (lf 93468420816916) (lf 123709085524113) (lf 123709085524113)) (lf 1139548160517701820)) (node (node (lf 10268893319) (lf 9371810764144247308312) (lf 10268893319) (lf 10268893319)) (node (lf 466985) (lf 14966784056) (lf 466985) (lf 466985)) (node (lf 23623114846) (lf 129754989854828) (lf 23623114846) (lf 23623114846)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 109962706092076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 78074720927756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 6789203553321033809962) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 13422362659) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 950349690455752712) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 12617613324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566517) (lf 134152364916786) (lf 8389566517) (lf 8389566517))) (node (node (lf 79724190736521) (lf 9298059812248247402512) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 1044951123033391140) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023641) (lf 7231952420594004721684) (lf 2023641) (lf 2023641)) (lf 3227907)) (node (node (lf 101715094446217) (lf 6641602572536254922782) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532782744) (lf 14161576004) (lf 105565532782744) (lf 105565532782744)) (node (lf 1892581) (lf 91270471270436) (lf 1892581) (lf 1892581)) (lf 3309875))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 139650057355316) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035271) (lf 1062937482385784844) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726093) (lf 12617859114) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017446539126980612) (lf 1008911880586788928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 950360685840629772) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297806) (lf 90169483231246) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 25233883192) (lf 936853188714823742) (lf 25233883192) (lf 25233883192))) (node (node (lf 3422724115) (lf 6641584554839210524696) (lf 3422724115) (lf 3422724115)) (node (lf 134702859493557) (lf 1062965521677123622) (lf 134702859493557) (lf 134702859493557)) (node (lf 1007643) (lf 765702107344224292) (lf 1007643) (lf 1007643)) (lf 3244301)) (node (node (lf 10671579283) (lf 113260301500446) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 8707493781512778776584) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 6789203550022498926628) (lf 7315726437) (lf 7315726437)) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 10939924496) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 123158724870216) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 6567806579146423091212) (lf 5302231115) (lf 5302231115)) (node (lf 17114718443) (lf 1044936275599491120) (lf 17114718443) (lf 17114718443))) (node (node (lf 43432789811215) (lf 86871082516496) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583335) (lf 950350790772703252) (lf 16040583335) (lf 16040583335)) (node (lf 123709085573325) (lf 87970862727188) (lf 123709085573325) (lf 123709085573325)) (node (lf 2072701) (lf 16376103028) (lf 2072701) (lf 2072701))) (node (node (lf 99516071190661) (lf 7527082313574408159256) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825623063) (lf 950363986925699122) (lf 3825623063) (lf 3825623063)) (node (lf 9224371956932425629850) (lf 882798996190953514) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490077)) (node (node (lf 8191075032088930599054) (lf 9372080983420424912926) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 869299194305118368) (lf 90169080578056) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547845) (lf 1062952877159186468) (lf 16443547845) (lf 16443547845)) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 7600959370658021179432) (lf 303139) (lf 303139)) (node (lf 1026932878448541828) (lf 1098981672299167752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258153) (lf 12617826342) (lf 7047258153) (lf 7047258153))) (node (node (lf 110512261243017) (lf 13087637548) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468488) (lf 9371864829330008408128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 846777894411108364) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679219) (lf 16375513136) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898509) (lf 109960827043856) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602810945683) (lf 950350791846445092) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728707) (lf 855765297221992468) (lf 1728707) (lf 1728707)) (lf 1720444884832075870)) (node (node (lf 1253401) (lf 9371846792941266337816) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 116012436914256) (lf 3825639465) (lf 3825639465)) (node (lf 8302034753247350751392) (lf 936853186835775550) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 125905692598437) (lf 138550008840236) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 666609713886167052) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 9002812842170206535722) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476787339) (lf 15033172003) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 116011094310920) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 114358605185036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664576181) (lf 1044938479991849016) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114908697059465) (lf 9298086833846011674640) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 1071972720797663268) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 936852086518841364) (lf 1728663) (lf 1728663)) (lf 3293443)) (node (node (lf 119309428072601) (lf 7527046288075924013086) (lf 119309428072601) (lf 119309428072601)) (node (lf 139101174472877) (lf 15570985064) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876131) (lf 846770199440212004) (lf 1876131) (lf 1876131)) (lf 3424567))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 8265006135112823734324) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 6567779557548658819084) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 8707908131370195288106) (lf 15906676909) (lf 15906676909))) (node (node (lf 95117487743109) (lf 1135012670153392192) (lf 95117487743109) (lf 95117487743109)) (node (lf 846771849111306380) (lf 950340894765252622) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523156041) (lf 103363622862862) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056315) (lf 1062957276816310340) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 7527028270378879615000) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 14161362986) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 855774099891798052) (lf 1810635) (lf 1810635)) (lf 3326223)) (node (node (lf 19059130388) (lf 7379562407478526738462) (lf 19059130388) (lf 19059130388)) (node (lf 139650863194270) (lf 78074452492296) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315693637) (lf 9002812838871671652388) (lf 7315693637) (lf 7315693637)) (lf 3424585))) (node (node (node (lf 79790579942186610048679940) (lf 1134986279256350736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728186064937) (lf 123158993305676) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772262603) (lf 8560054939110678544396) (lf 15772262603) (lf 15772262603)) (node (lf 1958119) (lf 107764756545584) (lf 1958119) (lf 1958119))) (node (node (lf 9731956875) (lf 9371657637358869921808) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782310) (lf 116011094409236) (lf 130854635782310) (lf 130854635782310)) (node (lf 14027448521) (lf 738671705970737172) (lf 14027448521) (lf 14027448521)) (node (lf 1711436586065756268) (lf 134153170223166) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 98966046916740) (lf 105563317338136) (lf 98966046916740) (lf 98966046916740)) (node (lf 1396149973103820838) (lf 1098994319501459506) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 138553499295948) (lf 11409817642) (lf 138553499295948) (lf 138553499295948)) (lf 3440927)) (node (node (lf 8191210140077751713934) (lf 8264952085320225423400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115490054304) (lf 91268592222216) (lf 106115490054304) (lf 106115490054304)) (node (lf 7449944167) (lf 107763145932836) (lf 7449944167) (lf 7449944167)) (lf 3473749)))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 9298167911833444024360) (lf 1351843) (lf 1351843)) (node (lf 4899528711) (lf 9002893888271801679880) (lf 4899528711) (lf 4899528711)) (node (lf 15638257833) (lf 801734195516145706) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454317793297612932) (lf 1008913530458210348) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130966025822242) (lf 9298167925027583557696) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 114912724033677) (lf 9002839847275296391180) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662515) (lf 101167015591986) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 138548129792016) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089970077883973778) (lf 1004400584444756004) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 22817964100) (lf 6789203541226405904404) (lf 22817964100) (lf 22817964100)) (lf 140204310388927)) (node (node (lf 10330428896601853558792) (lf 8265069170114444247064) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 130856045215854) (lf 3825541145) (lf 3825541145)) (node (lf 843877) (lf 13959954512) (lf 843877) (lf 843877)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 9371846803936382615596) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 7010429357724455305228) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 9002839863767970807850) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 1098994316682887176) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 129751768203276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554908754100) (lf 7674701319752812838968) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 114909770817677) (lf 6346391613663047041048) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702591025331) (lf 14966620196) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023575) (lf 8707718968091217477652) (lf 2023575) (lf 2023575)) (lf 3514795)) (node (node (lf 7969822190145161576596) (lf 98966650126366) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551351550124) (lf 15973638254) (lf 138551351550124) (lf 138551351550124)) (node (lf 1990891) (lf 801730896981262372) (lf 1990891) (lf 1990891)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 9371954894725486215220) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 9002749775282748817420) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307497500845) (lf 828760191729549360) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 774698310208405636) (lf 6641512492847125954576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763625100) (lf 950360685974847502) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523123217) (lf 101164599672846) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523833459) (lf 1071971073140834384) (lf 8523833459) (lf 8523833459))) (node (node (lf 1677893651) (lf 94568200896536) (lf 1677893651) (lf 1677893651)) (node (lf 6936804533563976614036) (lf 14161510448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 765703206855852070) (lf 2056415) (lf 2056415)) (lf 3408153)) (node (node (lf 1302559) (lf 9371810767442782191646) (lf 1302559) (lf 1302559)) (node (lf 175926223028280) (lf 87970057420808) (lf 175926223028280) (lf 175926223028280)) (node (lf 6778560549) (lf 8560118002699601379364) (lf 6778560549) (lf 6778560549)) (lf 3391821))) (node (node (node (lf 92918464454791) (lf 918841536568459288) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 138552290541646) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 828739301008605196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718415) (lf 130854501072944) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671497359) (lf 8264898028930557345808) (lf 10671497359) (lf 10671497359)) (node (lf 35737416605737) (lf 1062965520469164052) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448465) (lf 8707601874500905631764) (lf 14027448465) (lf 14027448465)) (node (lf 139105067180221) (lf 129755526299716) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2080579607) (lf 123155503644696) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 950363987328352312) (lf 1515577) (lf 1515577)) (node (lf 778271) (lf 104464342564912) (lf 778271) (lf 778271)) (lf 3178789)) (node (node (lf 106113677910161) (lf 112161460944936) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630403) (lf 828737101985349640) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 134151425392676) (lf 16040927463) (lf 16040927463)) (lf 3408215))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 7379562412976084877352) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681079912863791333380) (lf 8560117987306438590472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 103365233475622) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432581) (lf 878307491057238046) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716168319113) (lf 7527172407557188288576) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388872717) (lf 1098955282677366796) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723298000) (lf 1062957271447273520) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10671480967) (lf 7084360451406527102992) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381414440) (lf 122606553661476) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123709085556881) (lf 6789167512429386874900) (lf 123709085556881) (lf 123709085556881)) (lf 1139548161054703836)) (node (node (lf 188423) (lf 7600923333064909127704) (lf 188423) (lf 188423)) (node (lf 4362543129) (lf 1098994319904112696) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 103366442352696) (lf 1843297) (lf 1843297)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 29140078370853) (lf 8264952087519248678956) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512007) (lf 134149546344456) (lf 13490512007) (lf 13490512007)) (node (lf 1049465172316979368) (lf 1062942977795948586) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5033271307) (lf 12886237248) (lf 5033271307) (lf 5033271307)) (node (lf 15771984011) (lf 9372081009808703979598) (lf 15771984011) (lf 15771984011)) (node (lf 130305886822541) (lf 1044938477039058956) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 104465550524466) (lf 2007157) (lf 2007157))) (node (node (lf 10035389073414974177288) (lf 8265006115321614434320) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325255864371) (lf 950363985986175012) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777875) (lf 97866467393556) (lf 1777875) (lf 1777875)) (lf 9408965512754617893054)) (node (node (lf 101715631349911) (lf 7379454321087469649950) (lf 101715631349911) (lf 101715631349911)) (node (lf 105565532881064) (lf 1044951125180874820) (lf 105565532881064) (lf 105565532881064)) (node (lf 942187) (lf 6789149506826970382372) (lf 942187) (lf 942187)) (lf 3195187))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 113261777895476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101424440460528091144) (lf 765699906978791436) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13429720636300764741676) (lf 1044938479052324906) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5167521805) (lf 900827140743299136) (lf 5167521805) (lf 5167521805)) (node (lf 103915460059277) (lf 1004392886252634124) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532717199) (lf 10738581518) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654554599654) (lf 9003074058645175894072) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 936836693155233932) (lf 7526983234382605828120) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134702322573461) (lf 950363986120392742) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159866572952) (lf 9003074038853966594068) (lf 123159866572952) (lf 123159866572952)) (lf 3326217)) (node (node (lf 253979) (lf 105563719991326) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 630578717843881992) (lf 8523358271) (lf 8523358271)) (node (lf 1597603) (lf 1062939679261065252) (lf 1597603) (lf 1597603)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061861) (lf 123158187999296) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769480) (lf 8707610877302113878028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438291535) (lf 11945787440) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918828891648401540) (lf 7600743184681767469072) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583339) (lf 116009215361044) (lf 16040583339) (lf 16040583339)) (node (lf 53331750363153) (lf 114358739402766) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114816755) (lf 1099008064067895404) (lf 17114816755) (lf 17114816755))) (node (node (lf 172037) (lf 98966247473176) (lf 172037) (lf 172037)) (node (lf 9002857885867424645268) (lf 950360688390766642) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 801734202898137130) (lf 2056395) (lf 2056395)) (lf 3391773)) (node (node (lf 88521357615247) (lf 8265069173412979130398) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691421857) (lf 738665108900970504) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443613413) (lf 882808892064038948) (lf 16443613413) (lf 16443613413)) (lf 3408207)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079192) (lf 9298023796645367906344) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 918844288368394372) (lf 936852085713534984) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 8560118003799113007142) (lf 7047274569) (lf 7047274569))) (node (node (lf 92919001391241) (lf 878307491728326696) (lf 92919001391241) (lf 92919001391241)) (node (lf 828755251310133384) (lf 9371846814931498893376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12248998395249496195084) (lf 8707664920497642422284) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15973810384) (lf 1099008059235991600) (lf 15973810384) (lf 15973810384))) (node (node (lf 1187857) (lf 9297969740255699828752) (lf 1187857) (lf 1187857)) (node (lf 11215908654132547092496) (lf 116011631378500) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027399313) (lf 801722100888240148) (lf 14027399313) (lf 14027399313)) (lf 9335178535360133824700)) (node (node (lf 10671546515) (lf 7600959361861928157208) (lf 10671546515) (lf 10671546515)) (node (lf 466969) (lf 116011228954686) (lf 466969) (lf 466969)) (node (lf 123709890896033) (lf 134153036365940) (lf 123709890896033) (lf 123709890896033)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 112161729380396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 720657313635139596) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 846774597889441834) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 13423370312) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 950350789967396872) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 8707745985290935238668) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958565) (lf 855787295641944120) (lf 958565) (lf 958565))) (node (node (lf 88520417992845) (lf 8265060158517142978576) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339638464533) (lf 1044957720103157796) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777815) (lf 8707691946493453205524) (lf 1777815) (lf 1777815)) (lf 3252619)) (node (node (lf 119307280490633) (lf 94568603549726) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845361676440) (lf 14161674320) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1925349) (lf 765702099828031524) (lf 1925349) (lf 1925349)) (lf 3326259))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 1035920284480454790) (lf 7379562419573154644020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147913) (lf 10738565132) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 8707746001783609655338) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743115) (lf 1008911876090257472) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884133) (lf 116011094343692) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125265038) (lf 846767998940528654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 206715971502136) (lf 12752224318) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 3422740499) (lf 92369177608216) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 1098994318696153126) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547588325402) (lf 90170691289124) (lf 1558312547588325402) (lf 1558312547588325402)) (lf 3293453)) (node (node (lf 10671579275) (lf 123155906297886) (lf 10671579275) (lf 10671579275)) (node (lf 17114341567) (lf 76974940848136) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 846774597486788644) (lf 7852597349) (lf 7852597349)) (lf 3342661))) (node (node (node (lf 40133852274697) (lf 13087408144) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 138551887888456) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181279307) (lf 6789167508031340363788) (lf 7181279307) (lf 7181279307)) (node (lf 1958123) (lf 1062950674377408560) (lf 1958123) (lf 1958123))) (node (node (lf 9961376916589078724614) (lf 7084261372214724771856) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 116008409235476) (lf 16040386703) (lf 16040386703)) (node (lf 14027448525) (lf 1062937482922655764) (lf 14027448525) (lf 14027448525)) (node (lf 1711436586065756268) (lf 107764890763326) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 810731505810817156) (lf 7600869289869380583448) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228325415) (lf 950367285460631602) (lf 4228325415) (lf 4228325415)) (node (lf 15101305037) (lf 1044928582776586282) (lf 15101305037) (lf 15101305037)) (lf 3522845)) (node (node (lf 8191210140627843104918) (lf 94569274638376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115624304824) (lf 747672308155727880) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 1098981674178215972) (lf 16443547813) (lf 16443547813)) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 8265042157312772997160) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 12617580552) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 104464745218086) (lf 7047028777) (lf 7047028777))) (node (node (lf 6198790635083801870468) (lf 900814494413422636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962452104) (lf 8265069192104676802624) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 7010591487311040937996) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666398940121948210) (lf 846777896961245234) (lf 1666398940121948210) (lf 1666398940121948210))) (node (node (lf 26939175854089) (lf 112159850332176) (lf 26939175854089) (lf 26939175854089)) (node (lf 98968060313746) (lf 1004393987374891044) (lf 98968060313746) (lf 98968060313746)) (node (lf 1990867) (lf 1062930883168043028) (lf 1990867) (lf 1990867)) (lf 1720444884831944766)) (node (node (lf 31337759285257) (lf 8265060162915189489688) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 127557510332520) (lf 3825639449) (lf 3825639449)) (node (lf 1013431976714764448) (lf 1044939577892864062) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260715))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 139649520484396) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 6567707499954620760076) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 97867943788586) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 950367282642059272) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 8707908114877520871436) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 1062952878501363768) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 114909770817679) (lf 9298167898639304491024) (lf 114909770817679) (lf 114909770817679)) (node (lf 11363716797751741415444) (lf 1098994318561935396) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1827015) (lf 1062952876085444628) (lf 1827015) (lf 1827015)) (lf 3326211)) (node (node (lf 119309428007049) (lf 7600833264370896437278) (lf 119309428007049) (lf 119309428007049)) (node (lf 139100905971885) (lf 1099008065611399276) (lf 139100905971885) (lf 139100905971885)) (node (lf 1925351) (lf 8707628904894762926116) (lf 1925351) (lf 1925351)) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 9298023803242437673012) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 6789140486433576091660) (lf 128107668971721) (lf 128107668971721)) (node (lf 16980484301) (lf 9003074050948594499626) (lf 16980484301) (lf 16980484301))) (node (node (lf 112709673787525) (lf 1135014321366990912) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877763674276) (lf 950349690858405902) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412365) (lf 9529851918) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523849851) (lf 13154877508) (lf 8523849851) (lf 8523849851))) (node (node (lf 12013756563) (lf 8264898033328603856920) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460773) (lf 122607492284464) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056413) (lf 1062939682751217700) (lf 2056413) (lf 2056413)) (lf 3522833)) (node (node (lf 19059130380) (lf 7527136360068471586846) (lf 19059130380) (lf 19059130380)) (node (lf 1581121) (lf 6272559592575707807752) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 97867541135396) (lf 7315693605) (lf 7315693605)) (lf 3457353))) (node (node (node (lf 79791760605864921497911300) (lf 13087473688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 138552156323916) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 8707628891700623392780) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 114361826410544) (lf 17114718415) (lf 17114718415))) (node (node (lf 87420906365063) (lf 92368640737296) (lf 87420906365063) (lf 87420906365063)) (node (lf 130853293572238) (lf 950363984912433172) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912858284177) (lf 6567779561946705330196) (lf 114912858284177) (lf 114912858284177)) (node (lf 208915598835820) (lf 9002947964452679057476) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 98966248267908) (lf 109961363914776) (lf 98966248267908) (lf 98966248267908)) (node (lf 1396149973103820822) (lf 1099000916571226162) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 794719) (lf 97867272699952) (lf 794719) (lf 794719)) (lf 3473695)) (node (node (lf 88521357598865) (lf 9297969753449839362088) (lf 88521357598865) (lf 88521357598865)) (node (lf 565315) (lf 765686706665242632) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 127554355527716) (lf 7047274535) (lf 7047274535)) (lf 3490133)))) (node (node (node (node (lf 1597579) (lf 3260771) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 9372080988917983051816) (lf 1368227) (lf 1368227)) (node (lf 5302181895) (lf 107761266884616) (lf 5302181895) (lf 5302181895)) (node (lf 128108608430249) (lf 828755793683021866) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454317793767399558) (lf 13087703092) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10994736873683535806474) (lf 9371954901322555981888) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510062301325) (lf 101164465455116) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846348531) (lf 936852088532107314) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361882121) (lf 139647641436176) (lf 44531361882121) (lf 44531361882121)) (node (lf 133052920774802) (lf 950360687451242532) (lf 133052920774802) (lf 133052920774802)) (node (lf 22817570836) (lf 846774596413046804) (lf 22817570836) (lf 22817570836)) (lf 1148555360443678942)) (node (node (lf 1261038683667218440) (lf 9298086838244058185752) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115288703145) (lf 134154580099188) (lf 106115288703145) (lf 106115288703145)) (node (lf 876645) (lf 15570567272) (lf 876645) (lf 876645)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 9371864818334892130348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 8707529812508821061644) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 101166478721066) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 14161084424) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 134149814779916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706416615604) (lf 8560145035292481929272) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 114909770817673) (lf 6641539518842936737816) (lf 114909770817673) (lf 114909770817673)) (node (lf 103915996995749) (lf 122606686961702) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002143725928598) (lf 9002866873271107174420) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3547567)) (node (node (lf 7969822186296669536392) (lf 7084360459103108497438) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138551150149804) (lf 16376291444) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925315) (lf 828752495148138532) (lf 1925315) (lf 1925315)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 9372080995515052818484) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 90169349013516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127393965) (lf 103366038798384) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918813498284261508) (lf 83572547584016) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819194023) (lf 116011094360078) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412305) (lf 936852086116188174) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523833451) (lf 1098992670905106512) (lf 8523833451) (lf 8523833451))) (node (node (lf 172051) (lf 7379472332187444281368) (lf 172051) (lf 172051)) (node (lf 9002857885867424759972) (lf 14966816816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 103365234393126) (lf 1826971) (lf 1826971)) (lf 3424537)) (node (node (lf 10551960965571011592206) (lf 8265042151815214858270) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028272) (lf 103364831543304) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906709733) (lf 8707691955289546227748) (lf 15906709733) (lf 15906709733)) (lf 3440973))) (node (node (node (lf 110510650499207) (lf 1135014318682636312) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402149) (lf 139651802185806) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 103363488645132) (lf 1679437) (lf 1679437)) (node (lf 16040960233) (lf 134153036005424) (lf 16040960233) (lf 16040960233))) (node (node (lf 113810124972175) (lf 9371702673355143708688) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055115281) (lf 1071972719723921428) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556937) (lf 9002749779680795328532) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664527069) (lf 129756331606096) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1677910023) (lf 138548666662936) (lf 1677910023) (lf 1677910023)) (node (lf 4362543157) (lf 950367285863284792) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 129753110380592) (lf 1843423) (lf 1843423)) (lf 3195173)) (node (node (lf 123705863954577) (lf 113260972589096) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663171) (lf 103363220209672) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 765703199339659302) (lf 16577798375) (lf 16577798375)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p28467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebe43187bb10861d6c1f086d104ee067a0a7c25f0b56053c41187b90f5d3d4627a8f50a09341242c6507f82c60752832d06510ad3c962bd8f24a0fb058c83dc6ab20f3148483bd0570d9941d60b19060a0e71ab479b507188e615b2837c4730cae12c2836cf130d623eca835c77110c207842a68716a0d31d940eb506782d21ac47dd506590b221123b6c76d102e2172831c16302fa3f02792cf2503c140f62c1903ca0c31aac290505f8d563fb282ec0c703ad416e0488f46a0b315fc7f150579e86211282ac08700f6009279bc5771e6d414e201851ca0a3218c3d9504f9fb6210a826c4190ff7218c3fd8524a0971b0c36285c8a0933f841f050478a9a3f4a822c57f0a1615042c947c38f8a1f0a3f5c83d0fd5410e32b8509096141060b186ab1f8140fe2bb8181071e058c80a4f0f9e1e152c0eb503d8dc21c8281dc6790e4540e60b1819aa06f038c0638c4e838715f41e581c2a06b0e840dc503387660e841fa503187123eba817c57f0a22166a7f1c5110b310dd61c483c70af63f8a0a7c37506f6053c189502d8d561bc2815c5710b2d40a628b856ca04f13f426750258dae3f4a811c56f0a0a164a810c06f0331407e2f2824083871b5c0e18f10a03b139c2c5477b8f8a1dea80dc56f0a0e165280cc56b0e15405e3ba83770f6b21243da50158b1a066c809c813202321243af4fe590c63f920e1c1c31fa5403e292875b10c61fea806c3c71fa33f447ea500b8cee1322804c58307a207bc2b587209fcf3f9c3b850078dd21b9c2e45005808605bc00d80e48d4b145c37386a4a007218c3b88f1aa00302fc0eb4fff902e20527f1cfe30b193ff60ea8ffb9f6a1d727d4c1c702fa3ea40f04ff99e4e066a7fbc58307a6028633c8724813f027c00480a09feb160c1e987209fe715c43854ff18ee2218c3dd83de9fdf19e438f4fed82c63eea7f5c66d0ce217227f4c5771e26203c43187711e213f9e431880e9fcb15ec43087169fbf073c07981ec87230e447ef4fe387ba3f8640a88170f813f7e0be8fdd82ca3f027edc86310c13f6608881d29faf15cc32b870c9fab15ec1e387169fa715ec1e587169fa3218443187bb07b93f3e21184669f9b216442b4fcb90b61fcc2904fc990223c4a7e3c7f7102e21743784fc58fe21f4e42c87d28fe721243f94fc38a423d147894fc18a42066c7dfc7f110b21d727dec57b0dae3eb442b885910ca1c5a7ddc5211f731fcc424876903a93cde378858d1e6e215a7dbc54d0de13c5e3e08f170ef3205c3bc4fb590b21d9a7d9c6cd1f63205440b884c9f5f0f1478d83dd0ee2218c3dd4fad8dae1bc27d5c1c71e363ea60ea87878ee2218c3b2422d807208b23a0c39b033d182603b878710a21d02303c6090c0e14fa033c21f0c12019a7cec2211f393e9e02180e49f4b02bc06e4fa38ec61df23c9c79310a61e741854fa18efe214c3ce83089f3f088405782c705513e7631980af05960aa241bc305106e1dfa073c7010bce1982071c0e30016039a7cdc2231f351646295852d0b213e6e0aa834706390a7e054829e9f33088c19e831c8f9b20343e64f979f021df2254c499095215b27cac77f106e0c1a7c9c155062d3c261118f089f23193c2e4406780ce093a7c7c79f1053210441447298e52001a7c6c11306093e2e3c388510f360c123d2cf77061910561fd84a70829128e10e804906aa091a24ac4a3092a15b23b1c8510f491cfe39f87629f13159c25847098e12155c3884f8787f610527c2c83710613e0e10e8045059a08fa395c62d04321caa7afc30b0e971d2c41bc8530f391cae052848b0e551e4610e8f5e8e57191c417872b0f220a7a39cc739106d3e0642887869eff087402685f104891e2e3c8872b0f360dfc183472f8e5e1e2a7bec5ab0e72208a7bdc7910e561e6c1834f79860e3dde3c388510f353dd63cd83089ee71e243d5c8530f251cce39987aa8e933db43a44f7187f601342f884109edf0fec02685f108253db642887908f4f1e2442987a6896b013c12744af896a1554257474f901a1d3a3e5c8410f950c7634e831c9ed7087402685f104853da6419878190821e027b3c5d7006a08ba7b2c63d01760aa27b1c2e90d1d2076397881d0b553d863c88851105d3d7e18b8319001a16c41234f5d843201541244f5b90c61dc27acc5250eea21243ff4f57867a0ea2425c0530bee09223ebc69d0bc21ae239ec6d107c2211c42487be8b2315fc2c8871f0ace132239dc84b109a1cec39e87d70ec21124291819c9eab15fc2a0850d0b292fae12f825317d53d4e2bf84ed08e6132a7a8c5811e5d3d3e350831f84460c7a34fc53f0ada1a7c2e486e90d8d3d3678f81f51e97073c012446988d214ac23146378c6e18d42b64f498a8a06fa7a3c54503813d164088f4390b21fc27a0c51f1e7f074c79ec7f310921da279dc1d30b163ce63b38f3790b2204279ac46d091d3cce1e98a049e631604211847309d6132a797c423099d3cb62bf84ff0ade164a795c47309553ca65f78bfd04c63002793c77110c61d6a792c71703871de440b88688373070c29781b89e4702e41544f218c5a191278fc18f039a07d278ec39307b93c6e2be81c71e2d3c661c786cc9e2f0f147884f15811e0e9a789c5770b193c460c281e09e1f13942474f0d8aee13942c44f0b815a02c42b64f0982aa0c6a783c2150459) (ReplayFast.packedGroup 6 0x21640a847dd90b21f723dcc7b91075202e3dc882c8fdb1ee43f647cf8f721f3a3a9c80d0ea51d164068744900b2144402472990a21ca2404c85110711d4642887508d2f20fc34b45ab903e16aa402c81b0b55200e41085aa8a9f202c2a748019012153a292c8010a491ffe40285248ffb1ffc29247599006149239bc7fd0a4905463ac8150800f1cdc00347318e62001a396c72d000d43be0c281e18afa07822c5c5770b1543b600d831aa1d7062c0f747198af61c6280dc57f203543662a290d89e5f13d479750e98dc24232873c20920b13e4e1118f92a057160c815431d84460c72123c21d048d091610e8244881b0fec206441387f6104a791c2211e45056628c8158848308741204243843a090a11fc21d047d093e10f824e8b3315fc2cc45978afe165a2cac57f0b29164e2bf859288fb0ffc23e440f87f6103a208c3fb0821132e2c084ca8b3715fc2cd442d87fa10b2154c221055113362c084cc8993160426444cf8b02133a268c58109a11c9e2c187268e3f160c38f47238b061c8a18dc22306350c5e11183168633088c18c41f38b0a07ca0f6c58503d907be2c281ee83e316140f847218b061c82392c5830e49435e2a090d68d4b1b0c3524f6584423d92796c5411e593c7e2c28f1e8897138c22541f58b0a07d2050c58307860282809c1df0a9612f22c4c1810aee067c8098588a1cb11cc258504fa09e1b32871c03b012d438609f809ea1bf192c82550dd8bfe189a388c6510d6e1c42834c333066a37627efc5851fbd3f2e32084ae90c71acc7e547718ee2218c83450d78afe15bc27f8594a1971acc83550c3838e070a856c7f710b9408e2bf90228fa7106479a84470fa61f7281dc1c703a93f2e37881691f95407e7e284449f671aac83a80f7a0ae1b3a079c0f301ee009278bc61721863c4a2c6c5771f661632449c50f012206ec29d8466902b205440b884d21411d9e42c876703b522461ce80730c2e42b40cf486183f606f242bc4730ade13b425547f18dae1aac366884510b2215c37847d5908a1b2a3e0c57d02fa07823d9c4db08911ebe40a88170f820e641f1476f843a407a3b0c6e50dc617223afc5590ad61c3a30ac8490fa9118e32890dc829f28ac4f7814f0a5618542a0854508c51cf63e2876e88c70e644ae8a3302c63c4c40888151026216440b88490fe221343af851f0da20684200860d00d601b4231850f1201185630a839912ba28b403986170da221340b188170ec2068230ac54321ad053e51589ef0e7a3f54519903b1faa28cc1cc85771122224c51b858d101e205443188170f6621843e0884d0da218540a7473d93de28ac39e8f170f5e40ec519857121651ebe51b895d0f5e26ba794c5711fc53c5e515873d13de3ca42c2895d145a28cc03985710b263f8c282809f1202038c8658a2e8e7b28ac4f7873d1e2e40ec7ea8a32a1bb192c2e4503b8aee40ea86cc18b03ee02440dd4f179e2e27ba869c1c71e213cbe33d8f2e9e2f3c5c7eac57120893c5e78b8a33073215dc2c6880f102a218c40b8861109a28dc4d783c91faa0e6418189010a1e28dc4d783c90e321b44331860d0d1d3c5e51983990aee163440a88170f820f8c18189010fb307dc048850f01fa052239ec73d0b0628ac4f790d90ae240ac85b82050fb2071c2be83992132434c78b50998dc2426286dc6e11fdd43664f78a2b21af3ca451950d58dc242fa866c34d06b206f239ec9ef14563ca451689ef145628dc51990cd0732185c2bf85710b260f2439e851121a70c0c48050d18da23f9442150cf8afe40aa866ca33216e26ba81dc5830dc20e642c68815102e1f0481d83dca17f160c33c90be9fdf160c7f74f299e5228b23d4c8410f513ca62bb83990b1a185c79450cb818e2f3a864c1f70316161407e814903da01ec04381cd1e95431e0c585850ab203f40f6480790c611b4403854e9fc715fc0ff8fe29e533ca440a509b8dc2426a862c5830cee1c7c29c8101204d430e40a8817109a424a343c5010d0d112e30b80710806112a860c0bf092142fe1e98722a17b16142ac83d303dd42ee3f287d09e5f161479750b981ae0092797c10b1e5d42de2c285710a8607ec2cb50b5831607dc2c283c301fa07ca844d08907c542ce2bf85970b26144410550b182c63f02857cfb50f793c5e78b83e0a15b3ca43b0444988321122855c21d06bd42561af909506c141ae0b48fba8f5f0f241cc857d02fa1ebc8354735800e203439a50a98bbe1722853c17d0335429604890a38a1e0522801c57d0b1a400c407503b878640ea788c57d07963c42850c38d0d99427e0ad8520a13715f484d509d902221643b381d6a1373c4484cc3c32119425e30b9092a12b01241215093871a1b42848c3a70371402e211900a936f1514048814b029202ac0728047008611844d8c53b03751fde40b87f68fb326c42bf89ef0a86165c2c9820511d60c0c269904509f214144d989b7136a01c484280c70fb204ac3abc7c50ead1f9643187e4a11f00ec06e508d8b0640ea845c54d03a942260cd90110f7d421e0b486b10a41421630b8071083213742244fe1878e0f7278ec5770b1a3f8478e5083818e076a840c5730cae1c1a824c5730e0d3f562bb90489e53205c42686d08c23056c0e281d484f3382413c8f28829f18441cc83c71faa3c741f086dd0dbe053a411c30307c5)) (q (ReplayFast.packedGroup 6 0x12428f5c5e123d548567768ea3065637c27f2cfe50b15484e2f582d1048d48463589078a41f100c28f520da15a3eb2905c6b1121d413e36b904f0e2d482636692079f62162a902c403235d480e27c8598a40314142cc4cc58a82165a3d5c7ab0f3930a635586cc97a330a45e8811d1989475e8eb845ea3ff1c8439186c321be3fac8fec6b70e1147ee39c86469ec33d8415051db82c2476a4dcc9b912b9453e7ea85710a0a195c8a78fd6a3f3031c8a8c40319653cae32b8f2aa26719dc36049b9945647e410089b91faa15c40b18201041244cc8f888eb136606041c7806f10a226d4282865722a144ce7ea8163040247d44dd89b30dc206041c78fc110a21a9c84089b49373058c4dc817d02c60e3c7e086ab146926e689989b8a3f347e44ae4fe59fca203a7a2cf45210d05de2b98657095505ce0bb800d02e547e681f8a32907b1394063883c908f058c42351e183021acc8f051f78302211a7ecc00b01313d9e0be81c702c63d9c29087ef0ff23d6c39e8fd903bd47d60e391f382c63ff480551f1a0163c9e79390d2800f031c06084070f9e001a8f7c04501b947b605a8024a3d7177c38451e9821613428f3c6d710c547960b1919ca3c713e433d868ea3c30e047e051df8aaa164a8eec4e50b11476e1c0819aa3b313bc26651d780823e1a8eac3ff0ad9474e3558f36a3a317bc35c51cf873e0a528e6c6790e49472e1e183eea39318cc33051c78cee13227f3cfe71e253c462fe85e10b911ede3db87b50ef2219e4338f10a38b0114123480390063c4a8b8c5e70d7d18c631885c890073ec478c47cd90061f3420344bf81da45c425f51c381da077a8e0c7cb080d46fe1348e728b1301b42c451bd8f9e1e128ddce890a36346a8dcc5e9082146de0e381e0a36b10b429f51b38d7a3bb28d8c1691a75124e28e910b092546be79a910b0a3946ae8d5851ca35b15bc2828594a3573d0c3ea51a982d234e23acc7591099469e3fe8866a34b1d947ad87e522e745cc0ef51a38bda10328d0c6250a16119a8cfc18503bd213e3bd884ea33b40ec8cdcf391e2546662f18296a32f02ac06e5195884613228c9c3830d99437e32890dea32314b429e81baa31f195c2848690a31b011c207518b8ad212c2449c4191125442627084032211462620985e90961461e0fa81038206041c012447189de11cc88e446f88e211bc8094f2b89de3caa8c2c67b1041460e7f3858aa303023c0dc517f838a07d28bec52b0a7606fa3b3c767102145ee312850f08d20a5c02591798be23e1a8bbc35d0fae0d9a8bac18b038145ce29184bca2e3152c0ef516f8a82142c2cd514ba2961d728b6c53909a1452e063914aa0170604805516b9e8641828b4c6570a0212ac2b3870ea2cf011c20851658cf613228b1c0ab01c1458629e81ee9ecf3d9c290515f808202628aec0bf0965456e07481f49feb1b847fa515980b602628abc099002a05ba3bbc7eb0eed45563b0856ca2a71284070509f8d4e427a8a8c181071e44ac7e0875d0d4e3d0c383851f0ace1004255514f8ace12c48a6c4ab008e104a8a5cfb50fba074c8a4c54b091d451e02180dca28b3efc0d0447588ea17228a1d0870d6241da823cf5b1fb63c468238f109f8f1b5c3558fc720e945062fa913f8c56173430c86471036209a89ec6d70e2944ee21986caa273119c234841708021cdc7a1851ca26f00f404c513582c644ce1c7907aa24b00ec2564fc58b721ae2424cfc50a391fa63ba87e910913f4e1e591251fa544c6825871e8c6f004c04c44c78c6e131c23e512f871e1b42896c403222d44ae0c0838f033d44a620c84bca24f0104207512590d21de40f1512382021332890c1010291447e0be81c703bd447633d84cca2371b5c377511982c6147a88bc6ab1e2644567a2851ca2271bf42b651119e26071c4078f5b03bd443e3c381dea21b3f6c38a448d8806147c246910b8fc21fd2884c51f1e86441e408858aa03f100c80f851ea20b0e3c0cd5103831e0092880c6d70e2d43fe2b484d0a0af415c28e50fd8ae21662360c47309911af636085b10d7943ee41b8f06a1f311b425e50f7901e3d6c0a490f581d2077a879c58b1e8a1482878c18f02b1409e7e28446a03b0f0c0fa485182c640e42018850a02b162c40990112071404e39a8802a0170e3c81c4fe18bc610427d4c80d0da13d9e7df81989e9f02bc0724f4d8c720aa279dc04d0be2091a5f5c6e10e3d224e23684ba90b3012c208474d8e9a0332429c473099521467df851e9097178c2064239847208dc7c3474d8e5a1d322c4c38b0b1121262bc9012908f15dc80a48418afa3ea225ac21f096920fe2c28f4c907b15dc79d483b8a8a224a41cc3891fc11cae15b872a9063006c7a7482d89ea402a410c581204d207e2bb901c845b1774116429f842e0a7a40bc25d17d51f16132884a862708547b3421b84360c4a124c21704910a6e10c829a85430864150429d84320a72203c3f7080d08ae10a822a845f085411744bd8af212f238bc57b0e2d07962be81e483bf15f40ef41e38afa078a38ac57b0e2913062bc84c0897715e425d44bf8af212fa114c21504511ec63e287b08a9f205c2a74759902e1d62396c8410e591d0e42087428f93214c3e4477f90a61dfa40dc85310611f8641e87e08d2f212434b47fd90921ff2406c849108d200642c880082a3) (ReplayFast.packedGroup 6 0x2fbe4fe89fb1402032c5f7533f8bca0a2c99ec03f04852d861428b60a677023c10752ff855e4bfa99cc2a300494cde302824ea66b19fc17a533388b6026a998c38b24a54cbe301824ea65b196438753278b0616149939325a64a29aa395c5d50e552d863018b4b80be093a59fc62d05412cbe3158646962f2cfc5978b1704d62d2a597c25f04a62cba59fcb1916c2096459f532b827e1a3a994c11100a201d2993c3c70b0616141e289d2a64b0f2c4e3532380a64c52990c42f081d4c7e05482a0a63b18bc15052518ba617d4928822aa63717d430c531980aa4c5298bc05504914c562fc8248a62718bc984531180aa17dc124530f838e074a986c6192617202c3c7530981524bf697e83048b2f150c2cb5307865e37ba982c02b1e0d4c0e2eb93011ed2191a97fc0a525fd4c060188f0688233dc42088041052d114e2298f70a5ff18bc18492fd8f560a827bbc0551eed1d2e184874b01993dde2fb87cf86123ddc124459d8b3a168c323474780ee1f3c3a352fb814a0a8292ac3cd24a9406e2a1820520354be620c84db09794bde2a18207037949560fe9254a5eb080c1f652f3807604b494752f1865e0c946de52efa5de0cbc1928dd2a5df377c1948e988ce719cc21484c8a2ab15cc8aa52ed88aa178c0208412a5d7024441d81bb0c4214ec7c38460a5d3136c2c540b382a602cc01252e798fe370415f8e7aa5cb01042f1845508214b8e161804501c94b8648883eea4c7058c9318520a20f003c00e857301c937562f485ed0e112fbe270910697cb2fbc135825f04ee2f925f7cdd504e209645f752dfa5be3a026eacdd517cd4b7e6f882b919594b762f783510d7d4b6e7238deb055a39e296cc36702aa0c7a96bc1f504194b56005801b02e14b4e004801502e14b4612c825f1b814b3e48080c7145d4b3601f92cb8bd6090a964c39f07dd4b1e3ab8818a58b07e40f75207a40e1b3a095c0c702554b0e2768592a583081c86752bf8bde090295ec0cb018a245a3d8c6b10f614aee022823ea57324441d552b7815e3d3295ac6391f3d460e08981212306077a959c2ad05620abc6e68e992426322a958ce671ce60c9c19283231d2a346c9118dca8f63421c0b483378ff21ec419b4df99b7237e41588dc8a55f31746fc82bd1b914ab61958d4aa557372c62f82bd1bf54aa66c492a78646356a952cf650c724a8e791856ca54336ec19582bb1cb61c0472c4e9ba40e1b426eac2651b49347668e8dd51cc60ab46e94dd585620ad46de4d25803605d268ece331c3a0aec6d84cf79a3a34946ea833319ed3496198832f1a49347674d8d1d066a373294fc5eb04814a760218174a537032c0ec52999466031448d45ff8bfe1b1a94bc52d1fed4a5639187250d8a401a949c0e3189d4a46023928f8156037a787c8110fba3ed4787528d815e037a945c51309871a442618688a513087c10e8292a50f140432b8690a42f485c40852858c3a19d434752838d3a1aee2f386baa503143c31284669e970934305447b88f6009221bc4370ff503ce93480f3032349a40f981f103223d2a044c0f501f2009203ec08900fa0092909c045242549fe27a86770d1d49f60498148a4a3186440587848b1b1aac2c6524d83fa4932488c39f074a494448889669fcf06140e383cb1fce078293dc4fd1df1441e2018f350fba441a4e1c6250d1d2446928839f1222270c52452798ace12aa93bc52f0a76119293ac4ab0ace4202939c6a710053ec67d88f12a4e305f442349c383020df442340fb885603ec26549c19382135c4e1526f8bda1192936c5bd0d7d48c60499230a4d70fa46c85269839a063c0f751bda37a101a933c50f029543c60e690f0a0cb1b3483286f69e8b3d1478952658ae6197c38640078186001a931c7f90e7e402a930c61900ee20ae3a2882a92230df48a18910a3531ac48d45235830248d292fc6590e1949760e39066a4b7434c8d087729943031c6505259830a48d68ed875d23433d0c8434fc18a824682488c39f074a24444b3496f8ace1c8a488c18102c60df41cf896f0402066c7e0875b0eba1aac7ad8fb5137a0e7c91a896f07d60fa410481c703be074c92d890f21a615c492c8910a4b7044c68d5259a07a1b8436191718e1645c438651038322440a92bc06f0341495607e81f0a47315bc91c525382c63fe60e38ff892df25bc928c16924230df4908524f89f61662926c3cd249703f40f95009a496165c296852f20111d663ac86d0a49715642ab83d122c20f443905249879a07ca4b7d235247e25ba826c579209925be900916f074a0e7c1be896b12da100c4b7857112e2491e3559076a48b19e4344496fa2de25ac900896d08061664873920309a623744b780c708323cd423687d30fb61f9425e81171b0548062b79200a4871504286859aa4831aac6d1523f82c633c291ec181216148ee0e387c0a473141c2cc52378806366a83bd0770a3947860b291e08927100c2495235874a0e7c0b952338c861bca918c6250a1e11a2917c52f0b2d48b632c82dca44f489c917922d1c4148be15682b918e148b61598c7ea44f37049138db4a4570ab415d8e48a4530ad473d5227855e3162912c5b90d7d488e02492218bde091a90fc65905ad3fe60be8ff90f81115e0258f86889b115c226853ea43b18042ff853ea437132c17884c8a43317bc35f52178fba))) (q (q (ReplayFast.packedGroup 6 0x516628484aea84f509c40846d388021b4aa2bc21b0b4208ba1efc30107bd515605f945381d2051a7e5cfb51f9a075c37b80bf1f95514606281d6a82f100ca0b8892a0cb1aac8324ff19fe207822c8c5910cee13e42aa8557099214e438f489389aa224aa27c11707c5513606c814aa897150c2ca5449850e3e0aa23c6d51e6d51161c483e2a8871db40eb54418cf61a22a1fc50f0d2150f66c18be304d2356a8d2c0ed08da46940eb543b8122033c0a5506b838e41aa1f0c39906060f82a1cc3a720b5505ea0b851ca75705349d554378706295aa1ac3a3280950ce320868c8eef03b42368776a4df0b0c9f5517d8a8a02541d1823122fa4d641b3917724dd50c62f4840c89ef108c27b93b0a85f3a9c6a083291be550b635b86b50b911116201851d0d921112a14c81713dd430616b82d50c8243023bbc1e30eee50a231ec63d08f950ae26c8f34a70f1aac9c3542989b212f2a13cfcd0ded475e21d87fc9f9f13cc211854123ae3f3aa12c5e90bbe117aa11c4f90cf61a2a2c8c67709f2480c2c885929fd73fac38f54218c4a1a2aa0fc2ad1be14d9e36b8a6a9e330e2436647a78736203480887b5225e3c649b3874106ee0dec34a814d0f4d18263e280530c111e9e10d87a70f894f5e37093d721b5507639a878c83371eec3df9051101a40441bb8f19065a066aa0dc6e124bd50660498466a82f1fac3fa5415808a2192a09cdd91d2e0ca469454118c0e093aa07c5bb0b861b1c9e3540d85be0a42933c09124cd502e48883f4a2f301348bc5199881e10347b88041233150266ea840ca80f01249f6540584620d9a96cd2d906bd500e7b2856ca80318cc15453ff843a088416a53fd87962a0a9fdc24d0b913f862288fe0a7f31a6c37553f78796247a9fac05b012d4e1e36b9386a7e716bc2de86b8a5df4bbc6978cfd0646348a9c3d387220114a6294856c8903120481253f1884e119a9f7c4d70b1545ee049917aa7db17ac12353eb815e0382432c5ef048912062408864a7d3179c35c45ab86ee0dec10d85fb0b55219e3ba886688f319dc23c53e7885613429f2c6e10e19448e27e867b22454f8e30b84030da549fe05a82faa26304240124479845a49fc2b384790c4244c29f0c6b112e14f7e1568d5aa7274e4c8e653dd84760b729edc3cf23994f66353936a94ff03b453f511b8d56190c88d53d7a1be1c329d4c4f527514f561e783eea22b100c77c44819f9a3d0c355851d09022002377c4e1080644542c5448189021bba936c5af24d94f4e2f7870ea7a30f1c4e94fcf8a8213cc7e753cf9eb63f6c1e487170a9a1f029e6c39b0da14f2e35586b114ad4f2615485af048d4f1e1fe85150a7d033e06780d5004908e611c8296a78b3b0c764848b193d4ebe33c93af21b537e66fc93c505760ab472b53c59d1e0ad47144337866e14829e1cc870a3630d2711ce23057a0abc7274e239d0e0adc71153c18b5e16dc31353bf8a4e14d40de53bd831a01a2890c4fd22413bee20186171df54eee60c8ef304e237ca9dccc3f18620aec61a53b79eca0be433d866f08f94ed673a8e7f2767146c68949b18a5626c29c4c09127124df29d8c46708c2178c7c353af8d1e1a342ef90dca75b016c01d809a9093212422253ab8d5e1aa410d85ab8e6616aa9d4c67b2329415e3568fbc8da7415c36953a7874646029d2c36706ba1a7418f53a3831a020c0dd507788061ac483b4ff5a19e14b47fa522f83e207cc2ac922ea7431aac7de539f8806491a9cec1f303e214bc2ac8594a4fb143c93e539b8af61fea981c4fb0b2a14ac29784cb0ad207b2928c26b24a14b3e15f93029eef097c7bb52bda57a4b3a9ccc18123b502de2aa80b69fa706147e951698ae645a29cbc2af25f54c1e1d892c8a5c70ccc9835229855a48a2961c56f25854b160c592c4905b02bc971422d8b0620b210ac21504594b062a192c0a0130804804522386b6488a9cac169233911ee26784cd085611ea9c9c6c50d86401c7f58722a723136c20c84ba898f15b405bc0b7098d4d669ac83668d9f0e3c367538fa1961534431538d88da4be29c5c3cf21d14e262dd85b317ca189a9c3c8651f9a1bba9c2c10109954e0e1d883f4a7030f3c1f9537fa15a1bda67fccf71a620c8c67f536f81d201ac0a053698ad61c325f2c50f26dd205e5f29369102e36ac1348bf2a6fb0fec1fe854508c94dee1da83f4a6f3004400f80dd01ca4dde2848176a6eb4dcc71d82bb1c3d4dce15682b51cdd4dc6277817787f60ffc0bb521789ae11b490b858aa6df0fec1fe80910a8a1182975c54525d54db663e8c9b056231ba9b5c659076e1c229b4cbe51802371412b8e08a6cf0e6c0cd53658cc64d8e3068688a6c3031406389b48c6b17f431a85c8a6bf28dc0e18a34a33f203c7ad919ea6bb104c255535b86ce179c9acc35d0d3a1ae2592cb5f164a2d4a20ac0470bd210529abc6750cde1722443c8db11a23f9c4434b918b0616141ea8b90a6ab1aac507535385da0a529a8c63f0b911f3e02a87ce8f8b085c3e24fa39f46086a9a7c13b01b916fe11082a90b7e0092592c2ad16494b2e00780e497372e6c5af82bb16492c2e02292ca96132c1c58582ad16114d362f2934b808a090a9a4cb5b057a2e129a3c69504354d1658b89ef26872b449a18b24a64f09ac15c89ee97234c9c5c8534385722d7a9a0c5e10c4d) (ReplayFast.packedGroup 6 0x67c1bb80f52062021c21785090cae233c25784130d6e10c4a2648cf817e071c41dd09d1e2510de818819f230a0ddc80d883b038e061407a8509086e448454f8a0d079651b49d3909b017e056ca31483ba062067c8c28377086e5132213d19b261d03d61bb9185033e14240bb94170122151407a88cf246249f4312928128da4a242058409092e20ec2988537084a109c0599154919f151404883a72122416c29d818908c2102c0ba40f5a30a505c2a28091033e0ddc2848177203640c4a1c8437119e233407a44378dc210c49e7843706b206e2465c3a328b90dde0cf8c1d119640c41bb843914a9232e7a288ca91b3071c87748cb8b0e232c2178377230a40c42be8a5109c2442420181850b16056c40788130ff6203420c8f4114a6023c8c0837d0da210ec27e8c1b231a052a465d03114ce232c467d0312899232e1bb91852062067c7e58a4f08730e0c8a14377a30a40c419088d908722a5446588cf15222a7c8cc808f141a0f2c1c68376a33340c454a81c708722a7c8c28a9111b206141e59121141a4e9c0ad920f0fde426e7ad8fdb2736079438c8417083203a43318821152d2a5621c88d92062426c7f38a94a137461481884e10b16204c406909721364e9c0ad9108a1373f9c5084439833e40c48c288d9213606142be8439011e283430b838d0eb210648628a96887340c48c288d9213606145488403085e15f48908a0d07464e9c8cc815b183e483c3f787fb083210e493d8a96a2430614818857d0c2e0e343ac841922422a5a84dc19f11b7071c789880f1eb6426a46cd185206250ec46c80910a8a2334468943901e923668189185286e50ec048854528723f9c46c88db01e951367f38a6aa87750dc8188a8b1fce2a3aa1bd437282d50e60c4816b037550de8c28091033e143c86d85450a7246440b693b0a82f40c4530540582b6147a9e7c6e11fad4e7e0b185209fff02fc7ff5185833e30748c252eb8796494a938c3b728094616818918512e9475e1778294a35714b486d5185a062479453350c58dc243128b5d16b12a20e544b4516b872e0e744f9513b89ae367289ccd5b04a6358a7fec6a71e313f467e88ffd07b944ce0aa912d809205d287bc2eb028108ae2eb822aa0b30afc6bf43918d620e42812c295051e188c12350018f721e3a3e0c5190ad91d06024823e87930e6c0be857d279e0f24421875b0f821b443a091d70ee90e66201897881f30e4c1cc839b129903d6048850f214640040a580f501f242e44db50018122428c07c850f02961204a1d80d502d64baa7ffc141029603a426984bc9ffb1ef47da908a9f97143c86d853d28ea50e26c3c6790cae14243464c1d8ae24162543c25d2645262681c81631ff91b4e1d48d868903140ca264437a1020d347eb44318dc242020cfd0310902067c4c5843121ea2a72218d031090206140cf898b0afa1b4c5468989141e2a1c52b93cb286e464c2189209086e210a543c08f274e056c8848a93038e3c4c28490f6931306142be838d0c2e1d6420b84191532213608091848da740c4240819f131606140e38f13101e3d6c60e81de890312044c4901b0d5640c428486d3109a2a1c7e588430fde425c8c99061141a29540ad93a69f9706142be8fdb0ff6409420b841920022a7a543c509038e1aac7e546d3890214244c486ab0afa02442a281852272183436586d3108a056c8b5484d8902262480d9031150d10c636591ab108621343fd8fff0862162a4c4c481033e40c490081c70a121aac4c48fcb9e26445c40884011f9540068998a96950f071c2848a8b030a3c4c40788111eb63ed40ef900128a526c632d82dc8903067c8188a87090243d44c246d3936206e4230837d0da51206543848121eb150c8174c1d81d24292223c41909aa111a240ca870d5640c40cf81c70a2212044c6902f22de166429689830aae1c7c3318677282e261a240c57d0dae1202543d031150e1aac0cf89890afa061460e850f0122151489c860d0d9646ac42184010ff6105c2304c1d8d562a445458403273e14748d5837d07060e343f7860d14aa28343fd93a7011e10ec14b919906b63072543d0310afa49c489681850d56445c789880f102643d43fd880d22762a1a896cf13225a43d64088fb5101e3d6c0e3809121e944b68968a60a4e3067c818898524e21aac896938f1e26260c4b4881304722034850895080c7018c1274f41949e425c4f9419fa06251cc0cf8a9d247251cc818819f153a2a4c0e3817d0a22058c91a8a5728aa40e40cc837d073a01ac507823902962a3405f8f40a8ab071c3ad875d1eb63ed40ef945503a551de1c78758a8eb14e42968625283151ce0e3905e90a713c4429547185560ef2a37c38f1b11067e1c78f1310223ed40e388132022203c7ad819ea6df143c2335271a4e23c4c4088fb5101e3d6c0e383ad012643d60c290f50a1e40040a1419fa002067a938c37d20624dbc938912d13094dbe9388982833f071c0be819f26de077aa36c08f029551ae331913ca75719049b682b7057a387a11cc0930c4a08e49184377830a15f430b93e3212e1d644218845083641447ed8f4306ee1c5c90786df275551a602d8024a8cf143c23054658a12052a857d0af03ad518e3b281d29e83100c7a0546194de100c53b545f925a100c4985189a31212b2a2ec08b02da06e2a2dc0cb03ad)) (q (ReplayFast.packedGroup 6 0x37046f682b11b691dc686980c50ee14c06006831e9e4b06140e38f24a0d33bb43648ee49d2f41a46944dcf9d2e0c9c1988dce9d2f37641958e96a0d341a475c51fd8ca247f28dac07b012206a48da41b583f64b1a0d3c1b5034e14fa7f5c5d7057e4c02388c6e10ae23fcc38687110d6a437c7f55495879a0fc2a49c3c30e2d52461da83ee9d073a0c1f28e72a8cf1b5c806c3892019506e1db941aa17b07ec0c590bd0b2d453e36b914ea8730b6c1aa82d8816707ec2a19439016607baa2bc2f10d1d44160c09104a29f0e1c80645ed8a0a195c2b8870d0e12453c2b385eca7633ed4a2d53a38ca617229c4c0d301b600923e6c3f70f993e8e183879f0e5e4c622cfc59f0b4e3e8c11753518a2a145c2b0856326a1104e2f18412a63f18b498f530f890a10fc203440d88a21032963c5430b353566194832d1ab148463ca87810f52515a033c65b095d0196033824f00ca14fa750c3350625115622a8f469abf354c6bd82531abd347e68f8cfb1bde0cb46e74d1f9d42347c1958d389d430cd41948ea0a34f004c0058096a33f06dc22e809ea2f7002c1518242a28b1e3c3cc8249000a0a82868d29125e611827c3c56b03e93d1e2f186269a4f14342a08592938308142cb486387a243a2352c1cd03d9193e10385968a6f451490744f789f6469a240c481065e0ca474e44819a660c8c693425784ae09a4705442799e20ca46c24425982e110476b418d831a0e8421384250406490c524442784064b1c0c68f87074a4e24213815b2421109e0488545274606ec0c480ce82a7054c0e8418d9f0e080c0488f47031206342409389084d12061018091037212048bd4425840602442408425122245ec0dc442584063e1c9c48425031a0624213c0cf24cd1096101842501aa499a212c4250caa109ca1f44c7830a444222bc1c7233e162a213c621084b080c82d837d012215140dd848108ae109c212846508c218342698e9a884f080c82d83a1012212042a281bb08ae13dc0ad837d0b0e05d428c81530c9e0ed41f2857524d2143c93390a5276211a405f82d30a6e18343468427098d193e101905b0742091443182d70cb2080c82d83a1048a218c16b93891f0e02442a281bb02ea054c0aa848108ae006c28c84f702b60df42c385750d7a0fc41e1850f0c9e4ec4234847d0b9214dc306856d0d4a1b5435e921521a241ec52f486384064b1c165850f261e4292213c6d5084e3a6c4e0886329214c3e34682f107e13e1e1018091090215142da800f00423e1ca3383a1261e05d40dd530f812215149875467812215147a3930f8a76519a887c1c7221e4c3aa48c9e909ae2792963c20324cd40d67bf82450bca11927aac203012240d2779c1ff1ea904a69638128838307e40c583d103de15ac84640b3838206f402d803d0165385e7418e1704be09741298ef3183237cca47c03f291b1794122548ba302023c251828ea91314640ba5487879a0fca889c705222549260c581f924911a7634e8318a90b062c926548380a2009c0888076a90317443e284070f921e22a3fc1b1012d4b9e84381690ff21cf40ed4c59a5ce316293fd27f055151f60ff916ea8f7081c4dc54798c760aa2a3acea11bde0c8c75c546d867e0b04a1b831b00364f22a31c35110c951761359300a8ab028c066545380be09f404e4ddd9b7e377412f8da699f333e41968de0a5cf514c97382b91951514e15f82bb18fd31666f68c5925cd3fce3708ff2a89b4d5c344543b82c22102403c579100d4c0e6a58ecb065e37f28d3c0ff260607fc2aa8559099614ec0f641e583ca3d668d3871683cb15347ac81e4a873062c0fd81f2a86f003400582c1055216f418d54178882101a9f3c2c527d93fc61e28185038e3fc2838d07106c14f461e18fe8a79f058c42043a78fca3d6c1d352b9a5720ea29dec3c527a14c0e0ff9302816f15a405b508d879e42329d6c12d27594e8e2a293a2a5630c8495847d389aa1f4a8b6d16d0e494e16347849b0d114a260c28f24a503196c93ec501096149ee329869098b30af462c52778092091a8ead1d51d0147661ff83fb0965475615d8df0a3a3146428b831aa38f11cc9f351a1811205122f6c5ed095545ce04a9172a33b0e3c1c18968952b0e8c54a51318c4244c28ccc04524dd45ce2a29277037d45563d18308a263186c2e451218cbe225284dc51523a9130633b84c0a123196c2585071a3a20d72821c5170d7d3f2e32f870e9e931ac48c94f418a32145c18f4c1b84964ef254fc47309de12c254ac0951e91233e03581be89d7189422f44c188e6476225fc58120e111de3f28f5b0a9a15248b94105820a44c221bc7c9104d0e9e07684bf0a4613021cac47309d646521bbc47309de471a0cfc4fd238d05de09e869082b3108c42640f5a06246141bb901b01ea10dc1d3808f02b2295480d8a0d072a185c07bc6b101ee421a0acc759230a0e9c21b88cf010e03d4217819f06ee142432b86b702ee12bc2b48477082616c42da905503120c640ac475982b6467235bc57320850e9e818918506ee406c21b83a714aa1ac48c9918506ee406c818843714aa468442243a786ee461428483a7119e51b21d3c3770a1210dc8c283a70372056c0a580bf084d10de07a918506ee406c818857d086e023c35b8a0d030a185c1c68759082e106454b84f108e64e1235bd185086e) (ReplayFast.packedGroup 6 0x7fc91c54e788063eb2a3acfcd2059503e7268e8105623ba2033c50901b2019a84ec18b0a86503a3eac6f11f9a1f52275c3fb07fa150428584ea99ff0fec00883ff003e15bc7968505231212ac32d80dc99f3031484e4cf799fe33dc193832b19f1373e6e79474a9cb07e4a43548f879a4b125eac06f17a937860668749167d33fe67b8cff064a0ca46f053b18516523a9b4c5630aba14fa8adc5510aa648727b4cd8304be358a322c62b0bae19147b49304a17715649b4412783ae049c0e2915aa15715bc2c95095827a038a499c0cb018a24ca83bd3b110213e4632a8f90a06f15c42c947b98f721e627ffc04906aa08fa7beced7091632b27a6c2e507dd359e143946298fb18b49cb4c6f822633925e0cd67241d28b60898bc08fd731f462b82ad18dd111e20c840308da111c85d84bc8fa30d5c43245258af2135420c84030e6e1fec29287dd0fa21fac7ff49bba15642524d9c2170bf23df24d6c3cd00cb161407e9255249a26b42b281cf0a5e14f403285b70c0a0aa417c49ad81fa495417982fb039e3d32448c221043e03f41e682f28863099c70543c9946a0f2479483c9146a26b444b8431258225740c08890886328ac85b8430935b08040fd8a2b08630e244ae923d02c6402c353875d20223ed43df883903b628dc21892bc91d706041e3819b10710f2651a8a2d137640dc1e4419b8f7e0e240cd43c9945a28d41e489b329ca28ac475820b029e150c81189b501c64d841c48c9f074641dc4d654e5946a26ee9608d6c936726cc51a43c9946a26cc51a8a2d040a08241e489bb235715c48d590b2879324f4515842f079128b651a8c1d2402038c95e8c4e879326bc1e48a2ca49f042c238523584aa39b21e4c1c7079145762b484aa91230e3c44889ef122236228a7c64122b93ce679c8f0ca06f40c45154a3d8ade150c28285929477150c0fd91ac9473150c102902e92bf203484b4897a2de225a481c18b113303f40f64897912e150c963851129c9225e8b7890312be225c44c924f14560e6ca5c8163246a362451d8cf114460d2c3884903a2de28f4900916f1472257c9278a2b229e307481b8902a29f453c51d524f945a0f5c92754e5920646b481b8a38a9c713e42cd4fff888e01ac7ff5027a04e4462a70c6a7235d012e0259127037121460be8850a41715bc32749b39faa26ca00bc017003a043490548498806135420c88489fdb0e1c91e4787838e3fb20f0c1c720761e1c0f04f399e724172a6fc1c72617434c98587729e5715cc79554338dea198ca1954db86ae4afa7fdcffb0331535e0fe83f2a2af00f48ab54c984060fd2a5fcffb2071168e01685a28cdb19b431f527b8c4249eaa12ce0f04d63812986c20307e54c2e7da905c881f100c3e9404b8096103a927c9b922dd46561a883aaa2c30f448468ff70ad6458284dc4fd22393f8600f802303a2426a27ac4f523293d762f086b91ae716e43134d6fa53e4afc3844d6d87ae26e26b4c209249d359e7df819c9abb50943484777830a1dda6a6c49d1fc101e62f191668053065c014807899d717dc30c930b1eb92f6e13287c88f4f1e9c1588d828f9317dc22085d5261a1f123d3cd6b1ace35a46ae8d6d0baa536c6a6864105560d24a6b8ceb050e0a245ed94bf1ade538c3d387c929bd33ae6b98349047e012428d8cea9acf359c6b547c9904e33ac02287c89acf536c6a68d5d1ada538432082ab297e1e9c02294c11ae647142f294c89abb359c6b494db1a9a01341558d5d1ae653046b54d67a9b6353402682ab0be2091c1a48d6a9abb536c6a682ab1ed63574a6d8d4d009a0aac2f8824706d6359c19f8d6a8f931f24a7254e186aa0d5ca708ceaa9cb00b42d1847f02ea006c7d34d5d9aba09fca6454e38556536c6a68641297e1e9c0228d6b2982538628d8d72a9bf094413d82891aba35bc2fb94dd88821862a6dc2bb056a3592a6cc05d0352025a9a3c14d268d535e15585ef238a5356a5f87a6a9a701048dc54d18196031447254cf9b46367c3648d88988f533c62382ad1889533e15c82af1a995336a6294cb989e360c1578d74a9931b246b754c78b7a1982a62c2ab01c5530e19f86a3063553061ab9220a97f52fc15e82b71ac952fe6b882af1afd1e9e6248c4d0562311a0cdc19b0f4d52f610280f4833706040cd54bb820620faa5cc39b20f913ce2a084f323be4652449c893241d52de1e2838724a53ffe20c846d1ffe3cd27f2c4db1fca4be43f2880f0b153f962a48fe4a09f1aac82754b5818a0c040945185841e4612a59c6ab1f85224e3f787e5112548cea2d854d246552c62a681d6a2db19f44b7c96f22d952be1d883eca95b004c06f54ab82c6074aa54c4dd22513eb6063942a8edb1db47d65443a8863eb2902c6ab2409529e1e183f2a94b022c0df47af8f5e3c4aa51c31f06c504a6094858aa34b071c06384d92349528604781bea93f09fc17b54178786461a798c39505e23cc2948c49d252102ce0c580b28b471744a0b429f9f023db47ae85a3053d3a6e30b8e9aa93b0f4c08587270ace15ac268853b03e914de0398536a5473d9431992a2a7333c4c40990112731526e0888198a9330c8c75454978d621aac4e24bdd989204445ee5229a452353a915c2b71b5d48a66b282b31891482e10f822105ed37b6355920a8fff1cf43ff4db59b6a48ac9148e209b6b)))) (q (q (q (ReplayFast.packedGroup 6 0x5232896c519225944862e982590bee1862318c5fd0c6137162208dc4a1ff047418446318a2e14542ef8630a13b014408b8076a0ef3e4416c502b80865222800c519007a400280ac03b0a2a14640559468a00306ac0b845298a4e14a2737c5f9263240043354e219cf631fc15b8e209b6f4eac9b682af1c75316e9d58e6e98a3314415c82bd055e36da628cc5118b60ab463b4c5185620aec6284f9985720af45984f738662526277fc55509913a5e74b8cb31df2122477e44c58b0214c4262856c9d2f3a5c77f848719793a5e242848b196933ee74b92e319f60cc469c4e6d8c5e4c8c7b982a09c1f009c08f80769c1305540b84e05a78632023f5c7eb1c0a36fc1578db29c0b0ae41598e1e988f311c9144ddd8d56414a6e2c02d29012fc601c8bf09837009c994466d8dd219b2040c081183536ae2ea930e9b4f0ae4a2e4da585624c7a6b3c32d268d3516098929099ff0a348cf4cef807e514a646c33f286d31162b89202816f158405b4b0b807e359a31ec2d1161502ee05d863c8b574dc400c45238a4616aa003c3f7000d26c606c89b081f303e48b54c398ae2497a61bc29103620a4a617cd891b0609cc6178b6117c530be6c18d8904b6358a603c1c728a1300601d919697fb00ec057934e97e70a24a314bf18bba46f410a4be580920d3c11f4bd58bae3c1a459c2bb057a3112458ce611ba20ae46464279a3763a52131cddf057a315a130c26104c609e413a827317e5098e1308bf11c0a09dc707426184c2098c12e825f180d098e1308bfd04ca39b2130c25b04c60984600426f84de22c46ee825b04c63712137c8b3284a099c1378e089167369c6d282751b5522c61298259246922362b983be8b7f18cc07345859ab24ab468045758442002c00f80b503211136120823f0b5e023600582a8806b0f340468034858f30e46208327186d07c62eb9304811b24441f94035806a07c405a82a90c660ba4046916f03d74f04344408d806a07c405a82a90c6616f42db85af079a49a408385bf28f20ba47b2908d07e61a34344808d0b0a0b1c29a81eb0ada189c1d58501076615d2163c58503de159431386c7089902360c586270a8a02340dd41f1879a00d42c281f10ab215942b592a505f500d61d882c905820b1c1558d63079a49a401a88b3111a0f5c12988b106520f3493483171b0922ce6768d4f06520cd41978d771b023e646bc40359b060f5c4468253006a22c66178cef115f3e547f5488d9aaa0dcc18b8d50806b094c01a8f950451220e33e818b07a6042ca4e81f50a7243fa43ec0d90cb61424033868b25da05120e9c1ff0a0e4e72061c0c302ce074a43dc23107460a3a3d7c2fd0f5d21de1d194a08b7708c48bb44eba0ee4fba22bc5710b3240dc095c5430415008e28786268033115c45d8023115604ac00c94bd296e21da00cc12b0046115c45d81dd1166007c00c810d10de16ec10580ed0a86408c4378011003e037ca7f8c2c88af008c45590030255008e09588b3004622ec275886f01da137c22b44eb804622ec09588b309d6080c43b81c710f622bc26d858b10223ed483f487b82fa0fec918888d073a405426b887b116113ae01188bb025622cc27588af17ca143c43b817d10fa44ec458487d97ca21dc1fd9231111a0e7443dd377208222fa275c023117622cc26d83fb1b3a366c2849500804722cc00885c3004616cc27588af1106082491c8c1d0a2222c435c92c710f605c443e488389d604ac0ee88b30b86007c2d98019021a220c9608207117e1ae49204883915e21bc0768011003221dc04c8bd48b7704ac0ee88b3003e0064086886f01da331a095c5bb10ee04ac45d902b02c60044011817111060fec6788d4503fe33fc7ea9502a05716ec43b80110b86008c2d988bf0d7205c444ac6ab02c6352a2ddc883031604ac2c285c30b6622ec2a181fb278e16ec455909d205622fc1c486b920f64194355815b248e46442cb85590ade07b445892f3091632fa2cbc1fb0b2d16ee0c585850a864f1c2e185bb20121b1a095c8830b0a170c2dd812b112a062c89088af0a8a4f1c36381c11129448644a88b3290a49241e6886f01d24b142ac81c51e26203c40887e51f6a4e3497c88b10a92075c8a780bf018a22fc89091d8913f06043fd412b8256225681f88768257220c4558f1310321f0c0958895113e22bc1c483e306022f94437489f915604ac44a88b306ea231478988111f6a062c26d83d3060621bca5a80c501d245fc0eb4303831653aa095c8ab071222ac7898813101a3c644558f131026203436886a7025641b444f412b9e2620643ab8813101a170c61488bf076e04ac44683a304624b62095c60d07f60ff430b88af22d215149be845f17ca22c403584d310de0c0c09555078dae474a275c54107f600441fe801922de13ac28584610412081c04b55058412490aa81c8af2a03100c45854ff818e22c2a7ec681196a044c74548cf82b6233aa7dc3c3236d453e1fd83ff1f6a3f340eb914f0de553e61e193cea9ef07f4a4a4ef787424e026a1c3a1295d21fe1e892c490fb0fec26a840302c6350a43dc3fb10fa21ec43f84d50d56100c77b5429a44e50a2a7ac52d27b553ce35587d4a9e30c0c3d7524b83ee062c925505b83ee062c82d54ef90b653b64068f18a4970f4c92554eb83ee492aa3bc18128ed42762bf909ca9d3) (ReplayFast.packedGroup 6 0x3dac34a8ab68ec71d2410d8b5506d2176c117825104e609dc3b182c106923dac2d44763817e2e7c5cb85dd0e9b146c5c9474986ae0d4455a827316f517762b0855322f23dbc22884b08bb7088428b85150c6617ac2e443698c060da4139827717020d245cb43738a362e9a1b4c60306d22ae413a838686d316b4128821b16aa088428a8519007e017c99c8242845f0c8410d8b55045e09441b48aab04e62bcc1a48af486d3088405f85610a2a14642a9803f00be0094151917b1ed617ac57e8aaf09660af4517422f8442145c28a803115d20ae4135826915f62aac170860325da2b5457c80a30226177411787830e9e0334557833b8c6642a219cc21b16aa0cec19c8ae906d2094c1b94369867600c419c8ae905720da456a83210e9208a21b9c2e315d90da610d82e916a90ce610d8b5505d20ce214dc25305350d0612f931086730cec018834104362d5419083690556176c10b876306722b5c591833f1636028c089805505920534598837304ba097c5568b2d25da2ca41fb848b0e990dce08980a31eea015410b8f810e52169498b433985560c8412982290efe1e743d48adf06722b6c1b987888f53044c184476385562c7c56e82530146044c02a82290efa1dfc3a8879d01de3ebc7c645db86d20aac19d834104362d543d482c913660ce41a682e3162a2d3c5a08b4d0ec63a821b4c21b16aa176c1b449b385c62d0a2edc33b00620d0410d8b551716176c129825d04be2c8c5968aad069a4bb45588b368bb718e411083210bb62acc59189b315bd2ace19085170a2a0d3457289b3166e2cb42fe85c90bc62ac628d8b289367015408980a3057208a44f7877d12221d445158faf01dd176e19085f713660ce41a685db15ae2b6c57182b904521d8e3be87631acd1e261738ae08bb7176c2fb93170f121dfc6d38b1b06e60b9c59349b396462b7c15c82291f2e4c5a19dc21b16aa0b9c4d983490676086c5aa82e316d62e3c1b98b449367086c5aa83410a2e26cc5be8b7b28da0b8c5b38373168526ce10d82e716a90d0610d8b5505ce086c5aa834106d2145c1b5836f171e51b45b647a985c62d121b4c2e316a10d061be8519274a0df428b85192946086c5aa89b305d20aac1be863904420c841a087a9156209bc1b48ad7162a2cb4314c1131eed0da65aa82210c721ea417486290efa3e04559836916824c445b8436986d60da41738b4695672b6c1b58ad89563086c1718b54955f2bf42458af893670df410d8b550c7208847a0836305c61ea41be87971f32145c28a85e726ad1ea628b85151e211e5e148826f13dd1d260898fa0867f0cfc19c8b1e806300c40178ae884373d0410d45db8ba6173c59b421b84362de22d4cb870a362dfa2d3c345067e2e7a2d0c32106920d3458d8b750bb608ba2cfc08100490a6e12f8b2c84370abc052821b0b3e0a6c2d08af316f60d5c3a48b868b430d241a88af50e922e7a14dcb1f16462ba41a6829b166e1e543d48d668b3f086c15780a506420894018859f029a1684579459f8b3e484415045a1855e02941908af515d20d340188b010bb608bc3cb877c870f2acc1a48ab484370abc0528299043202fc19085650ac2145428c83870f2e1df431489b3005e05342d08d67043616a42d3836b06d20a843ca872d009e1f4410f860505de093c05e82ed004a08dc59349b3870e0dac1b48aed05da2bda3cbcf6d05350e1e1c382af014a0c8457f8b9d029a1e5c59a86290efa3db43b182a10b4e086a3cbc2af014a0d5c5dd87499ace1686399879705350e1e1be82af014a0a6405f83210ac2154c98e87951eda1e043cd83890e92168457a862915d20d5c580838706d62be457691791ede4bb4228827f237a12c2314c03104ce08a22d0c7a90f020abc0528219064200bc0a68d6704360dac1b485a10b5208bc396804f0c52094499787d1968a2d3c1ab8b148c533e343148ad7162a0bac5934749855e029498e8f6d0f360e243e887950f521e04190874915f62e5c5d9802f029a0d5c10d8b2d0b42099c78347d184ea0c1a3a4cd670d922bea314c62904fe08c411b8b4529822d3a314c9ef265e08ec5a287d1169d0e1e57885e513660e1c31487490486012434a4749817e50e434ac51b155518a605f8b55055e047431494390d2a146c57e4695855e00cc052848b1bc118a612189ef009209cc28d8af2870f26cc5aa82af15e200cc05285e504622abc08e83871706122c2eccc7d0e9203321c3caf10a362d542f2827f04622abc12885d900660fdc10e85170a2a1a542fe85c90c520e1c57684a316890e1e08e82af014a014c9cb92fd0f2a1d0c1c38074955f146c55584a3156926ce57885d907ee087431891bb0a361a5613f825116aa0abc052869506aa2bfc5558e6d15d91a5613f825116aa0abc0528b9d0c5e4c743cc922915562abc1a189b30d2a2ac2914c2af014a39b45a251bb96aa0abc578851b237a2dec5788b550a360abc8de9229237627ba914c273156946f61aa82cf15e62aac13989eea377029410e8631055617641fb82190a2e145457a8b9d068618bc5b582a10d2a1e5440e85f31f212bc6578851b16f62bd41a18b6b16c2467e1b58b4495e30d5419f919f0a362bc28cfcb610a362bcc1b58aeca323145c2f783570d7d45fe01f828728fd45ae8bc927d1edd10de21b8618a29f058c4bf513b8512)) (q (ReplayFast.packedGroup 6 0x28c1bc894f07421cc44fe811113de301c98688f682230e842c180e90762350c97a88f72386460c08889ff16ba2ffc33e91c7034a06cca0882fa8e63032c82e89ef11ee080c6a1437990060e3c897815d2256014439887350e661e346b387c506f11e261d893d48ad327c49c78a028287080c047948b051e179414a40418ad2156406b84f101fe12b402081428f0751441ef94b5038a03a480e44e589ca162c0b488111f6a420a3b1cc511b8e389c1598c848ea7324c6eb82b31c6d1d3e19183271bf91d360b98e0906bd1d2e1f390e88e933c8ca0146f38de61d2473283231b911d2619883271b791bce7388dbf06563972369c3a329491ab679e920e8d2b0fac6c1465d8baa00cc2034653871e0e244a846098ba609c478345a984ca16a22f1c573096116a60138608859f17ac16784a28b4f0ac408b8da50f560c222d0c383282514567418df306463a9a25ac21f04420bd2243c76920224412241c03921f50dce6f183251bad0cee8d289be814f0cec05386d50aae0dcc520907314ce164453284830a86165c4e09023138e244c8d28a6289070dcc05386d514820cec8398a670b2229942bc8557208a298420c897502c249641cb89c71fc6244c03784b486e70dcc19d848723c2120a25ac1a1113e1d6a241c4b50906071c86544b58d5a15ac2ab887f0c9e41ac4e7437386e6121e19d86d50aae121c4b3864f23a62922243c19506761b844b381730d7a2252241c97d20122502206c6ad1f62464a1e2c3bb23650e1e76083eb1d9d0dce19d86ad288d0cee2b58373067621fc05386e114d10cee370833b014e0dcc53486e10aae193c540433b8dc227449ca833a86e70dcc19d86e106ff05cc35e92b9070205843588d3086e71b844bf433b8dc2292a189c5390e49029e370831314960c4c05385570676165c52483698daa474a053c31306d20dcc1bf86e107ae0eec37383191d462e8c36a80a7038e3ebc7f88f1b06d61dcc70a8fb505d631bc0eb437f862626f2053c1c71f5e3fc478d8fab070a1dcc7da8fcd1002075c37980a7090600bc15e874a86e71b841eb83bb1d9d0cee37083d707760e2419d4369878a26f21abc3251a750cee1d48eba86274e3c189925d0dc2274219cc23505aa0b5c32e80de86270c4c370833903f62a041bf906c86731b841bf83d707763aec1eb83a886271b841eb83bb0ad60dfc1e981ef03161b4a117c4ed08e64534872422982e646c210dc1e9026e0842018cba106ae0da419c821b16aa0e1c01882c9177a2c0c19081bf176a1a3c928842f045e50c42df8228845f145c329849b0cae1ae4114cbad0a362efa0dfc61d067500c619c8321045e06fc018835706d208a43bf879d0f0a1ce45dc83730bae0c845da8bbd24a218ac189842f259e2eb423f912721fe2afa1c3c321045e06fc018835706d208a43c287390672086c5aa89ef05921a241b9cbbd1772175c31583130c8e2eb423f84890bc610345d74369837e2cea1abc1bf05722cea1a6ca1b079626a21a4c05528390cfe08987ce85370af45cc41bf974206fc19c821b16aa14c4299835706920cfc1a685db1e960a6a1a6c34d17610a6e16085eb05350d365db86c917050cfe05f85610aa619048b582bd037e0d5c1a4851704362d54a3682c1045e0ce419f834d09162e9c5d586c916fd0d364f782250b520d345dd8bb317562dd42fa913f08822af413e836b0fa10d363648372867f2bec58086c915e506fe117833904362d5405f85610a2e14d42a98527067e1774259834d058251b41ab8349267e06fc1c382bd13de09fc2438aff15562be4557862b06d21452243c48716de2dfc1b58b48890f122c4b0851b0b52065c55e4387817e177457e8ba90a362eda1a6c0bf0aa60cfc2b085dd096608bc19c834d05164cfc1558b9915ea2e745c985d5062600bc24588330f96058c28d8407161a25545cf85a7085e06c45b58b7b2682180c8cf434d817e0cfc2ee822f06720d321b4c11d0e7245521a6cb99156a2bd45ce8b93057a047401385d509160c4c41988350e861d3c066800502c601d219fc5e504362d542ed82c50c3a0a6e121800b280108be10d8b5504a208bc12d825d05360d34162833e869b08bc1298b3a853708bc12e825304b60da4574829b163e2ab49768b290a362cdc1a68b2286d308bc12f825d04b6086c5aa80bf070e0da457a8b7b172e0d442ee874d173d0da61608349267e2e0219fd2cd070d08be1178b50862718ac2458646845f094419c821b16aa08bc1b486950e920b84301833b1f320cfc133826916c20c845548abb0146044c189877d0efe1d443ce84b501de3ebc185433f8c060cec7cc82e1005e2cd456b8753106a1e0c3d68b310c56121c59492ed155a09cc58f833f069a16846b38b36890f121c28ac5d50c8d0cee11085170a2a0cea3a9c113014600bc11085170a2a1d3c3a98b29090e146c0668b371f32179c31985c8890f121c2458b2b0d0a2cc23a9c7530e9e044c05182210a2e145497685e3155a1724028863301e23e6425c80cd165611fc206474986d21d2434a82510f12099c1358b810ec62c423c4c74904a22cb45828275163e1d8e1f581b107591a561b486950c062c8c1358b968e931d24135826915711d26556827716591a561b48251049e017c591826915690da612883691696086c5aa82510e921d8c55a8abd0582) (ReplayFast.packedGroup 6 0x376471c82ad1cd12d4e34685fd0d212d4609e81770bfa1a325a7ce01055a381a57bc3fd15ee00625a6ca45148e21245214b498cf600649ab4b47838e05f4a5f94aa93cf007496549e3a73e1fbc7ad923b13ce278c42489de968739fc65582af1c952d065a0825f04ba2f2a5a0cbc304ee3192132cbc718c609946414b35827e4ec43484b27828a0ba43464ad1855e32b2563cb5f16a60abc5684a7f9c4229fc56382af19512b1e7248a7f857a0ac46384a1ba4262c9c9f647ab8036003407242998f560a645638cf493ff1c043a547eb86da1fac1558cf713fe474450d8a7e93ff0cc44ff4b33a87a27ba598c32b065a3402596c9ef1b06358c595825f0ede367a595d1391b052ca67c1823f164f00fc0a04b199c560aec72c4b159b762b946e54771816a0ba4a00877105512c460a381410a1e0274009805f055219bc17d4af789fa132a578c91100c92bb60b08ff895b30fcca4383c315af273ca1d897c957b003c0108174936f143c4db4a7f95b237223d6cad70f5922ce0b48f3f210d218e72e8dcd05763a620c8c10303211eb63d68dbe8f6315b45578152822308fc7ff81108ec73e04991474b8f4e1d8c3a58d7e89cb0ecc95c84e48f5300ec07247718d1a1a2428793c08ec71e9c6b8474b855a355a272c1e128dd121e24388b31aae0ae462644879a9e4164624438783c2311a1b6cc510ec506f61d983b503c20db44de83871492218c526848712ce062c789880f1022204c7ed8fb5101a13940eb81bd018a24441f28065120913960e2854d29264b120dec1d503ae056c06281bd037224142a2808f1486425c4f84487876607841c3903f14910e1e9608173247e259a1b6c3b3038e07841da8387120a0db43b98f5b1f6a203ca2d8a45111a48e452481d7017e121c521850320fe259c048814a890f162c26984db20de291a1c3c0c5038e075c3b28f5b06db071c86990ef213229320f0c3b507661d2c24381f9040607845108771149907863d8848703f20ed41d987a90f220f9c27283871d4e0db419281e1135d1396243820303f24b041da83b30f523cec3a584e524b62af23d8c487040607e496083b507661ea479d874b0f62225457684e5923e2a0c4e98169018a13940c2910f14f23cac53f4aed876a1d2c1d9848703f21ec444a820325820f2c55ec9cf02d2466c55e4895946e0f2c4d747b1949a0f2c4de4487876a0ecc1eb89b90f6222545768af1079626f40b181fd120a031424381da95e32bb41d9817307d60f9c57881631a552bc61c78aed912a0ecc4b3489587660ed41f383eb0f521e441eb89b902e605a45768d2b1a2a34841938d3f1116225415e8c3c95db0ecc1da83eb0f521e441eb89b902e61ec45888169079625040fe88df018a2bc457b8aec96230e040b08d328f630ecc3d482250e9629344c083810f612c0e1578d0f1a320c9c6884b019602341c71e832d1c592c065808d0b064a38d2580c333064e341257fcd03057a30ca57dce2918f20af472b4af78f520fac1da83b315e20ac457d8d2f1a4630fc193888b15ed2bee3809213058d2be657c82af056e345a57ccc35056230fa57bcd1918820ac49098d46935326a4646824695e736dc62d4af19a22343c61a832711163462576c7a9076a0ecc621810f238a01148f780e3232e179400980af250e330404c811717ad22563d483e7076a1c041c392231a7a0c9475247a98f521d2c1d98a4d112a1ea41d9838f12ce4b040fc8a491fce26f2572c2ad056237ea570c2ad057231ea559cab31b951d8e3b18ae1057e48aa570cc53056a31aa56ec2b51d212b6e32b80e295af4dd456b48958f520ed41d9889514412b6662e82af1b712b5e6d982b11bbd2b1e3d582b119f9120656b8ad9158d0dce24083731a012b6656c82bb16e60c8c5c24ad996b60c8c5ab4ad7a6922b5c59982bd16312b5e19182bf16e52b560b98cf6957f1b8c8769478957b40ec0ed80c511d91ea61da83d70dda1ea41e489b914664e540fc89ae8f5305a41d98abd02e64b0410187a8957b0fac68d89b31a021c0415d8d488ee326f448281c70ee12aee1d981728c0f181c90e826e95732ae455d8d110652397255dc32f0646343a55ccdbf25e233d255bc01b001a0372559ce2b05663222558ce91057e3222458c8b11cc12abe0058d24955b02bc7d34aab864e2c6a554cc5f1b960abc6dd489587d60ed45c58de31ce62e3415688951c7e1c1437e92a282df06ac01e816e8fa30af45ac429985320ab43e8426384c636fa517c2bd1bbd286e198833319ea2bac61892a3055e33ca4ffc32f1a320ae415d82ad1882351c7ce8d0a93674c0c4d98331066634024d9cd33066a378a4d4c5af0b6243b415448b19ba222c415d82ad1d4a3e7471844a38bca128a4aac0e3193d225676482bb1bc5222e2f791c4911309fc3b7487f807e08fa41ac319062e16f400d82a8900315442ae87068fa31eb41978d03056a345a3d6d3731c3d1eae6848d03057633ca209c04708251ea639a90871e863f2448d4735818a4b9a399d2ab05760ae465e47318b5a3f1233ec351257d160e2b98fca8a2b3a0c6f9851506620cbc77a8f9b1a8115a696285590b2d0de61d08911013d04461018087037100be4d286ed140215a40e38f13101e3d6c87783c31026404440688111f6a41440e18a05206227e40c291111112222c81d81d7005e))) (q (q (ReplayFast.packedGroup 6 0x2b443c88e391c020dac717499195a239324b2c09d047235b44add33f07ea03dc0a5493d8c06018a218cb4905e90a7e71f8e7319ba3844187829f0f3509b649e826d16c2095473982531c21095612a8430927b378c6e5827304b62fb4424cb611b5908e604683d704720fd413089b8906309b46f18dcb04e62fb2136c26d1816099c601426d84da46fa385ce45055a39da11cc08d04c208e222ec60316c2018c0a442619c9a507c740423987ae24444f789b916562d84a1e41bf87fa0ffc2648018813b0234342809d027a04ec1fa80f7037e36d459941bf813a04f41fa81310d06023414182f681ef0a249a6409d8d0a1c24287808d14fe02741fa80f70512465207bc3f523d624445b789ef0c062caa04ec685011a29fc6b6408d837e078411c80f707ae26e404681770d122dfc62c408d811a08e40df80f70d6e425495b868c811b06fc0f091eb0c1a03dc1eb89b904721c2435382090e16027435b8c59267e2c9c28784fd170a02342db8b6f04c20e3c4cb899d10922642130ce69192a0af475b41bf847203dc0df845d076647f41cf87090d6a1dc45ac868d0d12143c130445da57206fe60e80f7013a0fd41d981be83270ecc0c94239813a03dc35b864b08ba08e460e8b1105520ecc073800b27ce20d456a81928473117407b864b0ca21c2c04e822103c208240fe83ef07863e74154800b003605c417382df04724e9412184e50d0a0a2c8d0445da5720e7c1d98f9d01ee2c441eb89b90ca25004005845c8e170ff41ff801909fa459234fc0af1f3a51e43864547a7fa273a272c68f027e0a5211ccad7149106fe56c8193837a289a04ec193013a0ecc07b883503c206fc35b8173047213941f982e50a8e286c4168689276205022a3c3b315aa06f434f44e5813a0ecc95c423985ce13941f94193813a07843808b7909a60ecc0df817315e24e2c0c9409d81ee0f5c04e87090472151c287870b0d1247ac9128b6f07ea26e409e8c59170a1afa385c23916d9151e07b83d70d1a0ba495b8145028e2cd45b84239813a1c2435a91fd0d4e06fc07b86b716b21a34269850f047109869e082a916b6004c0058b8a8473162c4088f4312f2414c4bb41938b16203c7ad8b731281027604e85550aa615440df858701ee1adc3288b110dfe07f4a0080130016006c05a819302e209845be8243122208e41b08547063e20c429f85b9213610b2130c835048e347c4b3409d84c21c347ce809c8d3f0dcc4ad409d84c21c3458881fd01ee1944385822107ae3d94a0080130016006c00f80b9032614a404e850f09fa1a1409f869f127a090c96f89b8927b0934149829506a24fb204ec0f71eca1c34a0080b90a522c440fe80130036064c05a801f00161c2c11083d72342447404e8093250a1a7e325865108c650b42168517048e2e0434f409d8e1a1944121809d127a118c28b8b810ad924f633a861b0d1d098607b82210dc61b94a3c80130016006c00f80af12ca118c13086852262187404e91a084c3259458880f7044251e4371865116b2007c23186f90ad6495400d831f015e002c37286e1037e1a3c269813f127a0fa416f829504c226ec2268dcf129924f693f824d0486162c4078f5b127a2dce8698980927b4b7c49e496581ee51e4057801f0ad6495437286e30dc206fc38489650d120b9c5b94965811a31644b28fe712792e2e1f883f5028e0504173850f013a0a3434447a9815e1ea235bc5090cae3d9434692b70d6d023638485ef0442172430e808d04852e162de86b5011a48825bfc70916fe1ad45b6d2b916d92dfe38485ef16b12c461f883f501ee192c7ce82a9016a051c287891116fd18e62438b2c89cb244431c82e9256a0aa40058b10837f03dc272864b037e0ecc0f08f9f2802004c00580b527da05040a3850f0d0a0274488940d07e506fe07b84e50ca20f5c7ce9401001602d40df8b85028e26e4488845c970b06fc07b84e52802002c009850f170a244404e4b8589ca1a040df80f7280202d40058f9d0c9619440a083e924fe2df413d824296fb0f5c4dc8f9d25bd06fe27280f72802002c7ce865107de0fd416f81bf0d0a04fc130829513de117612192de837f139407b83ef05ce0fd4a00801b002602e492a8193016a007c0058f9d1eca192c9c5858707ae051488e868f267e06fc2ff869902e20d9c5be41bfa67e192c110845d013a06fc30e842d1372151c9a1853e88bb4cfc898845d089e145c29f8b81a68626e25bfc2a91f3a0fa4009800b016a02740a04b7d87ae4ae41fa82a91f3a26e400593ed25bd2de634682e9256a051a5b9c3d707de0fc496e8b7198b226e2272d27309ca1c22578c1e101ee00d416f8af1290d2dbe488862696db0b9c1f74b5b815e0aa24efc17d20c64e7c1be87ef07de3d6ca7d40f7876a196485d925501ee0ed44ef83c307e24ae41da86590e1247f435a8351245a04f45ac868c93bf03dc1be83b50cb21c243538911075647f435a835113622d64346868909a6144428784fd0c1a481c4ef4b5984422d22367c60d16921a2207bc3b50cb20fbc1fa820903fa0b9c346813d0a12143c27e83b50cb21c241f782e70d1248b4306868d09a60f0c35380f713be162c40888131e86203428e86cf13c70e644bb49df93be278c4ce8849132d277e50b89912662277a07bc3b50c1a196438486a704622d341c180f696af) (ReplayFast.packedGroup 6 0x183435380d905560f5c08782510462189413f869d02e60a7c05b867b169902de1ab8ea2813b00e41da808d243e196438482db01aa4dec4889462807300e41d981e1183a027405b874f0c0a356c6c2869d1f261eb66d1833519e11d3e1d98a208c0b078495481e106fa356c1948a3323ee25721c3c74f1bc60cac76542b3870e18141598aa88c0b2aa419582ad190d0e1e554832b18f20ae41958e28816f00e404e808d070e02dc01c81bd013a0ecc302847d0f5a195c802891119ed1eb601c83b30c0a11f405b81bd013a02346fc8d1d064e24443d64605807202740f0808d13fd02de01c81bd013a0ecc04686050e021a7468e80b707560a663d683250531181601c83b302e600e40de809d07660234302847d075633da3e4cdf91662347223ec47d063118161b687050dfa0eac3f545a99b6238d419a8d0488fb0c5c371801b001a420407240b7957600e204ec03903c20ecc04683d7021e3cec3c8809d016e536c3b7823f253e2ca47ff803f0d120bbc59681bd04cb099423e8afb0c0a16a470e832d1a0518165a08c6a84cb2be4302888905622f1c6318c81190609943e4488999760cb46474605855e0adc731832d1d1d02de48880b688fb11f471180330b52389c7128bf71bfe1754220870a8b530af472a8e03134e2fea23ecc7718ea2f1463087c918e502de01c83b31e7602740f0808d07e602dc01f8049029651940a0847d0d0a0bac14a447d83c218146788da1189e2f8c6c48d9b0916065c4b040b780720ecc79d9231013a0784046810f048e4fb42f286890d2202dc677813503c211f430285a91b3d18160f094d48b53331c7bb8d6288fb07846c140b782820bbc812409d80720ecc0f080451f06471490985e50d121a4409d891107e60bb48124039813a02dc01c80450b5247f4121839f07ea04f409c847c8b534fb4910870888fb1a443479213073e4d4c96440658c7a0e7c90940398072019404e80b708fa463c44489530d1e16a4302881692a704f46a74889811a00e40328daf013a02dc23e863f1b6a194432092db017e463c2d48be71112134c28784fd027a04c48b383f507e233246e1837d078617442208ceb12a522260328039013a02dc23e863f0b522f9c0468db50ca2190496d80bf231e1a3c4448d4f041219ec20a84691426285c90b8a148b5304e46a7427184be156a032c08d013a463c05b847d0c7e4b6c6da8651007209c41eb810f0b522fa413b89a71b52019409e8d5280cb1a3c176841521d201946f2846912c9269e13b87a50f8916a696d83d7021e04e409d812d07e21a3c66582ed1b524b442ad4271885e459c6f3843d088237a409d8be88073023404e80b708fa18fc6da865125b6463c13882ad007210bc8b38e43087a1104722813b17f100e604e80b708fa18fc13882ad011a4b6c6da80390a1e1a3c2d48b4f05da0fc409c841508d116a613585d3021e44844128f81262233440968bf900561c2a01cc09d011a02dc23e863f25b609c413582ad0ba636d4328918f021e459c72180390b521a3c4d38b4f0e1644845fc8825025a3e049888cd0934f0bb487480651c82259650c83cb134d16a609e8d6a84e3027404680b708fa18fc96d85d31b6a194432080bf231e043c13885a917fe00ac4b284d30a1e13f409e916707ea0fc41be83c31cea11043858953942a254c509846d030212443ed905106f52596046809d016e11f431f85a917fe00ac96d82710ba636d4328918f021e1a3c444870b169e1816302824f12b7002400980e4911310bc221844122ce3a12385c0530bee49822d4c08d25b609c46da8651231e04e409d812d07e21a3c1768b4f1aca174c66a870b19d610bc21e91671ce909c612c82710b522d3a31fc9ef0c7e2224746825904e2382c2d4c5a918052226135826904a6308c2d48e188c7f37dc6e5827704be2fb46d685a9827204ec1f882ed0d1d156e3d2931088fb0274488847c89cb1eac18d447d87ea13941f740b7811a02dc913809d08f91396148829705da4caa23ec3d713720fd448889ef1ab6367c1358d82816f02341eb80b714fe26e404e80b70c7e1a242f784e5048e00fc1f8823985e2050205bc239281602748c7863f0bde1394123800b007e192c05b86ff0df2003404681fd03a216a205bc55b08fa13f434780b7028916a62f783d713721afc28b8ac70ad9139631f85ef0472087404e808d07ae0e7c96486b507ea26e453f864b0b522d2427245a98b524fea31fc239013a463c384863f009a46e479d850f0126270c1cf91d7028918fe384863f280e0d3c1fa808d07ae26744dc463f8472244404683d707ea26e42f9cb4313224ecc73a45a987fa0ffc00c84fd24350fa61ff8af6847335bc8fe8243007e00247b5809d011a0f5c0878239049e17cc1f48e810c7e0abc7238bf90b52390a31fcbc91946329c2d4c4410ba209dc30c8f8f06190fa61eb89b921ee0fc211cc09d1ade47f4121803f1ed60f5c11c89ef13723da46cf4239811a043c4c88c891cea2ffc7038e79016311042d4409d811a027411c933f12b6259405880f707d2051453f8997266902c6444809d0472256c10e91eb011a286c9a68045025e4de430e827f0ec23f5c07280b10c7e1c2433f82f68c7f08743b0942d0d6a192c5a4863e94372594046899d93223a024cbc27f1279222611c896523d6023444491c51d02)) (q (ReplayFast.packedGroup 6 0x6a40db915b26d245c203dc0b70cb200e400a94c9074a080c819929f00f604440bb8cbf1d2a37f49938f0282ef005405b865902ee00e4a6483a5040640cc960808d06fa02744f786b1031b289c5128a2309c23a6a0bbc111016e196401c801529920e941019033253e4b7a0a1cdef1cfe0ae46554111816e196401c801529920e941019033253e3e740a1407b816e00e410190330ca248940888039040640cc0468015299202dc32c8651074a4a7c9c586810cf6068c1d2820307e2515c1738147029218fc03d81a9036e2c9421690430a7d044605b86f90dfe196401c801529920e941019033253e192c328809d0d1e13f400c811104423e7415480bb0b92004c05c8517049e4d142b641118d1e00e400a94c9016e19641d2820320664a7c0888063049e01ec0a0814384c218fa088c2f7026204d4a1440b780720054a64820307e21c2405b86910d1213f408881770aa2154c0c681af028608e20d7c71d03471a64363418d802a1c2401c82032066532493683f1016e1a241d29415031a18fc173921e831b0aac5ad8db482ef00e41019033002a0fc4a6480b70d2213f408886890e120e9438693e50ac6157437186c705e2050c0a09415016e1a2401c8203002a0fc434884fd0e1a532408893e505e2158c2ae86e30d8e050c0a082e7074a36d490f863e828706dc8da41118cea1a2205bc0150e1200e4a6483a50406023481991eb244a189a04ec039002a53241d2808d0a12463c32b8b53016d00560468039002a14248c7865716a6027432b83a5016d02761da8015231e195c01c82030a122d4c346808d07e6050c05b4015802a0ed40468039040640cc376809d02ee04440c6874b155a121a0c9c19303720aec7b9419386460c9c95741118072080c0bb83f3013a00541da903309460444344814385da050a0c6c20307e606541eb810f031a09440478143052e188c42c81931bea37ec6e58bed0baa0c3c016879f0f3a1d0c40d80751e4201446dd82e51999064e0c9830f0f3e1e0410a8c1f03e23bf20c9ce911806175c0f886450f0a3a4c39c82e31e4238aa0c6c20307e60f0c4f78831010e01ec0d181af291206340c98e8316ca0954303824e83270634418826704a609ac7088b611d8906364188de31b9609d412d88491bed05de00a83b50072080c81983e5074a06b48748fff02ee27bca428a21112a306428a82691be505de01c8203002a0ed41d28fff035a02740bb8fa7015e1d2a0bbc1410ee20db204ec015076a00e410190330c96039ca038aaf05523e9c7c9809d037a0acc3a9409d8072080c00a83b520662abc7d3809d035a052c34283e521d20e94a0389ef04da4eea04ec64b076a039c01c808d040640cc00a940702b64b0404e81771f26055a0bbc3b5032628948848a2282af0e1c74e8dd706623ab204ec039040640cc00a83b5280e192c55782a91f4e311a00ac09d0cae023432583b501ce00e406a820320664a7c00a8f9f08fa055c4f7817704ca063467b4157876a03541019033253e06f42c280d5253e080c2d48157055a343c19a8e6482af4a7c6a84015813a192c32b83b501ce00e404680d5040640cc94f92c1002a06f40ab8cf707ca43a40f980d5040652146238771028e13f42c288b117de0d320f9c3b5007203541019033013a4a7c00a81bd0c96195c0738157044e0a640f98ae916360cb459b4299963a2bac1968b3883e700541da803901aa080c819809d253e062632586fd0e0a1d246234157802a02741da803901aa080c819929f106a311a00ac09d0e0a1bf41da803901aa080c819929f0c96195c073808d13de05dc13289b303e60f948e883190d420c5c2dc8015003606240ab824f102e2c5c0db853f236a444c26293b684cb0ed432b9431144a3bec51141f380720ed404e80d5040640cc94f8373031b0f9487494850319027601c80d5076a080c81982990d12027495a844d05c618e20dccc551b7a0af46e9409d85321a2404e8509007203541da8203206606e41f281f30262256c99b82f283e700e41019033076a027414c868903720f9487484fd01aa0f5c08781f302820bbc14f81bd06da3cec95f879104c907ce0d48087036e04d411f81f306da28840c691d106321a7435085b9100246d20dcc0d5040604441f981b905da04ec1b68796853300e41019033076a03543b7809d0d0602340bb81bd08ba0a6417c848119ee0f949e0877124fe2d840a0448185f205dc0de820320660ed406a876f0df61c0c2f08605277e12049e087488c0b0f949e086270c0649fa17cc0d527823e7a14cc039040640cc1da80d50ede02340bb845d037a0274341836d1a3a04c414c83e505f1117641a869d08fa0db20bbc20320660ed406a876f02ee0f9487494851442063418c83578b6235ca0c6c895285d027601c80d5076a023410190330d222d4c5bc876f0c4e16c42f0818d07ca43a422e8319013a0a7e4f78e1704db521444a418da0660ed43b78177063206f414c8d1c82ef09b44f740d584060e948c040b78ae6189c7a385e124e9023601c820324ce023406c90330a1e49ec8e286b70cae463c312845d0e962cb204ec7c90379023601c8203031a26da01cc039076a023490f821d0cb20b6c06a8709013a04f45a8812f0d1a0fa405b88650cde50b205bc039076a023490f865905b60274384812f01aa05dc5f9813d0d1a) (q (ReplayFast.packedGroup 6 0xe4e0da8007072626f20cdc1b5000e1c4c4a093bd0335001e0bd90b702f63ca41cc850d02f63f5437685971fda1a9c9b583c9122a22b4003459782f63f544bb450d82f63f541c98a42800f0c0400343998a1a05ec79485970732058c1cd8fed0d4e4dac07192bd195a310c1a58c9e873305ec7ea88df12f20e6406384e30b8613e44bd841908da1f4c79a87db0fbe1f8c3f286150fe61f0c8948445289d170e77c918d1969165e286817b1e5215c42f686570a0a408c900881d076e14bc2cb8fed03361a9c1e190810ace15ac2f184ab03ea011c50a459782f61bb41e488df0b8625ea286c17b1e520e4c2868597080624144b38163073619aa286c17b1e520e4c40e850d120a259c523806f02c60e6c9e684dd0e75170e18084dd1d15165e1c98a448a1b18340bd86570a0a1a42218c1630d8d06d60da817b0a2240dc29690db036a05ec79489d2836b05ec0da8431216e23b40bd81b50ae210c485b854307262864440903709a61b842b8857f1fc23f542c890db2046506c4e489cd21be272c9b0840329c21c1a218c17b0dc20f5c85f91aa836b06d40bd90b713a506d648f817b0dda06d41e483011182001c4c041b5872629340bd8fd526d61a9c48f898102c60e6c9cf87f90e7e240a0bdd031036a05ec4e842f987120f1c41c900d1fa21eec3de87bf0a9a1b7c36e816702be41447ed8fb5101a1c640eb86cd0da217d406086af2026148c0c3939a82f705ec0da82f9147610c40da82f90fd62472218ca771072170c80642f9836a05ec475897e853f093421841b5a8ce05ea0bfc6ab0d6d05ee818829f02fe05ec51c8543127623cc2c89023031607ec49a8597036a24c48b7855909a611b4496945f03da03a489484470fce01ac7a1940502ed0a7e818817f13a20a7c50e81ff07a603f4917429f82fe05ec48e417fa06205fa0e9c65b05f2036414f417f82f618fc0bf8a39217a23b20bfc63f297205ec46f894107a607fc07e81d3273a14340bf463f82f6286c48f87eb13a505fe1c489e3248d05ee818817b02fe274485e897f07360f4c8e690bf0a5a155c8118181208a518431f417f82f6288c2a1817f20461aac78c88451092272a0bfc6ab02fd288ea5c8a231281289613384aa94471aac85f86d529de1bc20bdca8502f628720bfc543031607ec6d18d91219a1af20bdc6ab13a6150c0fd91ad14f221244228f18800f0e6c0b1908907c605ec0bf87bd0f7e41e47da8f4320223ea435781db223206842208006943b2a1450dd4b913010e4e1c991428c0b18142cb49039206260250cc597137919ae03784e3229606820cdc8390302066a2fcc5f90cd511ee0df847a8fd307dc3f447eb83ee1faa50bc5cd165d285609791968b670ff42d946098056182232ec48b0cb916fe0968c0085930b242df4a13805a36aa4ffc2092471270e2e98da6936f011c6a641e58af607924d3c6e123fd25961c78fb292b71354902495397a22f7408b8a2c8b87031c2e1492f8cb61a22481d25714e1233e2a6945091633c6c4e848998d863fba3c8c3d32725170e2a690ae8b6716cc2e18790912b0f4c33c80fd0c7121de3b08c3890b3430c52e4853818a32b2424cfb51f9a3edc82e4831818e3c3c786482383ee240a265c04d08d10bce2658018843f087c11082f2903b195c79685050ade200623983e4888f135422347eb8a861faa113c06721ae089a092c8cf024915762b7855c8fd7144486385948113006404447e98746023c8ba4723a8121c8a360c5590ad64cb21afc6c106bd1f269ca8a4a8f2f031c356479196920ffc8f480188ee3032c49742bf857e312a258c18b02b605ac0d584b0870b0e1441146ad8d5a076a3a7c6a724e91cb605f945888431cb440e818708421ff23a4c2df051d1c8e2018ed68963075408181c503d911d625784b1081211d2117c56f045d1b0684f835c89db13b436040d381a6036c88191868e3b084c6c846d3843e087414746c79f72483a35bd20d0a411a8620c84d50fca43e233ac52d0a7a21da325c41909aa407a1eccecf07b23aea322c16d0da518fe81c8fbf223118e639287230a7a3e1a303c223001e008410e817106c518162ac81ec8c0300bc50e45a981fe214a2c2c507215515a632a86230d21157628290908aa311fc9794515840643d227ed28d05ad13967c8868c898b0f342b44481991230b408d8cb488fb0024a56445d9f9a3ed4919442d879a0fba209c0c5189d0fa6a7a902287cb1a4425584130961074e07e81d2870f0f341f6434d814e423218cc3b529290be6284865b00ce4bb434842b38ec23f5a14fcb2705b10a661da83f084db142486442678c9a4e8a132c0db27b90956180944484731404a1042279ede26c20f9c50124f506ee06890b8836f32b48d3908e835f03140ed41a983fe3f8c28885590b3614bc44c41a38ffa1fa20c6cf27225505de2a181fb031606ea088cccb066a330a05bc31b1a3d0276111821d1a3d02360a4803b028d01f61f4807d029101ee6888e71065a397201cc7ab253900560d180390406005405b807b0d0a04440a58f9d29920e9404686510c4e1964819929f013a0df4960826113de05dc90a818c834700e410180b700f61a14088814b002a53241d2808d0ca2189c2dc8659013a40cc27241778ca24892088c07b00720054a6483a5011a02dc32886270c0216e486e82032066) (ReplayFast.packedGroup 6 0x45bca7182551212243448580cb12b50e6e1cd90c312e10e6e0b986bd07c10d8e1b192c1073624fc0de82f887370d8c960857102e605a41cd90e7055653440718c4287374b0411481e124010d8e1b1920b05560efc15585150736038c42943df809645421b1c3df06c61af40b9916f07c225c44b6896b2236115e8568ddc87c305a43588d4a87bf080449f938f12950d8e9008201127e479c4a5417b849a070c1ef836302f615c40e3800707c2270422b43e18556038c1f083b9195905ee0ee81c706c6001c0bd8a3908af419c4b443c182aa4a721b1c363297a0aac1e0845701c60f8465644938eda301a22bca3d06c7001c1b1896887bf070c092854307be115c86743e1800e0f8222bc00703f608144df873511dd0f7e155800707824f2c35e83df1b1d0f8606280cb12450f7e00381fb137e4e3c4ed43c585560ee217ec64309250956155810f018a4a4a126c4391499070e126825505fa0f141ef81c7144e070c1e443c5a4b228a217ec24d04aa47c41f0824d04aa0bf4a3983c514bd0f8612682550632001c52083df82c20f8212ac25507be28ca1f1c4571d750f7e1ef8255049a12c49fe83e3076a115a258ca4907c60ed41c18eba87c74ff454183e320ae2a0222bd26b1d9d0f8e42c8a5a87c3071c1ee90470eca422a1efc255000e295417ed25d0499095612682550dda0f2417e92c112ce0ed4960822887bb0f2c94442fd824a150c86781250a860c6417e820507b7001c48942fd838e001c811930b14c5095612a82fd04990e6e35e85151bda3bb217ed0c324b6292a12ac24d04aa10e44b9820714be1af4920425584aa001c52b90c314b1095618c82fd04a90d8e003898b05fb0f2c82b424d849a0bf41b183db073629220cdc19b1c290e6e12682fd06c60f6c1cd8a3287b71bb41e483c5876a0c560ca8314873706541da822886c70d8c1c2c00714810d8e17e824d052e001c1b18a2a86eb0dd447c807312410dd6037806d140d0d8e1258f29063205840038913220a001c3ad875d1fb63ed484581db0e2a031c3318a630cbe14143464319800e29aa17ec2fd04990c560b981631a750c060b1879685fb10e489a8a4a849b093417e8301062a273c0fc831914650c5612682fd052d0c06126897d05fb1bb41e482fd258242dc12542fd824a0ed44a082f984023642126c24d15062a048f38a48852f001c533424d849a0a5c262843913790a5e14b897f23ce259a14bc43912e509560038a68849b001c9e583c48497001c4e34125800e25d2045d3b1182d001e8188125000e273c092824d21aa001c125808a849b0494045800729722a02125c8eb1505066e1298df0824b022c1cd8181108d022e045819b024a3c4c40c87c3071242641ee408b824a3c4c4078f5b011622c409283890b19066e1c4808b024a3c4c40c87c3277a0f720a7c40d13a1049e048936e824b40c400389cf0117022c1ba808b03360e2409382ab024a165c0a780fd03ee062c7ef83a3011e1fa446586d3028214ac0da80e50b5200620a7c125024e208c0e68303078603f40fb818b1fbe001c45d88b71402415417e83db0f7e428c406909714d9049e0928597029e0e24093414f86060f0c00383d7113622740da814f274228d2093c0071046073418183c301fa07dc0c58fdf117622dc0da90551402050406c93a114ea2a041db90a50d8229b435393e2824b165c1908007123622d445c82f88117066c045824b024a4354126924b1e26204c40681271e31093678988190f860952092cf1310223ed43d78125049a0a5c48f81f7104618449d3429791fe3ccc181424d923e293485a8f1c824b3c4c40c87570f8620447da818b0f060c04a2883df09be139c1f181c507860df40fa80e9021604942a28aa28497066c22b824b000e492c48d424b8116115c86a8389060214341f141b59046073407e81f703163f7c3f488cb0a56167a045c19b070a06d486a81b507c2492c7898813101a3c6404581278d562472045c88307a63c4c409880d07121b443068f190d4e006440c875710223ed40c594f1185228d445e8a7d1406137c11883a305220a5c126824b00d6022c258883f024e040c1b182e1017e0c5483b43e19e26204c40688111e863c6484386ab149506d67898813101a20447a18a37097a421c52683b7036a247c4118ffd0d8106d625e8f1310223d0c8438a4d076e3c4c409880d03163c6446288c30d4e06d40ad816d02d60f848c381c50ad620f42c18a7887c33c4c409880d07121b4430683b710321f0c1e183e1140a08c41d1940d243d06d67898813101a3c6435381b529e2281225ec4bd0d562a1225ecf1329da204a1c2c4570336492c003891b21aa001c519819b0a1a001c4418a7b15020e241c283e3140219e425e8a7518521aac4248844897b0e24003865b047229b426e841918521aac42188450fca3ed47e686f10a9a15240eb8113097918fe32d86868b2f0e240039143149114360038a810f7e20341c48c2888af001c5414125818a04940ed4399818a1dc21c9c231186d06d61d192708337066c78988190f8620e481881b5128243544c041b583363c4c409880d1e321aac4bf419b800e25f20bdc50508ad001e81881b5000e05ec7ea89c9036a001c0cd854302f6408c51c903709f20e4c269838911da272c4e680c708061f4c8d780710d4e26949b583a312a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167208cc1191ced000e0018e14821b045c984402d8ece3c4a001ce811dd2000c77286910d1217dc12f802d021a038465682bd13de0b6c174833f19c9038602b80e0821b3a0412f8ee9000e37c415d89ef05ae0ba4672808b9ef20d02016ce8100063b9412f8ee90b9a17dc3488c1701160434087943f0a123dc476b8425005904360018ee50d2217dc740825f0116305c02984d31dd217345d18007021a32b408e8027057a23f4385830f08761e7c2c58743101e227c03a410d9d023b9412f8ee90b9a17dc348810d085e140430c882d10163934a0787de821b01147408ee504be3ba42e685f7021a33948cb86e105560b0c23f87bc821b097c2d186d28117305c77485cd1d02001c6f882bb005618244f790fb0f0a0b7408b880b19ca18646a2842480073a04774800701161adc0018c1708a217f434184551dc23b5c242830919ca0f1c7748e810d6e1a0c77085fd08aa3b5c36087d3276200fc10e89ef27ea06941d083f507de3d3408682da834b113c3418ee11dd217f422a8ed7090a2e945d08007141a223c47c8a0909be0acc6c88a0b26aa069433b8eed0d3217fa360c9ef1dd237c416e8747085e4eb2228cee91d021adc4f780070d1a3bac22d8fa319ca1b049d6803f05b9000e35b89ef00a619a477586831dc2048c187879f0f361e043a18f6d03e237c43e9842f08a201dc656800305862cfc72646b785560af415d8cad269a37c2045ce8104a6097412d808b1be2305c75d834f007e17945858d3b1dda1adc5a984550a363b5a35bcba51742116c31386b719fe536490e402d805a1c2a40ecf790f890436055805b275a4bcc0f48f31021920662ac915c9013155c7c4480582d225a23f5c55923151f8e3bf8d9085670acc7eb85730b6237542b38a248fbf18b48a2453f8a7e3b4c2218c0c8a7f10f421f8c10803f004400f41b384fa09ec3f141198232335200fc01f0b56037a0d2c1b3034a14fa3d1c7df0f451fa688181f48fcf18b42e687228fc74d4c1f747df8246047465247d38bfa179431347cf999633641948cc28c5718ac607811b17a51f2e351831e89db13b429592c28f87011402684b28b3f07ec2cf47bf80622b3a3d1cbc9024230823b8cb9f1726146c57a46699ef22a1a32ec2bb1dc5116602f803b02761162315c123022e337a2fac12f07e9168e23f849d1b8a3b5a228c42f0f961d0c32e8e0f1dae114477044378bea305c23f84a71dae10942e884370b45101e5b08c1687b31dc496f43c78266364204bc5bf19c9015e7748ee508fe127402b87bf0b9a3a0423f80971c2a097c2fb87bb1c9a0b0c1e3828713dd0f1e16182e707b1025e02f827d266d015e76b8ee91dca3a045d18eeb012e38543df825f042e17d431583f70b9a450450b8433105e1ce47c08809100a1e8c12486690dba0c1c1e380571eb1025e09d803f1dd23a0402f827d0136025c21784070f7f0aac5fe940e880f17348a08a1704ea20cc75d87cb035a101a360c05b0d811ef672687bb8c5a47ec8a2430982361f3c1848f850b39000612982bb0bae2cbc41788331f021e0498a800117a91ee61738ece8eaf017c14287568f5f2cbc5438a170baa38547728ed70c0609fc2288f4687b33a041ec83ef14551e0e24e8ed70baa11fc597882f10663e047b687cb150e168c70a8ee504fe4d341618e4d1b4a265c672477f8362084a3b8cf9d04c11db62288f708ebb0bbc672466b8ba617dc8908825104e3e043bf824900023c1a2fcd31d00063c1a261cc171dae109401685d1213a20ac98d4407880e00dc69d44b784a200ec5d08ba5027649bc72684b71dca097c13a8e151d76017c22cd4d901361164a0844b78c5a04ec22d87570a264eb402f8683096e339470a8eeb1b4a1ee42fc40e19d0200ec774813b08a63b5c2ea926f1c9a503c261842f08b603847728ce51b4a33ac3ca8f6d1c2a20a43cd805f1b224c6c183917f1dd60bb41ec44c382763ba428984b709863394a20828b0eae1a0c02f866a8eaf00ec09d93328e8f12145f840799ee201e476b802d0e8e284a070cee91dca173402280ab026203841618e4d0c5a1c8c70a873b85de1a22391c5f70c32202c8a246e182624a2a369c0450b4e49bc72646c785d23baa360c1350135130e01f805b09860a2c04d46b7827e3642343c5e922cd01e6221843f1dca01e476b413d827a3642335ceeb1c2a18ac73745fb9e763b5a02cc5fb00b2092231bc64320c918461e986790c71181617486888b531094772459f831618122cbd123020219ec41085550a5642ca2c6c8e1130601c44a8408b84be094c12e8ee5011637c22bac38f07c5151606280cb1261143636b94f2898b15d4a0044bd81ea276a0ecd0610ff21fcc39e885b03b2153481644b18a860e6a1f0c6ab14d10e6e0c5886086c7001c47780c713ad0c566bd8c4b0572354a15fcd8d057e354a0e1c03b0c6e03720bdc161062a05ea0b0c1c3055605841b181bd077105860bd816107350dfe12e8dac86c70f840e1416182c206540b98363032a0dfa1f0c2ab077d0e6e1e281c284ab0ae4517424d855606f41df42298b62531a0bdc17b087229220bdc24d03860aac0bd82550ae24b0411481bd073625b40658cad01c6349c391896a873708a40de85ec84534b040b9822902d20d8e0f08cf084ab0d8c1cd925d2416145410383e104aa243a1f0c2070a86) (ReplayFast.packedGroup 6 0x46728117034a3b940d98eeb0d1e130c24d830d0f3e1e043a1826b1be200ac4e1909d195a0a0e217868684d7126c8bc41b399ca3a0408b81b3034b0944000867f034a3baa0c7ce81000239340c792ff0c7a32b210bce8104ee001c17082eb061a0fbc3cf827b0f0237c4130860883673a047728277000e0b8c0d982611be220dc304421580ea0a0c17583ee834b09fc14183ef05be063e74080071c9a098498940759c2a305c00380011d0209740c78ee500ea3bac3478a870cd23e04155879b061a04746568d91086e425203ace15182e3a040c78ee50bee0974029800700021a0477081230ab6339403a81a4831f097400380010cfe1a14775818f1dc106967c5824880eb0ba41308075132101de0008e0f00ee32b4015863d1be1065e1558c17195a4b7ca418f6b0849063e091830e82a3042c289413d85d60fc2070c53f01c1001600284e109ae2a22072cab703a1038676c8c0f08823b4204bc0e1012e039208fc007119904660c786a4821b0ff41ff82f281c3038461540ef84420b9494a40e599aa045473b40e198fe046c652401380263f6204bc1210226337a045c2d10156454a03cc7bf16b901d690991cf0c79015661d8ca30a3632aa011c7a317fe31fc08f8e76800b2a2c26a8a968003000400282e30046000402a827f0d110156000800505c6000401180051dd23a0477580070d121a3417086b716c2339460b811706161e7c3ce872f10361ebc23f882d0eda3df2011c00500020b8c7748e81004609446f882bb000e00043448285182e3e540f840239be23ba474082bb000a000401189ef05ba3ba474085d705760b8c00380548047008c6f8405788b6438202ac6890d1a0b844db875719ca3b5c60b81170905008e02a8e80800b0004002802304a2015c13e827b182e0fbc03a82eb19c9015e0118251000a3ba47268007000237c415a85d71d02016402b8eea80b30c1c3cf879b0f023db42fc405780ae0a0417683ee80af094460b80750eb9008ea078e8100b2001472680071dd2000403c82db00ae0b6c74086890d1a008c3ab8ebb07de305c175827300ea339203cce811dd218b40038f6b1dae175403c82ef19ca369439587991eda32b439c879b0c8e0c2c23f810f01c501e67b58ed71dd21a249a6872b195901667748e4d000237c415a8e8105ae27bc02ac26904d60162002c00100aa0944002827f04fa305c03a873b19c9015672680071dd200040028e81281e28ac16d805500af0bbc6728da51eda1e6c183830b022e046c60b8ee10d06015c25b4055800a001ca078a2b05b6393400080551d76008e77582db281e3a047748ba517421a2434686030bca116460b932f0f06008c23e4059880e3b9202aceeb008a3a0477480010d121a343ab8c1704e61e0c2d3813d251e3392002c0071c9a3ba46f882b505ae28aa001c62b02322ffa000c00304a23ba470a800700023a040028079195a0af402a8ee50116339402c83c7034901567748e81195a094402a8ce500b20a247a640599dd23a0465682bd000e22bc6f84055857a085c0038ba304a2015408980a31f1a1e7c3cd87810e5e1d0c3a88feb262e01640778df10b4a071c0c2828b0512305c75d802718360dac394819702a21cda03cce81000e3854774825100f23b9404b8ce501c20394184812d021903967728e1504a237c41498291025a00ec1d2866b085e4562070c2511c2a3a04772809719ca0aac15d85bf1be2305c14a8bdb073e17ea04bc0070ab6022c08b811b0556305c5fe8ee080f33ba47408251042a339403c8df10876305c1468f4c80f30c2414485f4800b3a040038ee900060944726940f0c5a00146568f7b272d0016a078e4d1d02001c70a8ee9000609440028ee50bee173403c808b0f76305c2a88ce4800b001416b8e151d02503c0008007000609441458289182e0fbc03a866919ca0bc47754005a81e3a040038e15000609440028ee500f2022c04b8c16800b503c7268e811c2a3ba4001862d000e094418382150f3e1e6c3ce8ce50f021cbc7b6881b0b7e02ac1508c17000a07c41248df10b3a011423f80e48003001c70a8ee900023b9474080e1195a0af43148a2b19ca181416d41a58c523394003810d86de305a070c0010006094408681a501c21a420d2c10d00023b947748e81000e385400182511be20a4415d808b19ca04b43f1410d80023b9474080071c2a000c1288c17052601e4184810f0ab6181467240799d02001ca07881c80eb3a040038ee91c9a503c316810c8003001c774800304a23a040008cad057a28ac16e828b182e047403a879f060901d60038e811c2a3ba40008cad057a000c1288a2b05ba0a2c60b86691dd6009c08e805305b61d0c03a81950d06364459382128003000c70a80010516305c7748e81042a3394128862500f20c2417481310d1901e60298e81000e3ba4a078669060e3bac3cf879d0d061cbc40d8ee10492048c0d2807880033ba470a8e81042a339400382511be20aec51582d70876305c979847f05d20004775443b8576001c1b7c6690d8d08560038251042a37c41458289182e3aec2d381171c9a0c343cf872f150e3bac1b787b8842b001c15d85d7060e1e7c3ce87810e5e206c9828215262e305c76b859d08fe4b921e3c2871e990cfe67082b119a10c3e3d28a86861302bc16191ee8567100c49041a588fe)) (q (ReplayFast.packedGroup 6 0x58c3568a6e814701440d080b30dae001c0bf902d02c621743fb80c9040a0bb492180a28193001c4c28ddd130651f407840b380a2001c51c898b035203d2028c02b123e06840158051122e02cc36b817f0fe21aac816815b02c60df47de885d0fee414c46f8543040e0e6c8b78196816700ac48e4051800e00ac0d0892b1246001c49486d710e621c40bf902d0fe21aac028816310aa21741be83c311c23f6c3fb80b3227a414c13b86631242071c2798807124900ae2c381610342043c064802b0762038c1d082250d56081c9608337018e039c44b842f07bd0cde08780e3040e0cdc2098a3e866f0e843558207050b529c7de4225805603242c38161040e043c0d083b1074d0326015810f03420a141aa86ed07660ed42b881e121fa05cc07183c9198a134c0de80c9044a421c45987f50a961f844f1848e844b06f4358839702ca0cdc62082250e024ee21aac285018e00ac08781a10b0e05ec1d880e306b20d5435580e7146d0d562c3817b0762268c1aa83c886b30684087802b0b0e05ec1d880e3050a031c1eb83c70056161c0bd83b1079225fc1aac1a1021e0ec4071816318860d641aa834b197e317c64f8c890d920ab43998cb918f6177c8e443c78dae1aac378885d0fee377407389b9112d039e0d080c901cd0a160158587050a068453b913512f10e9e0718413079100ae01583188543294492e89d683a7161c0bd402b83a600ac00381a1216e298ca6f89c6805706840e98007074e298c06383bd021e29a49b3802b0542271a015c1a10b3e07ec01592f3189d0e9e2c3816081cf190c65f8cbd27e6039a0e9c00712ea001c0e9824b02c61e5c7ea8a608497001c0d08a6283a7001c89a8a68834710642be81850345068651e81d3034248e4104812483a7074c0d085850a5a48e40ff8209000e092c81e83c3279e271a125c163000e48e410481ff04964c9442041d3834248e41048f2d0a0e074a1c0c00715310dbe00389da83a70ef40338f6f03a50c3e2a686f4861b4ef499242f1949e06041c08fdc83430684134c67b09d906ce50a9188834306cc0d088de8367068400c82f103660dbc0b982690dda0c32134c30f25721af44b893e104d205a4698436f85e206cc00c83b3061906ce2c3816105e206841d983b1061625fc35581b3129226842498962836725fc35583d71e5a480428289b9036613744a080ed180e1d9439e83a708ee217ca19430b840248020d0c2f103424024185836f21d20f0c9e788ec86df0bc40d0830b20123cb489a8935125a23cc2bc8419038e05f43ff907e86170c2c376830f876a0f2439a81bc8617480400c830a861b4804185c3eb07ce15bc79690230a0a14b418541a185e2161c0d08285876605820d0c1a1123206841788f2d24020f5c2c38201061a01bc14280c513720ec40b0428582c6076c142876902fa1fcc83a89e883430bc40d0920104020c3c49d947311e90c3e0b1817f123906860d082f0861b161c18741a187ae3cb42c392010a0a058c187830d00de137420081a10ed2076c05f80c5095e196c4dc41a182c6185480887f308920684364939e861f05840b183d7076226e406281db0ed21fcc83a8a6e86171c8439285670dce029c33883e5042e099a178c2f10ade3cb432b850510020bc4282856f1e5a001c4ba865702c60c2c3fc873d03b602fc5308a65095e1004489830d883201bc26e90268617195c88c939f08021d3a178c2f12402408c94b820a85e3001c1788a68860b457c892406180c23d4a179c8f313c227944f480c9081d0bc69b3902d10ba1fdc83a897485db40b442e885b0fee2034830815b09620df461442a1838e0a84355944305d7244c0638a628543071c2be86ab0de2510c42e80bf0aba11ac2a7428582c63fec0ed428383020a0a0c7c6ab031d0a0e83f81631ff504de09b892884ef001c477426b800e2482134c38f070625c210bc5b50b8a1ae43034215838e271a0d9c8e3132a124c4a241a5882e12ea039c0731781065e9fb88f083234f2c35e81731a61063e9bf907482ef49a40c8413d82fa071c4c44137a18624aa015c1fb005503d67e391f113b503c68618942814703d425e89d513ae1b5c22b902c80ef0e34329407582c6076202cc39d018a2d1a028d3a1125100ae2a18177069645d2000c075182e001c0008e81034a00ac13482771be23b9431e86030cfe1a146568eeb1dc2008c0288ce505c239344c8862f0f264bea028c5eb000e014405184b901e21d543a887ed0f360c2c06584e9085e189a015c1a51d0201d460b8007000200ac67282ef1dd601dc087811d024632b477084a10c7a038c3428df105560b2c77285d300b2393203bc13d05de3bac49e868f026e0b8447e84d30b1620443ee8fb51d02000472692ff195a075c250863d01c6152c86088fa805706947408c17000e000408b81b31dd6063c186879f0f361e043a1875100ee3b942619385042a37c40158609213a0a0c0cb4215858a3daa03bc0510002177c3428ee1097201dc078842f087e028c76b8cad094e459a0d9c11700a2001c00086810cfe3b84772844300ee1d143d0830c834b3a0460b8007000209440d281b31dd60854087811d024632b477084a11a8a038c3428ed705560b2c1688ee50ba2393402c8df0842b01d40d28c17042a085c77241b3834a0bbc03a41a584a23a0403a8c17000e) (ReplayFast.packedGroup 6 0x29aa078c0f11359049e1e58f2481e30e7c1e694d68183345c743851b1d1d012e86c834b20b500b601680170182012c0788007153903c6060804b005a0dbc80180c1009600b453440c1800e00b4060801714cd03060168a69024e220c1e98303031615dc01680f11e26203c40888130fca3ed47a18fcd101a229445483db14ca0f8428e9061205a1bdc2ea803702b6057c2a685490db21b6c82e81d701824284365842113f220cc54a8a1727222982093c02d014744d44ba404b800e00b44e381271e26204c40688111f6a203c7ad804b0aee07040168017038e07540c290ef02b60f0c10b86d50ff61c8420b852d0145085e016812703e70f8479b40a38cea00bc84b909301462982025c02d0382005c02589c6838300b40938f13101e20447ad8fb5138e244c0c281c72222470c82e80e914ca13045314127802e00b453340f1805a51c2051c60d024d012e0ee9184805b00b402580a3076207044d740a38742028c07841919b12360c61782751b3d03c60e383b103223c4c40788111eb63ed40eb8901257a061487791c3078603c451841918762005c519404b832200b41d0804b0146070448e88bf117a27440628185038e075c3b28fb51eb620448e1881f14fa11e4537404b8096064601683a10322028c00b81c111da273c0efcf13034220442a69474834333e47894191805a0e84051801701ce071c48d8c07030a1d947ad90ef03be470c1e180e90cf225bc53d40a384064e02016c02d12fe00b405180e786d24232016c02d226a039c8f2819123e5065e3d38da08323071492a89d081cf005c44a91f513d50326080916c805b0ec4016847f01c6032448083d7018e26e462740c9819200b44bf80e70145032601680c9123a005c48d80e79e26117440840c9819603240c88f0c81930324025c017150100b61d8802d12ba0ec40169135146900b601688df005a25e4051804b1e2620447da8c0722c22502025c0a3002e0fac1f3820d01e200640738f13101e20443f28fb528a225dc4bd854b29524e44074804a8147005c4be402d805a44d448e402d805a028a0c8c8111f6a052e0b181da805b03140b1802c81e319dc189837681cf07cc10b93928147005c0518a80816701bc14140a3818a01d2025c6630c7100ae64f8e73057a3b2200bc02b002e029c84680170096028c0158a39032a068405980e702d2421c3fc873d24ba0d8c0ed40b3800e0a82051d0b70775012e0d0802b002e001c0518a2b049605cc02880a7000e0ea48ce81910ae23f5432c87070d4e468c696840305e2260a00bc01705da028c00b83b1079200ac80481a10d5602cc07882070742225c025923681e3001c4dc8897135e065c4ae40b3a01226d43c3833712c1005e01580b3000e028c51583b70342052c0ca824b06b228e40e38591002e0894544892501e23772112c007234a244a00bc02b0166001c0518a2b076e06840a58a39002d052e003814b12ea071c2c88019000e4f3c09e819720be0f0c1ce88d5151a4e4c507850b0ad1052e0e380071526417c4c240b3800e02cc11289c68167001c4ba824b000e271c0b18007014628ac1db802b0b2202cc2888fe303fe40bca3e85570a5a1c7c33182b320ea1fe439f838f030225940ce860d00d61a44169814a8567001c1c08893151902ce00380a314560edc00381a107c202ca051c02b0146029c84680a30789039e2c8800701ce25a451c890681470acc1d9833b0056068417682f3061e0cdc2c883a7019625fc355835511ce263c27180a286ab256c8d288e2861f0bcc80480cb0b220cdc4a4894b12b62512179d1f5201216440b182f321ce144410485570b3614b438f866306aa190c35590750ff21fcc39e885b061e4a6a1aac9e911262782179c195019601d417942ed87660bb48b742b385560ef40158fd506aa0cec0658591000e0e5c0ee81c72356150c51c903709a6075c3b587e114ca46941598f34872f001c1cb90b7138d0e5e86a894286b3164400383811316469451c892886ab0cec1558007005606541de8fd523563ca448980070602298219dc355067600ac0d08359072e0e6c1d3d0e70aae42321cdc33711c90e5e19d835506b20e5c0e386ab005616440d08c071f761d940ad8f5b12f229cc1d092f702f2470a1cbc355005640240d08337128d0d66015900903421aac3c389ca86ab0cec37694708677092c0d083b3005640244f2833723ea266219bc2071ded0bce4a588f313c201bc17942fd8e023a4200bc1dd002d0bb682285570056142c2a085910032081c1f583e7042e1c849c985390c42357200bd0450aae142c01585910032423433c83bd1fde1b14361801709c90bae6cd848b1b410a1620184d51b31089685e802a835342342ab9044832f071c21840f58d421f6a078cf3d20b9039e003833b14a502ce9cf87f90e7a058c00382eb03b5028e06582fc80a3001c0b188048057161c0bd8051076e1bb41e483b30056068405180b3019615c469389c1000e039c4c184031e5214442e1859709aa261a073c0cb02c6001c3568a608167001c53140a387660f6a028c58702f6068402880a301660ec45428a791472260451b80c98c86063a059c31901470144051820901661fc4355837d050902ce0d080510146161c0bd83b114720f24a82851121ce155453b80cb0166264c20185c309aa448c4cf40b38196))) (q (q (ReplayFast.packedGroup 6 0x45a438784090dca1b8c8988b490d15034e020815f000e29842738f13102618544088f430fba043c45488a500ae421c52080d3249e298c22580c70dde442420189f90d4e056c0b383a306ce03c419d80e3088a45e464c40d382be001c53080411e2620443ee8a6501a6539c53140d382be001c02b80411e2620447a19087148222ac409861514c2299484289f90746229c38981f3101e3f6c025810f115222940c585730cae03ac29086a70e1e1d7c06986d502da05aca0b871681d73c4c407904d0306139c409880d1fb6043c2bb815b02ce034c35386cb2412183c30983710e2e1c647f286dd01d60492069c57300961c3c1a5833b24e2159c3718f6f063e2adc259404182be001c45387130082057c00384391481010602581f302be015c0c5800711560f6c0fb87d914c206d407f81ed0ab215942b5804114c61bbc35380d2836b29944558a6125d206d4409895f13f107ce0af800714d24d9c0f9428391264d943254265a6c61b2a0ebc04b04c9061e27e82dc82f31a54740415f80ae057c0bc81871e2620444098f43101a421c1be81f90d9a1a9ca4783cd01a60a641268a20830f05e41be815f1e2620444098f43101a421c6148a4a82f3539402b4177a54e36120afc2b300ad02361e6817680eb3acc13a8e7680af015c04680750b0e084c1bb83a91b11023681f808c82a3098434f92de824b19948098187083e1ff2046c057069a260403a815123ce3c4c1c1897f101e20444098fdb1f6a1f7440691930da21a9c306808d07861c5c1f182ed0daa0ed484092bc811b260446f808d0a96153438a86630d121a3c32086570cb2134c95e849112f102362c3945103ae257405f83b529221964916800116161c2203ac05700ea0e149cc812480eb057c9cc805702be3c4c409901110223d0c40781fd0aee0f3407e8891249a02340bc850f00ea290a0afc1fd02a20f3407e8891011a143c284816912ee44244bc415180ae259a078d10908061384377841b083a057c24786a90d5e11ba02bd03f000e015c4ba40d38ab2406202bc04b00ae0e7c21640578096161c07883cd05e606dc02b842d06be19649b590bb0d6a0d4c1a8833d245a487c8788221054a034c5a4944d285a1a34301913102a20bea02bc05705ea06dc14142f580ae25fa0dbc04b29ed03c60258007077a03c4025858705ea0d7c74081b700020ae499e8df085eb03c402b804b0506256417a88e8877b26e4a4a4283923a0a0c50143bba0d23aea0dbc1b700010bd617f8e8080af012c2c383cd05e603948b0908d25c219e47fb86110dce1ba425a86c500c60bd493f8f91248a1a3402b800081cb039478988111e8641d2072d507130102b605680e484b3096433543b98096269a1dbc04b25b10ece02593a48763012c388439b802e3aea1cbc04b13750dde1c4919c811704c4045424d809609320b0c04b02c10da62e6931a85f3005c17c4367809650d2113c017044d0d9600b83f486c7012c9644361809622321afc04b23f90d7600b85ec86b3005c61c435580960d921a5c04b06c10cee0258366866f012c1ae431380960efa187c04b07710c0e02583ba85e7171c2d942f1809640aa150c0171fe509b60258f828477012c5c8421787f2148a0e7d1d908e9073602585ba805b00b48be41c5802e21da0d9c04b06bd068601690708333012c9ad4129805a45da086c02d26b1040e2f08b6e81f7012c11d836700860b5206ad22728023162046c10d011a03ca020c47309e203ec25f81cf039a0104012404b809600b41d982168097001c0254081831614b429c864502060204a5d40cb86e24132025c02d07660edc515804b138e071c06581a107b5032e025802d0766271c0e383b71456035401683b3019629aa06ad0c514ca13ac6c38a628197012c7f389c6809700b41d983b71456012c1ed80c501aa062c789881110263ed440681d703b607142a5854d02b6032c53188310806146c5308a95214227e2065c02d07660f6c0a5802d0cae15cc1d98f13101e3f6c3f2818b076e1c5c38a83c30cc643ac0fa80e9019629942778f2b08e62a7c27a80470365032e01683b3076e28ac26f94a90252298417f8a9513f1012e01683b301aa0edc515804b14c23c4c4088fb50fba066453180cb28b613842019148833322ac453826c8297435453540d5805a0ecc4ba8f1310223ed41db8a2b01aa0f6c062814a81ab00b41d989751e2620447da83b71456035453180cb0295035601683b312ea3c4c4088f431f6a195c150407582c644643fd8435033100b603a80171502035403a802d1509035600380d51fce01d44e840d580ea29a415980d485db203c4088fdb1f6a52c438b40d5a07e0352141d1dd0b1229dc26f924f14f903564bf807581aa005c0168a8300ea035410b41df8cb6036428487ea80eb01d406a801703bd01d606a828300ea0ace1d094e480eb0ec400b897d253201d2141c0d5050600b400b89cf27fa4e820efd0c3139d070600388d081ab001c0169507038229ac01681df2a0e274c1598a37038e3c4c0d087591026247c4068f5501aa29c484b8a0485a7001c4ee42b3aa0e00b489a898083bf001ca83802d0566247c0e081df146d0ace0039507005a07040788a6a8543058c88c81db08021cb2141c3b101e1092e3998ab1255508965598ae11551085e00b829683ab001c55041c18762) (ReplayFast.packedGroup 6 0x2924040865906be4dac35386b50d9e1b2a064c02f1271018e008937b007b032407380d30462012c0318011260e043401e834703661fe439f900b12fd032600880d301f6018c06440fb840e4e0a069c0fb01a6018c0088a4b02be005c1fa820113a1057e00b818507de0f0c8db87752022476c4bf40fb81a60044103836481a7018c21c802d14b5018e0738063002e00441f7815f27060804103816b021a00f4353926301a500f6118874d01f600f43a4410d84620ecc08681cd00360034a06833882bf018c2c3817b0322018a083c08527e1018e017806302be041c89a897c82bf00bc0c5806c820f012c00881f9070d039e0838a03020e05a407382070402005c0c1894f07864f3c4d240e782d2041c073913502bd039e08380e68323005c0b5415f83f2057c4ab418b80221e241a64107820e012c0c3810700960d320c1c01107dd041e083838b00223aea083c10702d605a4100820701a625fa083c10702be2a04083815f02d207e44be839d20f9041e017816b139e0e340c293fd1d02041c8db416b80224f520b4c1690022060c0c8802f02d6062a0c8c1830022039c1e883f2831705841f64183802206420b5c3cd01cd05a60088364820f1dd440687b506f6097c8494073a142213c877401192220042031c02f069a05ea008c0730022018c104801706fa14544a7950524720fc44fd89fd10a20f344d2410393ca14dc4f040738022018c08180150742082400b837d074e27fc8b783f10786041c0b1818120fa29bc0398a76820f05ac4bf410380c60eac28a801080c7004400a806281cf00bc300406380c603260178a8080c7018c00880c9036e018c0c340c9805e01b64e790c31505018e0178a0100220d3402583cf07e200040648e810266006410f93930b5a08f45a5819a80232444031806d0022039c960894f03020df49ec90b081cf018c0c1806d80c6161c008837d140601b483e80e7129d01b60088063201226940e3806d032a040a036c94f0742432c4f84063802200bc4888a008023094403183b500da062c32c83591faa041c1ae835f26d61b8c1bc816906a200440e2944d0c0604920c5c06d00c60df49b586a7247a00bc1d0897c830f00bc0bd4183a5820eaa036c06300da05ec1da86590e121a9c40a8f1282db01040bd414b9fce23b2036d38b00c705b40a5806303060e8448e897f150a01b40c682f913a1060e031814b03a505b6031814b03a60e841be82f920fa034e069894082d7413c4c0414b80c6005c12883cf07e2081c081c1030755041e00e800f043a08849ff80df0cb60b5a081c017079e16440d4908d0cf24f6c00c86e7096a4a5429686c51f2208f4811868905ba061c0818043001a1f2c1aa4063805e018c0bd8a8107420df483e897c80c70d341d083cf00960944846867907e247342b586e7096a083429e86c503ea0bcc3c8810700c63e4411e812521c60b72092c14b024a095c1bf4169a8c6061a0a7cc27183e146c5ec414b824a2fb41298bf4824b300c12b8dca81d716c418d40e7874205ea072c43913e9034e861898080af0af473b402f9e26015c016938b005e20447a1880f210e411c5264057805e3c4c4088f430082421c4de402f80ae3c4c4078f5b005a043c02085872716034c1e188d90082274c7898813101a20447da880f1fb61c64017866326d61964353826481a7012c1f780e507e100be0208717119e26ba016c041005a0c840b49395292e3f0a016c02d1e26203c7ad802f21a60d34526402f81d600b6069804b0742039c0168fe727aa2a12016c0e701a60e84025805727aa3c4c4088fb5180e071c409880d101e3d6c02085870aee4d7ca5986ab222e056c869818521421ff4365802f086600b453840e78082274406983a100960104a8393d513a5034e07380571e2604944b3805701ce3c4c092897f00ae3c4c0698813101a071c2c38041021e08347f48c2907860df4a5740d3824a25fc4088f431f6a301c0694125902640444088fb5101e3d6c0e3816302fa447ca4d94aa81cf010478988111e86039c83089d081cf01040b1894081cb0e841064081844608740d9405780ae0d3402b8125038e3c4c40788131eb62034040886f10da039448e93d10771039602581c70d5643bc85083c325c223da040c04b01fe00547898813202202041be80e712fe453c8534057824a039402b8125002a1f240928057038e432c7f38a4c80af049402b80e59fce247a02bc01500ae012c0e380e50742080c9e883ec824b0104476801513a204949c789bc824b010400a89d100961aac401894101ff0e84a6440f180963642075c041029e26f2069d07512b902060e391cb1fd1015e7f38a848083015c003815f0082052a02bc04102be015c0038a6b1106057c0038a6901a63c4c409880d081a29041f0804114d622ac4538057031603ac33c83d31e3e07d42b590a10e4e02044fc40eb82be001c4898a6509be3c4c409880d10223d0c40787e500ae03a40788a61295215248e940d382be001c0208a6b2496015a020c0d302be001c0208f2f14c901060af800700823c4c4088f43210e290402580d3102620343ee880f114e1c4c0f988ab1152229402b857709be03c435386af0d5203ac5318fad080a146c41e854d039607248868667024903c636590f32412428428e860d02b60df44fc840122e503ae32b85010ae6)) (q (ReplayFast.packedGroup 6 0x87e155866083f30aac15441f385ba029a0e6c2d9014d072e11a80a6837f195405341bd85aa029a0c4c2ab062503ce155830e81c7160c05340d98cbe029a060c57b0302403c81040ad81b2029a01ec009002200f42f7824300164d2c05380ad28022672056c009002200f42f7824300164d2c99e819128f21c342b88000807b00447b58009014e02b42f5863d0486002c024803c815b0024384403da80217ca004c04b03c2030400a800903c2012c00880a701e600f45838b051aa202b40c48486815b07845828b070022029c0de8035015a038c1b08ce91ab21c0437d94030e9503ce00880a7106a0c5c55b8c46807b078400880a7037a03cc6bb832b065236046768701007903ce00880a7037a00240f082b9084e078400880a7007a1bf438280e3188e2b1456192a281c7078401e86fd0022029c01a80ad05e23e7458484a8807b004401e80a681830044053929f25761134a6a408d81ae03ca01ac011002a038a004c03503c203040048011009600740468043008e4aec380821e806b078406080090022012c95d81be8013012c00e80111f3e02bc04689ad0b6e451c004824f0069030600880a7037a012c0fc8f6b253e090411f8741257e11342d8800d063607cc06081cd0396222419682af15f507e60f081f90022029c2438011079a13120fcc1e103f101569da8055057a34dc76a851b1dcd0bb676d8de9057639da0aecd8d1aa60aec6bd4105838e05f42bd838f07960f7482388670f6e3fe436f86dd108605743fe86cd0da2173c10b40198032041216dc0192711023600c808c81df006407742d780321fa20e2c01903890b2e00c94ba837700640dd42678032099a15ac01927250ace00c8f90853300642314265803250b212bc0190761095600c93d6819f00640674203803218d2079c01901e505ae00c87608207006482540ff8032401a072c0190b91009600c8024805b082460e808901ca03fc488802d12b2287c1be801125d626b44d540ff81ca022401689ff01fe26644888209002e00b41f892431326040c4a581850a4a267c27d8d690b361554295921a820700444d640ff93fe0394044837d0412005c0b183f124860f0c92983cd02050396044837d005a004405380e513fe03fc0b18637133503fe1be907a81cb0394044402d840600b41d28015002205aa072c37d0fe100b612a83a10a2a005407f802d01c9095600a801106265322116cdeb0cba39e20f5c01116b503fe0f5804b01fd087e116821e84a7004496f80a683d70374128801103d611340c141eb84a2080c1f88011014e09840f582e5214907ae00880a704c24b7c0578f9d05520b9c0f540dd802a037211ec00713ad08361068b1f170e0cac5b3420d841a2aac59b420d86460cc45ba41f9802208320dacb01036a07e2116c011014e09e41568dfd1bea146c6804223997e32cc28d8c42843f396c686851b1ca1083662380a6836b0ccc19681b483f32c0c16341f383e62bec093851b15fd07ce15882b71c0907465e782bd180507260e481d11d320cb476341dd809626a20e8c1c906660c9475441cd9cc6323c1578e3283972be468441c99a8e348c1938d2e838306e473182b9191d06fe3a580a6836f00441b680a683271bcc0c9886304aa32741958c56836b4acc72e41b39bfe0af463041279c4631ca08fc659014d0076003801d023e3d14450411f803a08741118127023e005c55e81b51a3d0276110821d27fe489c053402185ae36d4053401d813a06cc00880a7037a088410e8225220e279c0db801d1b9638ac19582b505fa3a5200ec221043a4a8400b821d0042007457282ad0dfa126459d8b3d116e15b402081d0836f088410e82231bae38dc1568e668367027406ec01106250276110821d0022029c6da80dd0366171435d809c836b17142da86be813b2af404e41b38366037600a80dc8367004405385c1044208742da80dd1b6a19844ff802f1145037600880a704420874007801d01ba489a0d4c55724f1067e00c822123d9066e7398e3f05623b220c1d29f047e01140c84169876e0e5c9808242803f00444ce80a6803305a400f801907fe066c0cf8183000e235c46486ab0dde4ea4463419f8336070200fc00702d20bcc00f888702d2066e01788ba82d3006427c8168803f4e2c003801907f60ffc1fe85ab033e08b4464801f033647e4463419b800e21ca0c8ca7f05b6029a0c5c3d5061a35f20c1c01909de05a633d81be82830b2c7a7412f825e02ac8a391ef06a90206040814081e3109c6ad40a781e205a40bd80f1014e001c8468a2a82d3001c0178a2a81e303c40038a2b005e28ca078c00702d203c20b5c31307e905a6a3d8a2a82bf001c5484127800e2282086c011002a2b6a07dcd5b1b060ab46ba40e7926632aa01ec487007a1d2a069c2b71c5501b662c8fa51b6900f60579146802300f400a8011005e2a0401e801101a600bc0c581b700d9034e017818b02f5004601e8011011308241b2408182020222031c18521de0e3480b403d807a0ed400880e707de0f0c03182010102034c4a0803d076a15d2073c063010200f41da8011085a0832069c081007a4e2c01e83b50022034c1f783c30aea00f41ac86d5024e2602069c1dd041a018a040c063007a4b040fc802f139e00bc03181f9007a4e2c9608547038e43bc3ba880d0ee63d0c96080110872) (ReplayFast.packedGroup 6 0x193c82289a101662a8a039c3cb00c64404434877921a5018e02c856f06ba018c55389e90702193c060899f00de0632031c35d014603041b780a30182043c02c835d0346075486b820b030a0d740d180ed08fe0f2c82387b71fa6078c42187650fde153436e86df0ef621ac38c8667000e234c7a480c303ca105c1358a0f00e60e3403186af0f9a085c0a6851e84d702547e041a3800e2a32060c0590ade0d743279045154a27848f88992814701641ae8419014227b4051894b02c60302051c56f06ba193c1b740a181da13740d1407183220bf4913405987d20164811852d0a0a15bc7fb812a80d301a4012405986ba15bc811852d0a86439c7f180070146262c4ed80a1279d014607c856f06ba005c02889ff2402411410081730d7a46a404f805904d6058c46e894d12d61aac0388c1484d71aac69c4059938a27dc4b88059121d01461ae8050838b005c0b98cfa80a31af40b980072796014207cc011075e005c07c833906ba3cb4003826a81f3141400b8f7f04de08d4257941502e600441d780f9038909be7bf83e305aa12ba135c0f90d7a027c9e5822f181109661f282cd0b5e4d72119c017075a01dc5ab422f86ea16320e9c2e70d1507167588eb90a3634a20d3cb2317320aec5ae4051875e03e40288d30831717ac96f412b8b2604ac2cc4129846607ca036c4f90cf601b41ac410998262ffc15d8be880db04241c38101016a0de400b8c5900da5314023885682130a8c1c3810b05c2040433d84f90442069c084826f08521874339860b0aaa14b415985948213042c0d3838705c20b9408081090cf608842d885b9038a074c11780110b220c3427c831f258e062c6ca8d611aaa04a4135942305263f3c6cb94d304b210f46c9426b8c4a0a344258be11b26048c21f826a82530a3c14881290c4a44da18fc01104160f7c1c983a3035604a2117c5b1046a0e5411742b3802230dc105426f85660394311868a834f19ec27c81a70d1906fe18f8354834f074c008838702160b8417281010cf613e42bf811f046a06fc7ce826f09e60d5c86e86271eba10a433983b70aaa15841d681a7240509be0088591061a13e400b83b504de0ffc40b81b11abd0ffe0038a09194223e2137c01104de3abc1c489f8876b00441d6826f0ca6376c64b8ebf1cd63af44e181211f41074e2c881d2870f02d433d84f90d1a0dce1bc82a886bf091c187840486b3133c266852b23bd00ae015832b870602b20e8cc93064a310a0d9c7c50f1e202c2fb85d129b900ae0d9804b072e0d7c01f8359005609ec14481d11d220dcc025839706be00fc1ac81b3005609ec14481d106a63a341958e8886e7012c1cb835f007e0d640d9802b04f60a2460181d186e60744612437380960d4c1b98cbd023a386c78080b11df90dce15e8cb919660af41b3cbdb18d10cae5ed8e0a860b31ec1588cbc8607313c6d082bd1b0500ae0258397036600aa16bcacd0fa22e0a0d9c7010311049e15881b3024e31d45ed8bc4856f0a1c1da42838082249a0fec01703f900e6824803884db09b4198832316ed09b659c83271639093e5c4832b1641018667b8321155d016e02d83050131016e02d8060849b1034056417782ee3622106c6a30dd507f60d5821283db0dcc05641df835e02b20ddd1d1041906be3d68d5a8353004408f830282930044181414780960e1a068c163273e3cf40d740ad815a034208cc46d091a190414140d180960e12056c24d0021019e57d8e8f056e321a02ec50901fa017411a80ad028a034402e8235015a019c7bf804b0322093c07e850900ba02b41b382350096064420381df043a0b9c16b40d185161a4203ec57305a2090c13681a927a5017607e8509043a03440fe8119028e052402e807c81a3010400394e914cd01f628480fd080e087403e81ed05a20ffc40c405d80ba06ea03ec509028e034403e4407808a00fc0a244058bca1a2a03ec11900f90ffe2f5824304690ff66498c43065a32fa1fdc147267605121fccf130d66509a155c2ab0cf90f961558b5a83bb0aac0ee4169855605a2114c2ab045104be155812e83070aac0c143e385564aea06ac2ab01a901b6155806c814f4a0405342db85b6029a0ebc1d7014d0f7e43d80a68023004405343dd8556458a0a8c2ab02a1077e0ef80a683870aac0e143db85561ea21e8c2ab26790f26155934a878f0aac93b43c58556451a1c9c393014d0efe31f80a6838b071405343bd925e029a113c227014d0ee693280a6876b0aac43f4039855600e21d9c2ab0f5503de15580f687630aac34f43ab85562afa1d2c2ab09450e5e155888a87170aac8f74387855620d21bfc2ab25450dee1558a1486f30aaca00437185562f921b6c2ab17f90d9e43e80a685670acc053436585563ffa1b0c2ab0edd019e03380a686bf0aaca6043598556536a1a9c2ab1e750d1e15591c4867b0aaca3c43399362029a18bc2ab24410c4e1ac80a6861f0aac9f642fd8556501a17dc2ab27d5033e06780a685eb0aac9e442f385564cfa178c2ab26990b7615592b085b30aac8cb42d585564a7a168c2ab1ed50b361558f64858b0b4405342338466029a123c2ab048d0b0e16680a685830b0c05340db81b6029a154c2c5014d0a9616080a685470a94053424f8546029a118c231014d0906155824084870aac121423f855608fa11ac65b014d)))) (q (q (q (ReplayFast.packedGroup 6 0x27e08680110452019403183b3037e02dc068406984c20042031c035031206a202fc33b19f6034201ec5350a621464034402d8bd601241214013802e004c1fa803d074e00b201ec2f9013e004c02f916f001e005c1f88063078600f41e780b8807b004448880170ae200f40a840b9802253141be80b9125a23cca2f89310a8a214465888e9074237b205cc6ab209e039a04fc00f0022043ca62801300be24448b78017013e0e8406886b100c6050c1b882d500a9027e009916f021e244404f800f0022531400b83f101f20b944a9405f8026003c02f8011002e02e49f980bb004207ac15f40bb84524fa205cc00f0022005c60e94c5009e433c6228571001e005c05d80c301ea1be405c85288027003c008801704125314009810500be4b7a082c209001e0044a62801301f2005c96f8011002e45e4488803d06e2015431985eb043d03e60078017009e017c027801122f224441b885f280bf004448882aa802708240078011298a005c4ce801700be08240078011298a062c00b83ef00be03d410382090022003c03680bb05ce03e4285801305be1a1414a800b298a090c96f40f98172006c0058633001e1a3c96a85df043e03e437c87cb069603441af81c481f315c4294903680bf005c1f78209001e0044a62819100be0b9c344405f801e08041048011298a005c0c8806d017601641f7809d040e15fc8bc85e505ce0f3c346858f00be025c00580b925aa090c12380550c3a099435c93f92051017e00b8059032202742bf82a70c76017c9f9805525a601240a987c1004903d6319809681d708fc120800d01d5036e25094c481a30e141a680d081ab002c9f340d1830e0e12065c183009d030e00883b100b1017e2db85bd00bd028e0bc8d7881330774152408b808a022a04bc1f90021023615887ba80df097c3914063a86245e48c6805880b71364201805b023a045c07a8f34804713e4085802280bf0a640b5870c80b7111c089840e80b331640f9404fa44e06f2011c67b06b1003e011804f1f8e016402780070046003c1ae887512520c2c02f88f280b315bc873835d000e016c011804f00b2234c02fc3cb071e2bb4082405b80b2430c0274059809e008c2b790e70af6001c1ae805913b6058c77984f703460e0420c838f0302227ca3b875b0fde0674220911880b3013c7e38022809f013c00780590ade0d7449d90e703a9013e0038023001e016400b804f002224ac113833903fe0b4c0be925914b208c4508839d2081013e0038023001e016400b804f12560c2c35589df11e9013e011838f00b215bc873805b009e0b4a02dc023002e01740b1818f03b2190405f8c58809f04f4011c04f000e008a027c00f0ade27fc32788de8047003c02c850506ba161c0118a3b11c226344c5887903fe01748d6817b0a5e1aac0bf87f11f7a056c1be83c3033207bc04687ea8047008c4a1835d13160164861898c8047003c02c835d203604dc13b400f80c60c2c51d800712ea001c00790d70a0a0d7402c8063061628ec01181a31f8e2a3a011d0d7021e005c0378d8b17be137402d83811f8e2a6a007c0cb01863cb40078063061628ec0878505002e025c160800300460c848ab804f00be046c6e08d13066a0cbc1948e7f1cd23d5c72f405f9bd234d419a832f06523b7c7598f571d3d013e66587cf0222330c1978ce31eae336a011c063061628ec79680a3021e005c282800f00060264027805f0046094406180cb012e0b0411a847f01aa036c6678ccb01a2338206dc11b1db637a4709822b0efa1e147c087390b3a4c5a06ac04f00be08d423f80171b8239ec70380d184561df43c28f810e7216741244023821e008a065c0c3046a3cb40078063061628ec0878505002e008406582310047027c011862b17fd032e02c816d00c5028e0318a3b0186005c11a81d7014603e2061cf2d001e018c51d8505002e043c04b81c3000503065aa807396ba0ac45cc400f80c60c2c51d8017001e08d40398251018210bc312823905de0ba4010823107520ddc75b8e391d6a1f9c70640c180c60c2c51d810f002e003c11a807301464564282868d0d220ba4010823122760ddc6028e6902463aca051c0db025101ce031830b14760eb403b839a80a308842db85bd0c66073a011c10f000e08ba007c10f00c6003c16c8a3b0a0a005c0118f2d22b1003e282801700e6018c0f381e9014601440078017021e002c05982670a2e19341ae8059061615fc91383c50952083434d8d1f025e0e12039c04500e502ce0c8838b00410146031835d061628ec00780c100a2005c1198045016503062dc85ad053d02ce39885b90b5a02cc1d68168816708dc91340a38146002c00b80b308163dbc06a40b3814615bc28282cd0959028e2b78505008e3e7416684aa80e700fc011406384d2018a02dc4730ade016a031c0b30146018c02c856f0a0a005c03980110c9e411477086ab0f0e124c26e899480e701cc02c831880e701cc059c0590ade02cc32782d3000e27642c3835d00c605ec442847f01821b5c816850d10aa18347ed946b0779030635586d7018a143481681d91f7a1fc442a885d10b6056c0b3837d1fb61fdc89e851d0cce19942e880cb0f9a1a4c34b8311034102ce031856f0a0a005c0598949208a3b8426e894481671aac00380d10022271a051c0590ade01cc00381c71536) (ReplayFast.packedGroup 6 0xac056807700f22be41588889195e32ec1998af3056e2f3403e8c6704ba06cc65b828906c101f613d80ea80f300ac03b804b06a602b463b8afb18660cb41998c6d15e60adc075828904f6049a03bc0ad055e0af41908e5700f234241e385b106ca01dc57983271e1238ca03bc3531c9e0adc03b8bfa80f30c841a98e4f06660cb471d8e33056e2fec075807784a20a2413d8e550366380a038c9b3015901a6885911880cb0874110802080c706240a44061807e132a00cc01908f501562d0833701a1014607f866d02061c7a026c04500f9010e755832d1a9100f60228064806f39d45ff8e791b8a381a018c0310082052a018c71302c100960189179004a012c1a982c30ac2154c0534025806217c428b8025006e010c01e86b88087010c018403d806245e42b183b8806f009402a803122f208742b085190a62149c031846700d200dc00880d90bc60b6c083808300ee2dea01bc5310a4e119c02a8031009a45e42f8821d0a2e1464299855305a200dc042827d012a00f40cf830900a2039430590ab01120182034c025006217c428b86b880c70094034835b006245e424e806280d300c42f8904280ab145c96e402580620094034828905a201342f8913b069e01540318415043a145c5a4809e80d300c402685f1004a01948bc85310a4e01a41a982d107460a1c01b8467161a13fc1094069806217c48bc821d0a2e2d241df405585820aa42ee40438c4a0b4201ecb550182105403440259e82009201bc5310a4e140ca0c402596f6009401891790ac6038c0088b9f16d60c9c068823100790096018804d22f2087428c852705a200dc060804316f62dac567849d015e0094083827f233d00de018835306960b4402691790a3214c42938415093601a45aa85db0c3e119c04a8170806301540258b5d00aa012c018834f16f600dc13a827304b62e5c5a28b61156900de03c8055006e08c4008803106b6012c003807080f3158c02a8031009600dc1ad8553023e1c3a038d355173d00f61c4838d26a900de01b803100aa012c01e802d00862b3a01ec5330a4e0154018834f007a14c422f8465009600dc0348b55068609f40388043012e176a021c29b16b900f601880490bca189412140378062012402a804b008608742988527006e03048cc80af00fe04c409d803d08ca01ce13f82f0806f00c402185310a4e00dc232845f200204ec8cc94cc806f00c4312802c806300c405c80548063015405b8351068a012c217821d0062022c5aa8079202a02a4039845b15ea2e4c56f8b99172a00dc2ea8da5090a47043ca40738152087480a8073172e2dec56f8b9904ea36947b6879b000e0c1a054c21d202a0864162863d05e609f457a8b93172e2dac56f8b45006e0fdc0a680a906920d02045c08b00a9025e340860a80630154018808b812e018a018c055016e149c298846108ca00c42f7804b043a2b3c05880c1079218c4045949e8163012c0188acf0bde087416280b08173012c5ae40b780aa012c3b8407f843a1464298852708c2117c179807e812f010c416407f80fe033a03cc05500c7012c03c4055812e44b405d803f00c60c5c18782b7016e02b402a40b785ae02e405b8ac106662b4a031c21d012e02ec01f85310a4e4ec422f80c3054a039c8c88017002244b42b285610a3214d40658083004a02f4031821b05960842073c5650ac2146403f8135017a0092065c0110426018a061c517243244b43b840bb8a4e14c423285e50a2e1afc89687710a4e14c423285e508c2087405d81a9054a02c205dc62506c102e616b8afd06662eda05bc641057a0b5c577833316c502c6341809f8c364d4204bc0430a62149c04b801107c60d1c2f284650126531204bc0450a62149c04b84650c4a40d204bd213008610bc10e85170a62149c9d8901508be04ec8cc8b55298a0b0c04b81cb04fa1afc2b185530e1e2d7404f80072795027e5d58bb70baa027a04bc5310a4e4ec422f813b00860114a6282c323322d5410e9015085e09142d68b5d16960b0c02282450b96025c56f409f95c6025e5a28b9704be33aa044c5650a6a0b9c96b83ec80e32b34565836b159101a656782af16b9018e5878b130a362b9a021c501008501861098b0c8087158429885530a4e12ac256846108be0bcc162401f823a02c2006c01100d2003404b8017073201840f0824d0a89003606e801f0022010c031801501a208a435d804f019601c45a185eb048e2444006831b0369007e02180630096007a034c0610086025c1f58c9f00d2004404480970096091c006806103c208a416780ad00860c6c0e840978022010c031899c811317ac034c063008608940084063802618cc0308043002201a40f0821f0bd6018a034c069008632b4008802f073101a63198061008602242f5806903c2094a034c633011217ac02180688113004400a821e80d30044031c18925bd018600880610312018c319801100c2087c2f58043062901860318633012e0184034800b0ca20194021825280d32444004406180c618cc04b800b00220fd402580ad05924f9c0a3806080c700440318043133901960088247073e090a031c011299a00540c440438022010ca62813907b6018c1fa806504c1010e00894c500c6010c044800080870044086804300c601942f3821f0c660982021c06500c6027c021814100d1)) (q (ReplayFast.packedGroup 6 0x23670a811b04e1022637388988107002460b407f80123a0203ec0091c2901de004807680f319e434640778ae24f92010c009008a0ba4010406f893a011c1ee4067808e0b62031c0091dd1016600492de80970024070404980122e82021c0091dc100e60048260806b002419f8cd480670024a07403180120082015c0090e11009e0048d90803f002402c401d8012057200bc071001300240088017052e3d14056400981e6037401980090096007401a8027007200441f381e1044a007c015835305fa17ac32082b5002a00c201cc039004f00246ba8035189e02b40258063004e00440cb8c47055e1c0417e80a31b460ccc678402781e600d4627804300662f8c6c1811d0352368401380091aea012423f848b22f2366a024c0a50bb1010e02180358066002401a8067009203cc03181a90dda35d45f18d5b287a36840f885d70f0a1ce4790406781e60b0a024c0350073005c0418210806b00d40f08062806b0044004804b032e484c0464033806a00cc0338079007200ec02480ad009605d40aa817680cf00e4056804900fd00e601980490012012c1619213033600cc161804b24260e5c03b80ad066601bc033804b0066484c1618397006a01240568d1b00720b72037c0ad00660b0c0259213072e01dc1998327006a35247558039a8e20554a61803880cf02b401982c30096484c1cb807706660c9c00482b11a1a019c71b4033809200cc00480ad009631ec64f807d007e4ec4644806f197206a465e862d04ea1e2c14e407d8066012464f80ad0096317c19783231886324c0aa816f189d00d602480330012012c0568011006a327c03e8c5f036e0cc41918cbf0ea61c04941407d806a004401f806e806b00440258035072e484c03e8076810b04e40cb40778012396c78282b11d2900d603b8035002101de0248077015a26cc04f815680ef1c0403140498092021403b801107d6023201ac009162a00d458c407780ee012c78a8088811b002407d4089809201dc09c812d021e0214004804b1aea356c6638d83075e0ab4140828d1ac63ddc6cf40778092029c044808500ee02b4025869d01e10226044808d014f005c3bf408d815a01dc0248085035d0226024808500ee04e40ef408580965122024c033010a012405381b1189d010e0048042810b00240258011056e089203bc1ad009601dc1d44079827207f203bc04b06fa002400883eb056e35d49ef80a2809300241438043844a0212019c009017e010c0d480330399010e05f803300120892019c03f017e01bc0a48077017e00fc03781a9009601247bf82450b9600cc0218da10c5a004403c80a50dda3d8432440438066012405f803f00de004402580170efe02e40214079800e005c063828304220baa019c0bf00964ec401f806f035201247bf8691027e360c6cd810f000e01dc01f804b00923dfc05f806f035200cc03c848b1d2e04fc6d04079814a3d7c0664077807e012c0248f7f017e01bc00893b1001238ac03b8e51006601e40448007011a04d46698f5f28a902360048017050608446ba40898012012c01f804910ca396c71580bf00de0044056810f022635d466993f503fa06c46868333008501e60d4869080ef002405f803f00de06a472c847f0912122c72984531ca101be025830f003d012605f82870656010e004804b1ce638fc15781a9039a3b249d88ec500863dfc3958ec280873b242e6862d04a209f470885f700de0234217847f1ee24f1201ac009162a2b9456e401f8012007c74880d31911005613c814f023a088a004c0090112001c0048011042a419c056400981e6005402580350012018c02180d506e5010e00a80ad0e0a1c0403b837f028e010a004c911001100d637e8062802b0024488806303c2002402583f3002a15cc01a80490176006c03c831d07561c1a03cc0ad00962abc03c40bb80c60054025833d03f249b482440498096018c2b98035256a0b7c147836d0d1900d616683530f8612cc05782f4802b018c0f083f305ca0024166804b003a005c01a8015079a0b9c0a386890d1a188c30e862502d6144c2c084d10a6202ec1d280488177018c056804b032601e438187b08173001c1c1838d13e502de24e804705f50016003800480e3007c740405f80e2017a04cc28707a100be0649387005e24da033c3432265012601580ad0092026403340b1807e0c3a018c0ad02c200c41fc893a8153198c0d240a780960eba04fc04b0781025e32b800c80130024031408b85d20fea044c0170022020a042c1a90399020e020829680ff26cc0f6804b0d3901ee02285e5048d01de056804b037501260e48049057a01fc03d4067805602b4579807700cd01e60418ab8809301e4163404384da093c5b4401f8e66007c1828cbd195a012c056802b06a632fc04480851966091c2d885e528da32e46498327193e0adc13d8367179d007e15e82af1dd23964056802b1e0a007c0248c8d0085007e15e8ee900960d4c77e802b1e0a02b41578e59048e08fc2d885e528da3c0475583271d920adc13d8c25003e386a042c0ad00920212044c0ad009608fc1b28085991a0ff2041c08325de098c0dc82bd064a4ee2041c2b90576326c19181c080ff01fc19983251cc901fe68c83271a1d019e033833315f2340a03ec6b1015901e603c8c91064a327203cc333065a322a03bc04b06a6) (ReplayFast.packedGroup 6 0x3062000c42f0001002629d852f05a20bcc22f400380fa002420a8003001201f407f81470a1e012c04f4003801201f40718021000602ac1c5809e8043002406d807c801300d4010807d002600bc01b800900e603ec01481468043008403f807d093a531201ac07d002600bc01b800900e6008403f80e3012e01bc24e80b7006a045c0734037802601fc03e8309018100be009807f01c601f405780e100f60d4c04b400980fa004c022802100fe53141c5830905b2127c785806300fa008424e808d00fe038c01a8117002611fc01b807b01ee00bc06785e50012011c08f820305ed011e1a180d4806f01f404b8036805301f4010807f0a025312010c07f01c6018c03e8003015600a41c582d9016604240238021024603e40788a1305c21f1c0928763019d00a6033842f00fa01fc07180030156018c0668c21025e0bfc15883c50172036417480f305c2032c0298a870f1a1e3c3a2880b00520da406180f70159019e03e807f01c6000c055814700ce0e2c097406780fe019c071807d000602ac091838b0211019e071800300fa019c07a407f810601f403f8025014a00f40258146811b02f4158808c8097012c91882f08107142403fc07d007a20b4019407d802e049c03e80c500fe143c0878147007a3dc407f407f9ec6051203ec0830192051c0628685028a0b84312807f00fa09740a140c981fe10bc0128f71013d031607180eb018a0322087c49b0d0a0482073c06302120ac48cc808c812f043c02594c501b61404031814705760ac404b80e682431404098814681f702f409080d2812f025c184808c812f0c2404b844101f503561b580d481cf0424096844101cd048622080f881ff03fc09841158a1e051a071c007025501b62a0814680631af407140198902006408a812119ad0066a7e8ce6801b01b400c800d0061001634582e9023500060008004827b000410a412b8002244a088c001052d0436000823c820300040af40e580020c3206fc00107c102be000823a8137000410740958002298a032c00112e9017e00088a6809f00044e3403f800229aa011c00114d100668f1800d09f2003c33d806d023600647a884230a820564868401980da19ec10e801905ee09fc0a44019801e0034036811b0cf613e410e80450032006c08080de801b008c8f1800d0cfe13e42798147001e50c4052400da3c619fc27c8555099210ac2b8806509e60d64099803f001a06ac89b400d85160a34006805e807f13e48f1867f06b2003c979806502661554264842b09e6026c01f804e801b0a3414587d70019022e777843f1de1008e00084f90b2614ac011884d025501962cd85990a563bfa027c06d009d01260728146804b012425380250ad6157c2b2855906fe049a024c049002d017600083d480931274346866f07ca00ca012c11100ba01240008353004a08ec24a404980ba02bc024405d8222027c088849b021a02bc007806500ba022c9c2828b024e051405a833c81170004045812680cb0d4c08885e909360434057800f1ede02541d18064812b189410e868f027a049c1718295012a195c007864d27f2000410994ce827b1c6c15a4111815e005a086c0af05a2043424d801e821b02bc168810d0093044412580490929043616880af013e2022057c10d094e00cc057833c821b129c086813d004b00947b7410d894e125c252856d000208ec1a9810c829702440a3411f8d361a8c1a5404b809611a40a341138bd6090c0058379024d042e000800714c903966cf8d9d087a366a03bc2a100ee179c15a4051823e19e45f58113248a022436285550216039415180508233135408c4149a7820d5c30185e501c9051e003800114c1050e003800113f104760b1876503b503fe34280a481eb033405e843f01f103ae03f811d00e1029607f8083087e010a032c001014900f604f801380fe00f4075400180260002008c01101e900260048064827b00240d34037801200da09bc0090629030600480c080070024001410980120422059c009016504d600483b0826300242d4412f80120bb2096c00904590276004809c80eb002403a412980120eea093c0091339046e00481908227002412a411180124d0a086c0091735042e00491ea809f002402741078012329a082c0091dbd040e0048ca281ff002476b40fb8012390a07cc0091ce903d60048eda81e7002476e40f1801239f2075c0091be1039e0048de681c7002469c40e180122d7a06ec0091d9903660048d3481ab002472f40d3801239e2067c0091c0d03360048e768197002470940c980122f22061c0091d6502f60048bfe8173002472240978012391a046c00917f101c60048cac80af00247724055857a018a01ec2bb00c500be0048e39056239a2008c00900ae3292006c00900a900060068001001200448ea8062800300240068011281e01c41f285af061200f41fa8139000100360048097001a190400880b9011a3e741bc92df001602d42f5830f04860d8c1e182e7079e1a3c284802f017700247408c6f1959023600480b9001a00444ce82610c7a0114250940b06f600047408ce51dca3b8413e808c81730024008867f01762674130863d008a502c13f80b8817700240088f9d25be0bcc000408d80120f5c04640b986f60bda056c0091db1029e0048d8a814b002438e40a380122c3204fc00907b1))) (q (q (ReplayFast.packedGroup 5 0x3b408584711e72006a001c021004e00a400180e9002e131c0884003804e00a400b800b004204440038185027a3f9c789883b002a203c05f8003003a009401e803a804b236c00b401d803a00dc826810a804300cc01792c68017002c0a18039004a01ac021802f004200b40d881111e26204c30a8045003613849909114808b0114238810a808b136c03a87b2808700e4005814300863c5c088404380720094019944b0ade006c9908285007f0034085403d812a037c377401d803a038a01dc11501c500e60a580e2806f13c407140338a22038a016c13f01c500ae0ff80e2805307dc0714025810e038a010c13301c500060008050803f117c0a3401d8a06051a00dc007012900660038064802f001c0274015800e00fa009c00700bd004628581468017023c07140098daa1b5c011800106250016a1d80648007051407140018006000400281350065001600b80038006038c00280090c6607e405a80ba8013049c002c657298a000e0108009008a016400285eb0022002c0014011828e00142f5809d0012049c02b86330c2e050c001813f01620264942826502510016009801f005617bc00880150a1e001403081450126090a00ac0130032007a008c013003e006c00481471ee2011c00880190029004621e80108037004c012945880270114004c01b032e006c0048013105a0072009c0030036004c00480d70276013404981970002096200dc6570012000c09d803b028200e42f5863d01260bcc01484110091002600483028017024c1e84009826e002c05180092995002e05780b10005002609b85eb013a00041bf83790df2002c00d8043010100060008573007a45e401b8021005a00240a38015087a011e081805501f100560698055020d002601b803d0002008400180150ae200b418181330236134c2ac80930122002404d81d303e900b60008573007a000c00a882d0109008601e801985e6000a00ac0010ae6531400b40018ae600f401b85710dfe000407194c50042051c071917909a6006434782f30c4a00b400a4019824e0ba400c402189ce138c0804001807a1bfc2b99179006e15c42aa804b00a6008402381470bd6049c269814505d203bc000402180a6051c2b88573007a012c2aa80370bd6049c8bc84d307a24ebc0a28001a24603f41728001004204341e58a7880a715cc01e804b22f248c4089404b807a1bfc31e8003008f0bcc1438128808b04e40014037806e011405f8016808b00dc05f86ff000601642f5804385e6026409440378ae601c4a6280030276010a008c011027e020a01ac0c700d250aa011c007004500be10280e280530a1c31e40218116) (ReplayFast.packedGroup 3 0x3fd2001c0130002000c1e98077226a008a001c013002e000c03b80070002037c7b34003800253e400b40018032002c088800f0036009c006810b004200540098003000242f40448023002e0284008807927d21aac08240218016044400780250016044400d802700220082013c0190016044400184d9007d0086389802100ba039406e40218032002c0108110804b002c0888025021610640148027005900a600c800b022207ec014802d801e006a014c019004a042c001805b1b05009e00c87130006005c0728776804b002c0068110804307ec053401d8046037c3ea400b8032001c020804f030a04f4001911101d2)) (q (ReplayFast.packedGroup 2 0x16006810b001e006c001801500120004003803302c60464036859b206e00ac011813d100e1fbc83a400380060014015800f001a00cc00d810b1b3a166c26a806c800b005c002800b00461aac3c380008017004c12b400580020654001801301a205cc3588165006201dc1e1800b002e0e44002400b8056) (q (ReplayFast.packedGroup 1 0x481f811080070034085800f0036001426c846d000600540048001000e0c0401a80c700da00442009037023a1f94005860d0039002e34780a9003d) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28467 : (runProg 6 (evenMask 217) (s28467,get4 s28467 0) p28467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h29 h30 h42 h60 h64 h78 h87 h88 h91 h93 h106 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u42 Z2245 42) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s28467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,(R (R Z5368 u29 29) u93 93),Z813,Z813⟩,⟨Z1731,(R Z6824 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R Z7492 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z175,(R (R Z4210 u29 29) u93 93),Z175,Z175⟩,⟨Z1023,(R (R Z5745 u29 29) u93 93),Z1023,Z1023⟩,⟨Z1949,(R Z6975 u88 88),Z1949,Z1949⟩,⟨(R u120 Z2869 120),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4802 u29 29) u93 93),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1215,Z6226,Z1215,Z1215⟩,⟨(R u120 Z2087 120),(R (R Z7201 u64 64) u128 128),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3202,(R (R Z7845 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z5011 u29 29) u93 93),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1416 27),Z6550,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7341 u16 16) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5432 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1804 43),(R (R Z6873 u64 64) u128 128),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u120 Z2666 120),(R (R Z7569 u30 30) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z193,Z4430,Z193,Z193⟩,⟨(R Z1067 u29 29),Z5788,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1985,(R Z7001 u30 30),Z1985,Z1985⟩,⟨(R u113 Z2934 113),(R Z7703 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z369,Z4859,Z369,Z369⟩,⟨Z1307,Z6312,Z1307,Z1307⟩,⟨(R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46),Z7240,(R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46),(R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5041,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1451,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1451,Z1451⟩,⟨(R u49 Z2492 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z931,(R (R Z5598 u29 29) u93 93),Z931,Z931⟩,⟨Z1853,Z6915,Z1853,Z1853⟩,⟨Z2734,(R Z7597 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z249 14),(R (R Z4549 u29 29) u93 93),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1126,Z6034,Z1126,Z1126⟩,⟨Z2021,Z7040,Z2021,Z2021⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7747 u64 64) u128 128),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4926 u29 29) u93 93),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1340,Z6358,Z1340,Z1340⟩,⟨(R u107 Z2273 107),(R (R Z7271 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3351⟩,⟨⟨Z616,Z5239,Z616,Z616⟩,⟨(R Z1571 u78 78),(R Z6715 u16 16),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2517 113),(R (R Z7425 u30 30) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,(R (R Z5708 u29 29) u93 93),Z997,Z997⟩,⟨Z1885,Z6946,Z1885,Z1885⟩,⟨Z2785,(R Z7635 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z296,Z4741,Z296,Z296⟩,⟨(R u87 Z1186 87),Z6138,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,(R Z7141 u30 30),Z2060,Z2060⟩,⟨(R u109 Z3134 109),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u14 Z471 14),Z4958,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1356,(R Z6476 u88 88),Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z7312 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3437⟩,⟨⟨(R Z747 u16 16),Z5283,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6771 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z7451,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z823,Z5374,Z823,Z823⟩,⟨Z1769,Z6846,Z1769,Z1769⟩,⟨(R u113 Z2617 113),(R Z7507 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z179,(R (R Z4269 u29 29) u93 93),Z179,Z179⟩,⟨Z1030,Z5754,Z1030,Z1030⟩,⟨Z1959,(R (R (R Z6981 u64 64) u88 88) u128 128),Z1959,Z1959⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R (R Z7672 u64 64) u88 88) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u87 Z345 87),Z4829,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z6244 u16 16),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u120 Z2091 120),Z7223,(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u107 Z542 107),Z5016,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z6564,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z7361 u16 16) u64 64) u128 128),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z904,Z5442,Z904,Z904⟩,⟨(R u107 Z1827 107),(R Z6885 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,(R Z7576 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4515 u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1093 u93 93),Z5958,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1989,(R Z7005 u30 30),Z1989,Z1989⟩,⟨(R u60 (R u42 Z2949 42) 60),Z7728,(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨(R Z377 u16 16),Z4866,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1315,Z6322,Z1315,Z1315⟩,⟨(R u107 Z2227 107),(R Z7248 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3317⟩,⟨⟨Z599,Z5201,Z599,Z599⟩,⟨(R (R Z1462 u91 91) u124 124),Z6638,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u49 Z2502 49),(R Z7402 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u23 23),(R (R Z5603 u29 29) u93 93),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1862 u44 44),(R (R Z6920 u16 16) u88 88),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨Z2759,(R Z7601 u30 30),Z2759,Z2759⟩⟩,⟨⟨Z263,Z4560,Z263,Z263⟩,⟨Z1130,Z6046,Z1130,Z1130⟩,⟨Z2043,(R Z7070 u88 88),Z2043,Z2043⟩,⟨(R u60 Z3067 60),(R (R Z7765 u64 64) u128 128),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z404 u88 88),Z4930,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1344,Z6374,Z1344,Z1344⟩,⟨(R u45 Z2309 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3372⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z5259 u29 29) u93 93),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1582,(R Z6722 u30 30),Z1582,Z1582⟩,⟨(R u113 Z2521 113),(R Z7432 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z1001,(R (R Z5715 u29 29) u93 93),Z1001,Z1001⟩,⟨Z1889,(R (R Z6958 u64 64) u128 128),Z1889,Z1889⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7643 u30 30) u88 88),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z300,Z4749,Z300,Z300⟩,⟨(R u87 Z1190 87),Z6174,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2072 u56 56),(R Z7173 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u109 Z3145 109),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4981,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨(R u27 Z1361 27),Z6496,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2326 109),(R Z7322 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩,⟨⟨Z758,Z5296,Z758,Z758⟩,⟨Z1657,(R Z6784 u30 30),Z1657,Z1657⟩,⟨(R u113 Z2554 113),(R Z7455 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z827 u78 78),Z5381,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1780,(R Z6851 u30 30),Z1780,Z1780⟩,⟨(R u60 Z2637 60),(R (R Z7530 u64 64) u128 128),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z185,(R (R Z4325 u29 29) u93 93),Z185,Z185⟩,⟨(R Z1037 u88 88),Z5763,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1967 u46 46),Z6990,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R (R Z7684 u64 64) u88 88) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z354,Z4837,Z354,Z354⟩,⟨Z1254,(R Z6274 u16 16),Z1254,Z1254⟩,⟨(R u120 Z2095 120),(R Z7228 u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u107 Z556 107),Z5024,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1425,(R Z6572 u30 30),Z1425,Z1425⟩,⟨Z2479,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2479,Z2479⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,(R (R Z5457 u29 29) u93 93),Z920,Z920⟩,⟨Z1838,Z6902,Z1838,Z1838⟩,⟨(R u113 Z2708 113),Z7580,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4524 u29 29) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1099,Z5986,Z1099,Z1099⟩,⟨Z1993,Z7020,Z1993,Z1993⟩,⟨(R u60 (R u42 Z2962 42) 60),(R Z7734 u30 30),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨Z383,Z4881,Z383,Z383⟩,⟨Z1322,Z6334,Z1322,Z1322⟩,⟨(R u107 Z2232 107),Z7255,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3323⟩,⟨⟨Z608,Z5212,Z608,Z608⟩,⟨Z1556,Z6674,Z1556,Z1556⟩,⟨(R u113 Z2508 113),Z7412,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z5609,Z989,Z989⟩,⟨Z1875,Z6933,Z1875,Z1875⟩,⟨(R u120 Z2771 120),(R (R Z7617 u64 64) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z277,Z4572,Z277,Z277⟩,⟨Z1140,(R Z6068 u30 30),Z1140,Z1140⟩,⟨Z2048,(R Z7098 u30 30),Z2048,Z2048⟩,⟨(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),(R Z7776 u30 30),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z429 u41 41),Z4942,(R Z429 u41 41),(R Z429 u41 41)⟩,⟨Z1348,(R (R Z6398 u64 64) u128 128),Z1348,Z1348⟩,⟨(R u109 Z2313 109),(R Z7296 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3382⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5266 u29 29) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1608,(R Z6732 u16 16),Z1608,Z1608⟩,⟨(R u49 Z2525 49),Z7436,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3652⟩⟩,⟨⟨⟨Z160,Z4010,Z160,Z160⟩,⟨Z1005,(R (R Z5724 u29 29) u93 93),Z1005,Z1005⟩,⟨(R u45 Z1899 45),(R Z6962 u30 30),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2818 120),(R Z7650 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z323 u23 23),Z4775,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),Z6190,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2079,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2079,Z2079⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7807 u64 64) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4989,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u27 Z1366 27),Z6514,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2358 109),(R Z7328 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3460⟩,⟨⟨Z774,(R (R Z5341 u29 29) u93 93),Z774,Z774⟩,⟨(R (R Z1675 u88 88) u128 128),Z6796,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2558 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5389,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R (R Z6862 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2651 u56 56),(R (R Z7560 u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z189,Z4336,Z189,Z189⟩,⟨Z1042,Z5772,Z1042,Z1042⟩,⟨Z1979,Z6994,Z1979,Z1979⟩,⟨(R u113 Z2921 113),Z7693,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z360,(R (R Z4852 u29 29) u93 93),Z360,Z360⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z6304 u88 88),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7236 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5034,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u60 Z1431 60),(R Z6586 u30 30),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2485 u128 128),(R Z7377 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,Z5473,Z924,Z924⟩,⟨Z1844,Z6907,Z1844,Z1844⟩,⟨(R u113 Z2720 113),(R Z7588 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4535 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1107,Z6010,Z1107,Z1107⟩,⟨Z2006,(R (R Z7030 u64 64) u128 128),Z2006,Z2006⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7739 u30 30),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z390,Z4897,Z390,Z390⟩,⟨Z1334,Z6344,Z1334,Z1334⟩,⟨(R u107 Z2238 107),(R Z7263 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3328⟩,⟨⟨Z612,Z5220,Z612,Z612⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z6698 u64 64) u128 128),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2512 113),Z7421,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,Z5616,Z993,Z993⟩,⟨Z1881,(R Z6937 u30 30),Z1881,Z1881⟩,⟨(R u120 Z2775 120),(R (R Z7629 u64 64) u128 128),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z289,Z4586,Z289,Z289⟩,⟨(R Z1144 u88 88),Z6114,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2053,(R Z7119 u30 30),Z2053,Z2053⟩,⟨(R u45 Z3111 45),(R Z7782 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z455,Z4950,Z455,Z455⟩,⟨Z1352,(R Z6454 u88 88),Z1352,Z1352⟩,⟨(R u109 Z2317 109),(R Z7305 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3403⟩,⟨⟨(R (R (R u14 Z696 14) u30 30) u46 46),Z5270,(R (R (R u14 Z696 14) u30 30) u46 46),(R (R (R u14 Z696 14) u30 30) u46 46)⟩,⟨Z1630,(R (R Z6763 u64 64) u128 128),Z1630,Z1630⟩,⟨(R u49 Z2530 49),(R Z7444 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3660⟩⟩,⟨⟨⟨Z165,Z4082,Z165,Z165⟩,⟨Z1009,(R (R Z5731 u29 29) u93 93),Z1009,Z1009⟩,⟨(R u109 Z1930 109),Z6969,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z7655 u30 30) u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u87 Z332 87),Z4789,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z6206,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u120 Z2083 120),Z7192,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z3189,(R (R Z7822 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z512,(R (R Z5004 u29 29) u93 93),Z512,Z512⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z6530 u64 64) u128 128),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7333 u16 16) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3465⟩,⟨⟨Z809,(R (R Z5363 u29 29) u93 93),Z809,Z809⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6809 u30 30),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2588 49),Z7484,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z820,(R (R Z5371 u29 29) u93 93),Z820,Z820⟩,⟨(R u42 Z1742 42),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R u113 Z2605 113),Z7497,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z176,(R (R Z4212 u29 29) u93 93),Z176,Z176⟩,⟨Z1024,(R (R Z5746 u29 29) u93 93),Z1024,Z1024⟩,⟨Z1953,(R Z6977 u88 88),Z1953,Z1953⟩,⟨(R u120 Z2872 120),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4804,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1218,(R (R Z6230 u64 64) u128 128),Z1218,Z1218⟩,⟨Z2088,(R Z7215 u88 88),Z2088,Z2088⟩,⟨Z3203,(R (R Z7848 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z5012,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z6554,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5434,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R (R Z6877 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2667 120),(R Z7571 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4450,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1071 87),Z5801,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1986,(R Z7002 u30 30),Z1986,Z1986⟩,⟨(R u113 Z2937 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z372,Z4860,Z372,Z372⟩,⟨Z1309,(R Z6314 u30 30),Z1309,Z1309⟩,⟨(R u43 Z2223 43),Z7244,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z593,Z5056,Z593,Z593⟩,⟨Z1453,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1453,Z1453⟩,⟨(R u49 Z2495 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,(R (R Z5599 u29 29) u93 93),Z932,Z932⟩,⟨Z1856,(R (R Z6916 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2754,(R Z7598 u30 30),Z2754,Z2754⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4550 u29 29) u93 93),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1127,(R Z6038 u16 16),Z1127,Z1127⟩,⟨Z2032,(R Z7044 u30 30),Z2032,Z2032⟩,⟨(R u107 Z3037 107),(R (R Z7753 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z401,Z4927,Z401,Z401⟩,⟨Z1341,Z6362,Z1341,Z1341⟩,⟨(R u107 Z2275 107),Z7272,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3353⟩,⟨⟨Z617,Z5240,Z617,Z617⟩,⟨Z1572,Z6717,Z1572,Z1572⟩,⟨(R u113 Z2518 113),(R Z7427 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R (R Z5709 u29 29) u93 93),Z998,Z998⟩,⟨Z1886,(R Z6947 u88 88),Z1886,Z1886⟩,⟨Z2787,(R Z7639 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z297 u78 78),Z4742,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1187 87),Z6162,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,(R Z7143 u30 30),Z2062,Z2062⟩,⟨(R u109 Z3137 109),(R Z7787 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z4959,(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨Z1357,(R Z6486 u88 88),Z1357,Z1357⟩,⟨(R u109 Z2323 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3439⟩,⟨⟨(R Z749 u16 16),Z5287,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z824 u78 78),Z5375,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1770,(R (R Z6847 u64 64) u128 128),Z1770,Z1770⟩,⟨Z2626,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z181,(R (R Z4271 u29 29) u93 93),Z181,Z181⟩,⟨Z1031,Z5756,Z1031,Z1031⟩,⟨Z1962,Z6982,Z1962,Z1962⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u87 Z346 87),Z4830,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z6248 u16 16) u88 88),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2092 120),Z7225,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u107 Z545 107),Z5019,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1421 27),(R (R Z6566 u64 64) u128 128),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z7364 u16 16) u30 30),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z905,(R (R Z5454 u29 29) u93 93),Z905,Z905⟩,⟨(R u107 Z1828 107),(R Z6892 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4516 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z5962,Z1095,Z1095⟩,⟨Z1990,(R Z7007 u30 30),Z1990,Z1990⟩,⟨(R u60 (R u42 Z2958 42) 60),(R (R Z7729 u64 64) u128 128),(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4867,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1316,Z6326,Z1316,Z1316⟩,⟨(R u107 Z2228 107),Z7249,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3318⟩,⟨⟨Z602,Z5206,Z602,Z602⟩,⟨(R (R Z1463 u91 91) u124 124),Z6646,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u49 Z2505 49),Z7406,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z968 87),(R (R Z5606 u29 29) u93 93),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1863 u44 44),(R (R Z6923 u16 16) u30 30),(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R u120 Z2762 120),(R Z7603 u30 30),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4569,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1131,Z6058,Z1131,Z1131⟩,⟨Z2044,(R Z7073 u30 30),Z2044,Z2044⟩,⟨(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R (R Z7768 u64 64) u128 128),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z405 u88 88),Z4935,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1345,Z6384,Z1345,Z1345⟩,⟨(R u45 Z2310 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3373⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5260 u29 29) u93 93),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u27 Z1591 27),Z6726,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2522,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2522,Z2522⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1002,(R (R Z5716 u29 29) u93 93),Z1002,Z1002⟩,⟨Z1890,(R Z6959 u88 88),Z1890,Z1890⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7644 u88 88),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z304,Z4769,Z304,Z304⟩,⟨(R u87 Z1191 87),Z6176,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2076,(R Z7175 u16 16),Z2076,Z2076⟩,⟨(R Z3153 u93 93),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z488,Z4982,Z488,Z488⟩,⟨(R u27 Z1362 27),(R Z6498 u30 30),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2327 109),(R (R Z7323 u16 16) u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3455⟩,⟨⟨Z761,Z5305,Z761,Z761⟩,⟨Z1663,Z6788,Z1663,Z1663⟩,⟨(R u113 Z2555 113),(R Z7456 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z829 u78 78),Z5382,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1781 u106 106),(R Z6852 u30 30),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u60 Z2642 60),(R Z7533 u30 30),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z186,(R (R Z4327 u29 29) u93 93),Z186,Z186⟩,⟨(R Z1038 u88 88),Z5766,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1969 u46 46),(R (R Z6991 u64 64) u128 128),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2893,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z356,(R (R Z4849 u29 29) u93 93),Z356,Z356⟩,⟨(R Z1279 u29 29),(R Z6286 u16 16),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2097,(R (R Z7229 u30 30) u88 88),Z2097,Z2097⟩,Z3211⟩,⟨⟨(R Z559 u91 91),Z5027,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u60 Z1426 60),(R Z6574 u30 30),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2482 u128 128),(R Z7370 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z921,(R (R Z5459 u29 29) u93 93),Z921,Z921⟩,⟨Z1840,Z6904,Z1840,Z1840⟩,⟨(R u113 Z2714 113),Z7584,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4528 u29 29) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1101,Z5990,Z1101,Z1101⟩,⟨Z1994,(R (R Z7021 u64 64) u128 128),Z1994,Z1994⟩,⟨(R u42 Z2965 42),(R Z7735 u30 30),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z384,Z4882,Z384,Z384⟩,⟨Z1323,Z6336,Z1323,Z1323⟩,⟨(R u107 Z2233 107),(R (R Z7256 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3324⟩,⟨⟨Z609,Z5213,Z609,Z609⟩,⟨Z1558,Z6682,Z1558,Z1558⟩,⟨(R u113 Z2509 113),Z7413,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,Z5610,Z990,Z990⟩,⟨Z1876,(R Z6934 u88 88),Z1876,Z1876⟩,⟨(R u120 Z2772 120),(R (R Z7622 u64 64) u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z283,Z4581,Z283,Z283⟩,⟨Z1141,Z6094,Z1141,Z1141⟩,⟨Z2049,(R (R Z7106 u64 64) u128 128),Z2049,Z2049⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7777 u30 30),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4943,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1349,(R Z6416 u30 30),Z1349,Z1349⟩,⟨(R u109 Z2314 109),(R (R Z7298 u16 16) u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3388⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R (R Z5267 u29 29) u93 93),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨(R u87 Z1618 87),(R Z6739 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2526 49),Z7440,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3653⟩⟩,⟨⟨⟨Z161,Z4012,Z161,Z161⟩,⟨Z1006,(R (R Z5725 u29 29) u93 93),Z1006,Z1006⟩,⟨(R u109 Z1918 109),Z6964,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2819 120),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z328,Z4782,Z328,Z328⟩,⟨(R (R u87 Z1195 87) u88 88),Z6194,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2080,Z7189,Z2080,Z2080⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7811 u64 64) u128 128),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4990,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u27 Z1371 27),Z6520,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2363 109),(R Z7330 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3462⟩,⟨⟨Z775,Z5342,Z775,Z775⟩,⟨(R (R Z1676 u88 88) u128 128),Z6801,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨Z2575,(R (R Z7467 u64 64) u128 128),Z2575,Z2575⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5402,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1792 43),Z6863,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u120 Z2660 120),(R (R Z7563 u64 64) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z190,Z4350,Z190,Z190⟩,⟨(R (R Z1063 u23 23) u29 29),Z5773,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1981,Z6997,Z1981,Z1981⟩,⟨(R u113 Z2924 113),Z7695,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z363,(R (R Z4854 u29 29) u93 93),Z363,Z363⟩,⟨(R Z1304 u91 91),Z6306,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u42 Z2175 42),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u42 Z2175 42),(R u42 Z2175 42)⟩,Z3252⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5035,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u60 Z1432 60),(R Z6588 u30 30),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2486 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,Z5479,Z926,Z926⟩,⟨Z1847,(R Z6908 u30 30),Z1847,Z1847⟩,⟨(R u113 Z2725 113),Z7593,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4536 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1108,Z6014,Z1108,Z1108⟩,⟨Z2017,Z7032,Z2017,Z2017⟩,⟨(R Z2994 u124 124),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z392,Z4903,Z392,Z392⟩,⟨Z1335,(R (R Z6346 u64 64) u128 128),Z1335,Z1335⟩,⟨(R u107 Z2239 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3335⟩,⟨⟨Z613,Z5221,Z613,Z613⟩,⟨(R (R Z1568 u78 78) u93 93),Z6702,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2513 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z994,Z5645,Z994,Z994⟩,⟨Z1882,Z6942,Z1882,Z1882⟩,⟨(R u120 Z2776 120),(R (R Z7632 u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z292,Z4588,Z292,Z292⟩,⟨(R Z1145 u88 88),Z6126,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2054,(R Z7128 u30 30),Z2054,Z2054⟩,⟨(R u45 Z3113 45),(R Z7783 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z459,Z4953,Z459,Z459⟩,⟨Z1353,(R Z6456 u88 88),Z1353,Z1353⟩,⟨(R u109 Z2319 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3432⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),Z5275,(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6766 u16 16),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2531 49),Z7445,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3671⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,⟨Z1017,(R (R Z5733 u29 29) u93 93),Z1017,Z1017⟩,⟨(R u109 Z1931 109),(R (R Z6970 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R Z7656 u30 30) u88 88),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z333,Z4791,Z333,Z333⟩,⟨(R (R u87 Z1199 87) u88 88),Z6214,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2084,(R Z7193 u30 30),Z2084,Z2084⟩,⟨Z3191,(R (R Z7826 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z5005 u29 29) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z6534 u30 30),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3467⟩,⟨⟨Z810,(R (R Z5364 u29 29) u93 93),Z810,Z810⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6814,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z821,(R (R Z5372 u29 29) u93 93),Z821,Z821⟩,⟨(R u42 Z1749 42),(R Z6839 u30 30),(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨(R u113 Z2614 113),(R Z7502 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z177,Z4213,Z177,Z177⟩,⟨Z1025,(R (R Z5752 u29 29) u93 93),Z1025,Z1025⟩,⟨Z1955,(R Z6978 u88 88),Z1955,Z1955⟩,⟨(R u120 Z2878 120),(R Z7667 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4827 u29 29) u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1222 u23 23),(R Z6234 u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 Z2089 120),Z7216,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z3204,(R (R Z7851 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5013,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1418 27),Z6556,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,Z5435,Z883,Z883⟩,⟨(R u107 Z1818 107),(R (R Z6880 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2673 120),(R Z7573 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4513 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1072 87),Z5816,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1987,(R Z7003 u30 30),Z1987,Z1987⟩,⟨Z2942,Z7708,Z2942,Z2942⟩⟩,⟨⟨(R Z374 u16 16),Z4861,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1310,(R Z6316 u30 30),Z1310,Z1310⟩,⟨(R (R (R u43 (R Z2225 u41 41) 43) u44 44) u59 59),Z7246,(R (R (R u43 (R Z2225 u41 41) 43) u44 44) u59 59),(R (R (R u43 (R Z2225 u41 41) 43) u44 44) u59 59)⟩,(R Z3262 u128 128)⟩,⟨⟨Z596,(R (R Z5197 u29 29) u93 93),Z596,Z596⟩,⟨Z1456,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1456,Z1456⟩,⟨(R u49 Z2497 49),(R Z7399 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z933,(R (R Z5600 u29 29) u93 93),Z933,Z933⟩,⟨(R Z1858 u44 44),(R Z6917 u16 16),(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R Z2756 u56 56),(R Z7599 u30 30),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4552 u29 29) u93 93),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1128,(R Z6040 u16 16),Z1128,Z1128⟩,⟨Z2035,(R (R Z7056 u16 16) u88 88),Z2035,Z2035⟩,⟨(R u107 Z3042 107),(R (R Z7762 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z402 u88 88),Z4928,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1342,(R Z6366 u30 30),Z1342,Z1342⟩,⟨(R u107 Z2277 107),(R (R Z7277 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3357⟩,⟨⟨Z618,Z5245,Z618,Z618⟩,⟨(R u27 Z1578 27),Z6718,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2519 113),(R Z7429 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,(R (R Z5710 u29 29) u93 93),Z999,Z999⟩,⟨Z1887,Z6954,Z1887,Z1887⟩,⟨Z2801,(R Z7641 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R Z298 u78 78),Z4743,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1188 87),(R (R Z6166 u64 64) u128 128),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2064,Z2064⟩,⟨(R u109 Z3139 109),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u42 Z475 42),Z4965,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1358,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1358,Z1358⟩,⟨(R u109 Z2324 109),(R (R Z7320 u16 16) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3451⟩,⟨⟨Z750,Z5290,Z750,Z750⟩,⟨Z1652,Z6779,Z1652,Z1652⟩,⟨(R u113 Z2552 113),(R Z7453 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z825 u78 78),Z5377,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1778 u106 106),(R Z6849 u30 30),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨Z2628,(R Z7522 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z182,(R (R Z4272 u29 29) u93 93),Z182,Z182⟩,⟨Z1035,Z5759,Z1035,Z1035⟩,⟨(R Z1964 u46 46),Z6984,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R (R Z7681 u64 64) u88 88) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z348,Z4831,Z348,Z348⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z6258 u16 16) u30 30),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2093,(R (R Z7226 u64 64) u128 128),Z2093,Z2093⟩,(R Z3208 u128 128)⟩,⟨⟨(R u107 Z547 107),Z5020,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R Z6568 u64 64) u128 128),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z7366 u16 16) u30 30),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z906,(R (R Z5455 u29 29) u93 93),Z906,Z906⟩,⟨Z1833,(R (R Z6900 u64 64) u128 128),Z1833,Z1833⟩,⟨(R u49 Z2688 49),Z7578,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4517 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,Z5970,Z1096,Z1096⟩,⟨Z1991,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1991,Z1991⟩,⟨(R u60 Z2959 60),(R (R Z7732 u64 64) u128 128),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z380,Z4874,Z380,Z380⟩,⟨Z1317,Z6330,Z1317,Z1317⟩,⟨(R u107 Z2229 107),Z7250,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3321⟩,⟨⟨Z605,Z5209,Z605,Z605⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z6650 u64 64) u128 128),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u113 Z2506 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z969 87),(R (R Z5607 u29 29) u93 93),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1869,(R Z6928 u16 16),Z1869,Z1869⟩,⟨(R u120 Z2763 120),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z270,Z4570,Z270,Z270⟩,⟨Z1138,Z6062,Z1138,Z1138⟩,⟨Z2046,(R (R Z7081 u64 64) u128 128),Z2046,Z2046⟩,⟨(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64),(R Z7770 u30 30),(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4939,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1346,Z6386,Z1346,Z1346⟩,⟨(R u45 Z2311 45),(R Z7294 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3375⟩,⟨⟨(R u109 Z657 109),(R (R Z5261 u29 29) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1606 87),Z6727,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2523 49),Z7434,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3639⟩⟩,⟨⟨⟨Z158,(R (R Z4006 u29 29) u93 93),Z158,Z158⟩,⟨Z1003,(R (R Z5720 u29 29) u93 93),Z1003,Z1003⟩,⟨(R u45 Z1892 45),Z6960,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2815 120),(R Z7647 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z309,(R (R Z4773 u29 29) u93 93),Z309,Z309⟩,⟨(R u87 Z1192 87),Z6178,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2077,(R (R Z7176 u16 16) u88 88),Z2077,Z2077⟩,⟨Z3158,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z499,Z4983,Z499,Z499⟩,⟨(R u27 Z1363 27),Z6502,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 Z2328 109),(R Z7325 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3456⟩,⟨⟨Z772,Z5312,Z772,Z772⟩,⟨(R Z1672 u88 88),(R (R Z6792 u64 64) u128 128),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2556 113),(R Z7457 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5383,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1782 u106 106),(R Z6854 u30 30),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u60 Z2643 60),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z187,(R (R Z4328 u29 29) u93 93),Z187,Z187⟩,⟨(R Z1040 u88 88),Z5767,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1975,(R Z6992 u30 30),Z1975,Z1975⟩,⟨(R u49 Z2902 49),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z357,(R (R Z4850 u29 29) u93 93),Z357,Z357⟩,⟨Z1290,Z6294,Z1290,Z1290⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7230 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z565,Z5028,Z565,Z565⟩,⟨(R u60 Z1428 60),(R Z6578 u30 30),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2483,(R Z7371 u16 16),Z2483,Z2483⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,(R (R Z5462 u29 29) u93 93),Z922,Z922⟩,⟨Z1841,(R Z6905 u88 88),Z1841,Z1841⟩,⟨(R u113 Z2718 113),Z7586,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4533 u29 29) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,(R Z5994 u30 30),Z1102,Z1102⟩,⟨Z1995,(R (R Z7026 u64 64) u128 128),Z1995,Z1995⟩,⟨Z2979,(R Z7736 u30 30),Z2979,Z2979⟩⟩,⟨⟨Z386,Z4887,Z386,Z386⟩,⟨Z1327,Z6338,Z1327,Z1327⟩,⟨(R u107 Z2234 107),(R Z7259 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3325⟩,⟨⟨Z610,Z5214,Z610,Z610⟩,⟨Z1560,(R (R Z6686 u64 64) u128 128),Z1560,Z1560⟩,⟨(R u113 Z2510 113),(R Z7414 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,Z5612,Z991,Z991⟩,⟨Z1879,Z6935,Z1879,Z1879⟩,⟨(R u120 Z2773 120),Z7623,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z285,Z4582,Z285,Z285⟩,⟨(R Z1142 u88 88),Z6102,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2050,(R (R Z7109 u30 30) u88 88),Z2050,Z2050⟩,⟨Z3105,(R Z7778 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z440 65),Z4944,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R (R Z6446 u64 64) u128 128),Z1350,Z1350⟩,⟨(R u109 Z2315 109),(R Z7299 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3390⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),Z5268,(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R Z6747 u64 64) u128 128),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2528 49),Z7442,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3654⟩⟩,⟨⟨⟨Z162,Z4041,Z162,Z162⟩,⟨Z1007,(R (R Z5727 u29 29) u93 93),Z1007,Z1007⟩,⟨(R u109 Z1924 109),Z6966,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z7653 u30 30) u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u87 Z329 87),Z4783,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6198 u30 30),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u120 Z2081 120),(R Z7190 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7817 u64 64) u128 128),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5002 u29 29) u93 93),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R u27 Z1382 27) u59 59),Z6526,(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3463⟩,⟨⟨Z776,Z5347,Z776,Z776⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R Z6805 u64 64) u128 128),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u49 Z2576 49),(R (R Z7473 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5410,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1793 43),Z6867,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2661 120),(R Z7567 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z191,Z4352,Z191,Z191⟩,⟨(R (R Z1064 u23 23) u29 29),Z5781,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1982,Z6999,Z1982,Z1982⟩,⟨(R u113 Z2928 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z365,(R (R Z4857 u29 29) u93 93),Z365,Z365⟩,⟨(R Z1305 u93 93),Z6308,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46),Z7238,(R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46),(R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46)⟩,Z3255⟩,⟨⟨(R Z589 u44 44),Z5037,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u60 Z1433 60),(R Z6590 u30 30),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u49 Z2490 49),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,Z5480,Z927,Z927⟩,⟨Z1849,Z6909,Z1849,Z1849⟩,⟨(R u113 Z2726 113),Z7595,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z244,(R (R Z4546 u29 29) u93 93),Z244,Z244⟩,⟨Z1111,Z6022,Z1111,Z1111⟩,⟨Z2018,(R (R Z7033 u64 64) u128 128),Z2018,Z2018⟩,⟨(R (R Z2995 u106 106) u124 124),Z7742,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z394,Z4922,Z394,Z394⟩,⟨Z1337,(R (R Z6348 u64 64) u128 128),Z1337,Z1337⟩,⟨(R u107 Z2240 107),Z7268,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3337⟩,⟨⟨Z614,(R (R Z5236 u29 29) u93 93),Z614,Z614⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z6706 u64 64) u128 128),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2515 113),(R Z7423 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,Z5646,Z995,Z995⟩,⟨Z1883,Z6944,Z1883,Z1883⟩,⟨Z2779,(R Z7633 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z294 u78 78),Z4738,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u88 88),Z6130,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2056,(R (R Z7136 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u45 Z3117 45),(R Z7784 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4955 u29 29) u93 93),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1354,(R (R Z6458 u30 30) u88 88),Z1354,Z1354⟩,⟨(R u109 Z2320 109),(R Z7307 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3433⟩,⟨⟨Z724,Z5276,Z724,Z724⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6767 u16 16) u88 88),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2532 49),Z7448,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩⟩,⟨⟨⟨Z173,Z4092,Z173,Z173⟩,⟨Z1018,(R (R Z5736 u29 29) u93 93),Z1018,Z1018⟩,⟨Z1939,(R Z6972 u88 88),Z1939,Z1939⟩,⟨(R u87 Z2833 87),(R (R Z7657 u30 30) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z334 87),Z4794,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1212,Z6218,Z1212,Z1212⟩,⟨(R u120 Z2085 120),Z7198,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3193,(R (R Z7829 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z5007 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1413,Z6538,Z1413,Z1413⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7335 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3488⟩,⟨⟨Z811,(R (R Z5365 u29 29) u93 93),Z811,Z811⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6819 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z822,Z5373,Z822,Z822⟩,⟨Z1754,Z6843,Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R (R Z7503 u30 30) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z178,Z4216,Z178,Z178⟩,⟨Z1029,Z5753,Z1029,Z1029⟩,⟨Z1956,(R Z6980 u88 88),Z1956,Z1956⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7669 u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u87 Z343 87),Z4828,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z6236 u16 16),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2090,Z7217,Z2090,Z2090⟩,(R Z3205 u128 128)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z5014,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1419 27),Z6562,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2435,(R (R Z7353 u16 16) u30 30),Z2435,Z2435⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z894,Z5438,Z894,Z894⟩,⟨(R u107 Z1819 107),(R (R Z6883 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2678 u124 124),(R Z7574 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4514 u29 29) u93 93),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1084 87),Z5852,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1988,(R Z7004 u30 30),Z1988,Z1988⟩,⟨Z2946,(R (R Z7711 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z375 u16 16),Z4863,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1311,Z6318,Z1311,Z1311⟩,⟨(R u107 Z2226 107),(R (R Z7247 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3263⟩,⟨⟨Z597,Z5199,Z597,Z597⟩,⟨(R (R Z1461 u91 91) u124 124),Z6634,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u49 Z2499 49),Z7401,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,(R (R Z5601 u29 29) u93 93),Z934,Z934⟩,⟨(R Z1859 u44 44),(R Z6919 u16 16),(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R Z2757 u56 56),(R Z7600 u30 30),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u14 Z262 14),Z4556,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1129,Z6044,Z1129,Z1129⟩,⟨Z2038,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2038,Z2038⟩,⟨(R (R Z3047 u91 91) u124 124),Z7764,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R Z403 u88 88),Z4929,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1343,Z6370,Z1343,Z1343⟩,⟨(R (R Z2294 u106 106) u124 124),Z7288,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3359⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5258 u29 29) u93 93),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u27 Z1579 27),(R Z6719 u88 88),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2520 113),(R Z7430 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,(R (R Z5712 u29 29) u93 93),Z1000,Z1000⟩,⟨Z1888,Z6955,Z1888,Z1888⟩,⟨Z2804,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z299 u78 78),Z4744,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1189 87),(R Z6170 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2067,(R (R Z7162 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u109 Z3143 109),(R Z7792 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u42 (R u14 Z477 14) 42),(R (R Z4980 u29 29) u93 93),(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,⟨Z1359,Z6494,Z1359,Z1359⟩,⟨(R u109 Z2325 109),(R Z7321 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩,⟨⟨Z752,Z5293,Z752,Z752⟩,⟨Z1654,(R Z6781 u88 88),Z1654,Z1654⟩,⟨(R u113 Z2553 113),(R Z7454 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z826 u78 78),Z5380,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1779 u106 106),(R Z6850 u30 30),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u60 Z2636 60),Z7526,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z184,Z4276,Z184,Z184⟩,⟨(R Z1036 u88 88),Z5760,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1965 u46 46),Z6988,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7683 u88 88),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z353,Z4836,Z353,Z353⟩,⟨(R Z1227 u56 56),(R Z6266 u16 16),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2094 120),(R Z7227 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3209⟩,⟨⟨(R u107 Z551 107),Z5022,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z6570 u30 30),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨Z2476,(R (R Z7368 u16 16) u30 30),Z2476,Z2476⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,(R (R Z5456 u29 29) u93 93),Z908,Z908⟩,⟨Z1837,(R Z6901 u16 16),Z1837,Z1837⟩,⟨(R u49 Z2694 49),(R Z7579 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4520 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1098,Z5974,Z1098,Z1098⟩,⟨Z1992,Z7018,Z1992,Z1992⟩,⟨(R u60 (R u42 Z2960 42) 60),(R Z7733 u30 30),(R u60 (R u42 Z2960 42) 60),(R u60 (R u42 Z2960 42) 60)⟩⟩,⟨⟨Z381,Z4878,Z381,Z381⟩,⟨Z1321,Z6332,Z1321,Z1321⟩,⟨(R u107 Z2230 107),Z7253,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3322⟩,⟨⟨Z606,(R (R Z5211 u29 29) u93 93),Z606,Z606⟩,⟨(R Z1465 u124 124),(R (R Z6670 u64 64) u128 128),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2507 113),(R Z7411 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3561⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R Z986 u91 91),Z5608,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1873,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1873,Z1873⟩,⟨(R u120 Z2764 120),Z7614,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z276,Z4571,Z276,Z276⟩,⟨Z1139,(R Z6066 u30 30),Z1139,Z1139⟩,⟨Z2047,(R Z7086 u30 30),Z2047,Z2047⟩,⟨(R u60 (R (R Z3076 u44 44) u59 59) 60),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u60 (R (R Z3076 u44 44) u59 59) 60),(R u60 (R (R Z3076 u44 44) u59 59) 60)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4941 u29 29) u93 93),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1347,Z6394,Z1347,Z1347⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u46 46),(R (R Z7295 u16 16) u88 88),(R (R u45 (R Z2312 u41 41) 45) u46 46),(R (R u45 (R Z2312 u41 41) 45) u46 46)⟩,Z3378⟩,⟨⟨(R u109 Z659 109),(R (R Z5263 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1607 87),(R (R Z6730 u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2524 49),(R Z7435 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩⟩,⟨⟨⟨Z159,(R (R Z4008 u29 29) u93 93),Z159,Z159⟩,⟨Z1004,(R (R Z5723 u29 29) u93 93),Z1004,Z1004⟩,⟨(R u45 Z1898 45),Z6961,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7648 u88 88),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R Z321 u23 23),Z4774,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),(R Z6186 u88 88),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2078 120),(R Z7184 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7802 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4984,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1365 27),Z6506,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2357 109),(R Z7327 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3458⟩,⟨⟨Z773,(R (R Z5316 u29 29) u93 93),Z773,Z773⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z6794 u88 88),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2557 113),(R Z7459 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5385,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1784,Z1784⟩,⟨(R u60 Z2648 60),(R (R Z7545 u64 64) u128 128),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z188,Z4334,Z188,Z188⟩,⟨(R Z1041 u88 88),Z5769,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1976,Z6993,Z1976,Z1976⟩,⟨(R (R Z2916 u41 41) u59 59),(R Z7688 u30 30),(R (R Z2916 u41 41) u59 59),(R (R Z2916 u41 41) u59 59)⟩⟩,⟨⟨Z359,(R (R Z4851 u29 29) u93 93),Z359,Z359⟩,⟨(R (R Z1301 u91 91) u93 93),Z6296,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7234 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z579,Z5031,Z579,Z579⟩,⟨(R u60 Z1429 60),(R Z6582 u30 30),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2484 u128 128),(R Z7372 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z923,(R (R Z5463 u29 29) u93 93),Z923,Z923⟩,⟨Z1843,Z6906,Z1843,Z1843⟩,⟨(R u113 Z2719 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4534 u29 29) u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,Z6002,Z1105,Z1105⟩,⟨Z1996,Z7027,Z1996,Z1996⟩,⟨Z2990,(R Z7737 u30 30),Z2990,Z2990⟩⟩,⟨⟨Z388,Z4896,Z388,Z388⟩,⟨(R Z1333 u30 30),Z6342,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2235 107),(R Z7261 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3327⟩,⟨⟨Z611,Z5215,Z611,Z611⟩,⟨Z1563,Z6694,Z1563,Z1563⟩,⟨(R u113 Z2511 113),Z7419,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,Z5615,Z992,Z992⟩,⟨Z1880,Z6936,Z1880,Z1880⟩,⟨(R u120 Z2774 120),Z7628,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z286,Z4584,Z286,Z286⟩,⟨(R Z1143 u88 88),Z6110,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2051,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2051,Z2051⟩,⟨(R u45 Z3108 45),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u65 Z449 65),Z4947,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1351,(R Z6452 u88 88),Z1351,Z1351⟩,⟨(R u109 Z2316 109),(R Z7303 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3399⟩,⟨⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),Z5269,(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,⟨Z1625,Z6751,Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩⟩,⟨⟨⟨Z164,(R (R Z4080 u29 29) u93 93),Z164,Z164⟩,⟨Z1008,(R (R Z5730 u29 29) u93 93),Z1008,Z1008⟩,⟨(R u109 Z1925 109),Z6967,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2821 120),(R (R Z7654 u30 30) u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z331,(R (R Z4788 u29 29) u93 93),Z331,Z331⟩,⟨(R (R u87 Z1197 87) u88 88),Z6202,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2082,Z7191,Z2082,Z2082⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7821,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z5003 u29 29) u93 93),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R (R u27 Z1383 27) u59 59),Z6528,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7332 u16 16) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3464⟩,⟨⟨Z808,Z5350,Z808,Z808⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6806 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3771,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5417,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1802 43),(R (R Z6868 u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2664,(R Z7568 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z192,(R (R Z4428 u29 29) u93 93),Z192,Z192⟩,⟨(R Z1065 u23 23),Z5782,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1984,(R (R Z7000 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u113 Z2930 113),(R Z7699 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z366,(R (R Z4858 u29 29) u93 93),Z366,Z366⟩,⟨(R (R Z1306 u91 91) u93 93),Z6310,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46),(R Z7239 u30 30),(R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46),(R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5040,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1450,(R Z6594 u30 30),Z1450,Z1450⟩,⟨(R u49 Z2491 49),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,Z5487,Z930,Z930⟩,⟨Z1850,Z6913,Z1850,Z1850⟩,⟨Z2731,(R (R Z7596 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z247,(R (R Z4548 u29 29) u93 93),Z247,Z247⟩,⟨Z1114,(R (R Z6026 u64 64) u128 128),Z1114,Z1114⟩,⟨Z2020,(R (R Z7036 u64 64) u128 128),Z2020,Z2020⟩,⟨(R (R Z2996 u106 106) u124 124),Z7743,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z397,Z4924,Z397,Z397⟩,⟨Z1338,(R Z6356 u88 88),Z1338,Z1338⟩,⟨(R u107 Z2241 107),Z7270,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3339⟩,⟨⟨Z615,Z5237,Z615,Z615⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z6710 u64 64) u128 128),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2516 113),(R Z7424 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z996,Z5652,Z996,Z996⟩,⟨Z1884,(R (R Z6945 u64 64) u128 128),Z1884,Z1884⟩,⟨Z2780,(R (R Z7634 u30 30) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4740 u29 29) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1185 87),(R Z6134 u30 30),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2058,(R Z7139 u30 30),Z2058,Z2058⟩,⟨(R u45 Z3119 45),(R Z7785 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z4957,(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨Z1355,(R (R Z6460 u30 30) u88 88),Z1355,Z1355⟩,⟨(R u109 Z2321 109),(R (R Z7311 u16 16) u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3434⟩,⟨⟨(R Z746 u16 16),Z5280,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6770 u16 16) u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),Z7449,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3674⟩⟩,⟨⟨⟨Z174,Z4116,Z174,Z174⟩,⟨Z1019,(R (R Z5737 u29 29) u93 93),Z1019,Z1019⟩,⟨Z1943,(R (R Z6973 u30 30) u88 88),Z1943,Z1943⟩,⟨(R u120 Z2867 120),(R (R Z7658 u30 30) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z335,Z4798,Z335,Z335⟩,⟨Z1213,Z6222,Z1213,Z1213⟩,⟨Z2086,Z7200,Z2086,Z2086⟩,⟨Z3201,(R (R Z7839 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z5010 u29 29) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1414 27),Z6542,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7339 u16 16) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3489⟩,⟨⟨Z812,(R (R Z5366 u29 29) u93 93),Z812,Z812⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6820 u30 30) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7489 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28467 ok28467)
