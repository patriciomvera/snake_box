import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s17710 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144008871808598060) (lf 286725) (lf 286725)) (lf 16040468651) (lf 876579) (lf 107214463729692)) (node (node (lf 1155085) (lf 10738532360) (lf 1155085) (lf 1155085)) (lf 12953526425) (lf 7449976913) (lf 107214866645050)) (node (node (lf 1237015) (lf 7674674278363839266836) (lf 1237015) (lf 1237015)) (lf 125357748953282) (lf 3293443) (lf 7600896311467144855576)) (node (node (lf 10773348923200854310916) (lf 97868346441776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6510223439) (lf 3342667) (lf 139646433067036))) (node (node (node (lf 7158066364012550996100) (lf 98961684267060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 532529) (lf 7852564517) (lf 774706001822973982)) (node (node (lf 1171471) (lf 17180983304) (lf 1171471) (lf 1171471)) (lf 35738356244511) (lf 2007157) (lf 113262784528460)) (node (node (lf 10330573011789929414664) (lf 140749837697080) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 40136939708425) (lf 3391773) (lf 83569326850072)) (node (node (lf 12416491657) (lf 127555295051826) (lf 12416491657) (lf 12416491657)) (lf 696403) (lf 3375457) (lf 7084360459103108497438))) (node (node (node (lf 13221601413) (lf 927843783457488954) (lf 13221601413) (lf 13221601413)) (lf 31339638579237) (lf 860233) (lf 810742495423397932)) (node (node (lf 5435940873) (lf 101164465455116) (lf 5435940873) (lf 5435940873)) (lf 17114325179) (lf 7986913337) (lf 810731499300290584)) (node (node (lf 3959660571) (lf 127554355527716) (lf 3959660571) (lf 3959660571)) (lf 8560262138234951729288) (lf 3309863) (lf 94563100622876)) (node (node (lf 15772000427) (lf 130855037943876) (lf 15772000427) (lf 15772000427)) (lf 1777815) (lf 3539313) (lf 9371810767442782191646))) (node (node (node (lf 10268778631) (lf 1144019866924777536) (lf 10268778631) (lf 10268778631)) (lf 1098979476296204436) (lf 13429720636300764741676) (lf 837768491234181172)) (node (node (lf 29139004465171) (lf 9529769998) (lf 29139004465171) (lf 29139004465171)) (lf 106115288670369) (lf 14093884496544902529118) (lf 6641602569237720039448)) (node (node (lf 106113677910169) (lf 15972810790) (lf 106113677910169) (lf 106113677910169)) (lf 100949364644900102929465414) (lf 3473729) (lf 102260219002908)) (node (node (lf 11068532859376786243596) (lf 8560226103384309628990) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 14564270233) (lf 89620398440472) (lf 837764094328520748)))) (node (node (node (node (lf 1106053) (lf 7600896326860307644468) (lf 1106053) (lf 1106053)) (lf 12819193999) (lf 1876163) (lf 107215269134364)) (node (node (lf 1946263557) (lf 93467615510536) (lf 1946263557) (lf 1946263557)) (lf 12416622745) (lf 7449747505) (lf 1144021520219095098)) (node (node (lf 2080563219) (lf 127553281785876) (lf 2080563219) (lf 2080563219)) (lf 1630279) (lf 3211535) (lf 7379562404179991855128)) (node (node (lf 15369412773) (lf 114361021104176) (lf 15369412773) (lf 15369412773)) (lf 5436448841) (lf 3359055) (lf 139646433132572))) (node (node (node (lf 4630585349) (lf 9371873829932193398836) (lf 4630585349) (lf 4630585349)) (lf 12953460909) (lf 15638241477) (lf 878300893987373086)) (node (node (lf 9961593097067773902854) (lf 7674512144379207122956) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1432213955031851066) (lf 7852564533) (lf 139648916504652)) (node (node (lf 88520954929289) (lf 2097312) (lf 88520954929289) (lf 88520954929289)) (lf 57729796874249) (lf 3408159) (lf 810734797835190300)) (node (node (lf 15637881009) (lf 127555697705016) (lf 15637881009) (lf 15637881009)) (lf 12544308436063486623764) (lf 3490145) (lf 810734799982854174))) (node (node (node (lf 1006706695) (lf 1144016568389992506) (lf 1006706695) (lf 1006706695)) (lf 64324987412517) (lf 1925227) (lf 900827139401121836)) (node (node (lf 5436219405) (lf 114358605185036) (lf 5436219405) (lf 5436219405)) (lf 17114325151) (lf 1693418338862694456) (lf 927825091356753944)) (node (node (lf 156132597514252) (lf 17181212708) (lf 156132597514252) (lf 156132597514252)) (lf 7181279307) (lf 3309867) (lf 1144008871808172060)) (node (node (lf 8633913990596238000266) (lf 129756331606096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 135254427353238) (lf 3424633) (lf 86867861733406))) (node (node (node (lf 110511187370117) (lf 109957605916744) (lf 110511187370117) (lf 110511187370117)) (lf 135252682408086) (lf 1957999) (lf 107214463926324)) (node (node (lf 46732801155093) (lf 114358739402766) (lf 46732801155093) (lf 46732801155093)) (lf 869299194036617376) (lf 141304358953199) (lf 774702704428941336)) (node (node (lf 105563922088088) (lf 96768432144426) (lf 105563922088088) (lf 105563922088088)) (lf 131405666967751) (lf 3178821) (lf 105558217064476)) (node (node (lf 130303739125925) (lf 8781695128555888640080) (lf 130303739125925) (lf 130303739125925)) (lf 1007643) (lf 878307490654584856) (lf 864785691555921964)))) (node (node (node (node (lf 1597573) (lf 7379562419573154644020) (lf 1597573) (lf 1597573)) (lf 104465417191566) (lf 1990851) (lf 10939432988)) (node (node (lf 42334217805837) (lf 1153022668803866632) (lf 42334217805837) (lf 42334217805837)) (lf 11585104751532957843482) (lf 7047094321) (lf 107215269298240)) (node (node (lf 10268893319) (lf 17181081620) (lf 10268893319) (lf 10268893319)) (lf 6912860231) (lf 3457297) (lf 9371810764144247308312)) (node (node (lf 161630826807302) (lf 17181311024) (lf 161630826807302) (lf 161630826807302)) (lf 6510223433) (lf 3391829) (lf 7084324430306089467934))) (node (node (node (lf 2483200005) (lf 864793388137316410) (lf 2483200005) (lf 2483200005)) (lf 11289920812058490978322) (lf 15906676901) (lf 900827138461597726)) (node (node (lf 10671480967) (lf 90169349013516) (lf 10671480967) (lf 10671480967)) (lf 1581247) (lf 134706416615604) (lf 113262784675918)) (node (node (lf 6789122479188201341064) (lf 93469494558756) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 114912455614601) (lf 3178789) (lf 86866519113756)) (node (node (lf 127555161325704) (lf 1153035866164822072) (lf 127555161325704) (lf 127555161325704)) (lf 680007) (lf 3228003) (lf 7379535385880762466334))) (node (node (node (lf 9597689991) (lf 9371846814931498893376) (lf 9597689991) (lf 9597689991)) (lf 64324987297813) (lf 7449960491) (lf 94563637682220)) (node (node (lf 1225023082331226124) (lf 134149814779916) (lf 1225023082331226124) (lf 1225023082331226124)) (lf 1441187619047669808) (lf 8255332411) (lf 6346391613663047041048)) (node (node (lf 10551960982613777399830) (lf 11408850982) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 42336231399437) (lf 3277113) (lf 927840484519739420)) (node (node (lf 59926672416811) (lf 130857453863016) (lf 59926672416811) (lf 59926672416811)) (lf 729173) (lf 3219847) (lf 7379508371979579588652))) (node (node (node (lf 1138699) (lf 139646433132620) (lf 1138699) (lf 1138699)) (lf 4362543157) (lf 69826438324303) (lf 1144013269854871604)) (node (node (lf 99516071190675) (lf 10738630676) (lf 99516071190675) (lf 99516071190675)) (lf 1614019) (lf 140754603131070) (lf 7084360455804573614104)) (node (node (lf 352291) (lf 104465013653546) (lf 352291) (lf 352291)) (lf 130855776862350) (lf 3293509) (lf 109956263641116)) (node (lf 130303739076749) (lf 1040479) (lf 83568521404440) (lf 9371846803936382615596)))) (node (node (node (node (lf 1204363) (lf 9371810779537410097204) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 7047258149) (lf 139648916504604)) (node (node (lf 94567463469188) (lf 127552476479496) (lf 94567463469188) (lf 94567463469188)) (lf 12752216242) (lf 1657384043480219696) (lf 109964249628744)) (node (node (lf 1253401) (lf 101165807632422) (lf 1253401) (lf 1253401)) (lf 15503794375) (lf 3375385) (lf 1143997876692156440)) (node (node (lf 1324114368157466630) (lf 1153035865627951152) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 14027440328) (lf 3359063) (lf 774706002963824670))) (node (node (node (lf 10000343173) (lf 9371810782835944980538) (lf 10000343173) (lf 10000343173)) (lf 12550824083) (lf 7047274535) (lf 107212987695134)) (node (node (lf 1006739465) (lf 7010528436916257636364) (lf 1006739465) (lf 1006739465)) (lf 1564859) (lf 974951) (lf 139651063988308)) (node (node (lf 7969822190145161560200) (lf 1153022670682914852) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 128107132035209) (lf 3326245) (lf 810742494416699420)) (node (node (lf 1400875) (lf 17181425726) (lf 1400875) (lf 1400875)) (lf 974871) (lf 3285391) (lf 7379562407478526738462))) (node (node (node (lf 1677795335) (lf 1144019866924712000) (lf 1677795335) (lf 1677795335)) (lf 134702322458773) (lf 16040943787) (lf 107213927219244)) (node (node (lf 3422724115) (lf 1153035863212032012) (lf 3422724115) (lf 3422724115)) (lf 175926222979120) (lf 2105581) (lf 711652309108768792)) (node (node (lf 87971601760398) (lf 12751192102) (lf 87971601760398) (lf 87971601760398)) (lf 59928551661581) (lf 3350935) (lf 864793387331960860)) (node (node (lf 26941055082509) (lf 134156257230956) (lf 26941055082509) (lf 26941055082509)) (lf 6510288921) (lf 3408255) (lf 810742497369554988))) (node (node (node (lf 2885804043) (lf 76974940848136) (lf 2885804043) (lf 2885804043)) (lf 12953526453) (lf 16040911055) (lf 900827140340645946)) (node (node (lf 98966248267922) (lf 6789194534027151147028) (lf 98966248267922) (lf 98966248267922)) (lf 55531042054213) (lf 3162371) (lf 810731501447970840)) (node (node (lf 1466531) (lf 129753781469226) (lf 1466531) (lf 1466531)) (lf 5436465229) (lf 3375433) (lf 1144024264971190300)) (node (lf 1062944631225090188) (lf 193520556818520) (lf 107212987154460) (lf 927836086876094508))))) (node (node (node (node (node (lf 90119) (lf 7084387492795500675124) (lf 90119) (lf 90119)) (lf 12819243151) (lf 106994141370981130044981282) (lf 102265520603164)) (node (node (lf 1946263563) (lf 90169080578056) (lf 1946263563) (lf 1946263563)) (lf 1515673) (lf 7449976881) (lf 107214866743354)) (node (node (lf 1677910035) (lf 8781478922788425629716) (lf 1677910035) (lf 1677910035)) (lf 1026930679425286276) (lf 3326211) (lf 837753099212242968)) (node (node (lf 10773348927598900822020) (lf 101166881374256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 6510223439) (lf 3391821) (lf 113255335444508))) (node (node (node (lf 872488965) (lf 98962489573428) (lf 872488965) (lf 872488965)) (lf 1450157) (lf 6778560549) (lf 878296495940796446)) (node (node (lf 2080497675) (lf 1153035862943596552) (lf 2080497675) (lf 2080497675)) (lf 69823350956091) (lf 7852679253) (lf 13086916684)) (node (node (lf 10330573028832560988180) (lf 12751994942) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 57729796874309) (lf 3440925) (lf 1143997876692221976)) (node (node (lf 15637880997) (lf 129754318340146) (lf 15637880997) (lf 15637880997)) (lf 64327135043605) (lf 3408225) (lf 7379508364282998194206))) (node (node (node (lf 11074183301) (lf 927843784262795322) (lf 11074183301) (lf 11074183301)) (lf 31339638579221) (lf 15638257865) (lf 878300894926897196)) (node (node (lf 5436219407) (lf 1153022669072302092) (lf 5436219407) (lf 5436219407)) (lf 140200551866527) (lf 7852597305) (lf 837753097467166744)) (node (node (lf 3959676955) (lf 129753378816036) (lf 3959676955) (lf 3959676955)) (lf 8560262142083443769480) (lf 3162411) (lf 927836086473162780)) (node (node (lf 102815948431499) (lf 134153572876356) (lf 102815948431499) (lf 102815948431499)) (lf 2023623) (lf 3252619) (lf 86867056361502))) (node (node (node (lf 110511187370119) (lf 1144019866924875840) (lf 110511187370119) (lf 110511187370119)) (lf 104465954128022) (lf 15906726061) (lf 878304193998700596)) (node (node (lf 46731190509587) (lf 93468018163726) (lf 46731190509587) (lf 46731190509587)) (lf 141300197695665) (lf 14093884496544902398014) (lf 6862963498122637312024)) (node (node (lf 10805821592) (lf 16375513126) (lf 10805821592) (lf 10805821592)) (lf 100948774286038799349235726) (lf 3506497) (lf 102261024309276)) (node (node (lf 97318390292621) (lf 8560226106682844512324) (lf 97318390292621) (lf 97318390292621)) (lf 14564262040) (lf 107212584484888) (lf 837764095133827116)))) (node (node (node (node (lf 1138821) (lf 837768492375031860) (lf 1138821) (lf 1138821)) (lf 16040583339) (lf 1892547) (lf 109964249595932)) (node (node (lf 3020136461) (lf 96766150443016) (lf 3020136461) (lf 3020136461)) (lf 1531963) (lf 7315726417) (lf 107215269232704)) (node (node (lf 2080563207) (lf 129752305074196) (lf 2080563207) (lf 2080563207)) (lf 5302198343) (lf 3293455) (lf 7600923333064909127704)) (node (node (lf 15369281669) (lf 127555160834096) (lf 15369281669) (lf 15369281669)) (lf 6510223437) (lf 3457359) (lf 139646433230876))) (node (node (node (lf 1409392645) (lf 98962489638964) (lf 1409392645) (lf 1409392645)) (lf 1466419) (lf 15638241445) (lf 837756396002107422)) (node (node (lf 10671480971) (lf 10738565132) (lf 10671480971) (lf 10671480971)) (lf 12953575611) (lf 7852433461) (lf 139646433067075)) (node (node (lf 88520954912905) (lf 140750240350270) (lf 88520954912905) (lf 88520954912905)) (lf 99135754527527676485877828) (lf 3473695) (lf 837756396002066460)) (node (node (lf 15637815433) (lf 129754720993336) (lf 15637815433) (lf 15637815433)) (lf 729159) (lf 3514795) (lf 810734800788160542))) (node (node (node (lf 2617319431) (lf 7600959383852160712768) (lf 2617319431) (lf 2617319431)) (lf 31339638464533) (lf 7449976939) (lf 94563100622883)) (node (node (lf 5436219401) (lf 127552744914956) (lf 5436219401) (lf 5436219401)) (lf 17114325151) (lf 1693418338057388088) (lf 83568521084952)) (node (node (lf 156132597465100) (lf 7674728330355460833316) (lf 156132597465100) (lf 156132597465100)) (lf 5167996939) (lf 3506477) (lf 837768490630152220)) (node (node (lf 1417261) (lf 130855843250256) (lf 1417261) (lf 1417261)) (lf 1777753) (lf 3449251) (lf 1144001175227105310))) (node (node (node (lf 13490004101) (lf 1144024264971288648) (lf 13490004101) (lf 13490004101)) (lf 135252682358934) (lf 8523735147) (lf 927848737702264884)) (node (node (lf 46731190509573) (lf 127552879132686) (lf 46731190509573) (lf 46731190509573)) (lf 1153027620231119024) (lf 141304358953151) (lf 774702705234247704)) (node (node (lf 12886220952) (lf 97867943788586) (lf 12886220952) (lf 12886220952)) (lf 131405666967695) (lf 3195205) (lf 927847081589604380)) (node (node (lf 130303739125901) (lf 1153049061915164752) (lf 130303739125901) (lf 130303739125901)) (lf 12765696389844098957338) (lf 107212584878104) (lf 864785692092792876)))) (node (node (node (node (lf 1138823) (lf 7600923348458071916596) (lf 1138823) (lf 1138823)) (lf 130854635831466) (lf 8929278100447367282850) (lf 13086916636)) (node (node (lf 81000834017453136196747268) (lf 104462731952136) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 94905178124557991190806554) (lf 1657385143260479568) (lf 105564055797824)) (node (node (lf 1253527) (lf 1153052356423565332) (lf 1253527) (lf 1253527)) (lf 5302181895) (lf 3522833) (lf 927825091357147160)) (node (node (lf 161635054706722) (lf 7674701315354766327856) (lf 161635054706722) (lf 161635054706722)) (lf 6510223433) (lf 3424597) (lf 7379472335485979164702))) (node (node (node (lf 4630683653) (lf 7600923351756606799930) (lf 4630683653) (lf 4630683653)) (lf 12550840499) (lf 16443547845) (lf 107212987531294)) (node (node (lf 13892706439) (lf 7231862344203410636812) (lf 13892706439) (lf 13892706439)) (lf 12953575583) (lf 2023543) (lf 1144027568137027662)) (node (node (lf 7969822190145161576596) (lf 96768029491236) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 128107132035269) (lf 3195173) (lf 86867055984668)) (node (node (lf 127555698196616) (lf 1153052358839484472) (lf 127555698196616) (lf 127555698196616)) (lf 679959) (lf 3260771) (lf 837756397747126302))) (node (node (node (lf 10134560903) (lf 927847081589702720) (lf 10134560903) (lf 10134560903)) (lf 99517816152213) (lf 7181262891) (lf 107213927120940)) (node (node (lf 1225023082331226120) (lf 17181016076) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 175926223028280) (lf 8255266875) (lf 6641539518842936737816)) (node (node (lf 10551960982613777399822) (lf 11945787430) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 59928820162629) (lf 3391803) (lf 98961684070428)) (node (node (lf 24741897609229) (lf 134155988795496) (lf 24741897609229) (lf 24741897609229)) (lf 5973385241) (lf 3416479) (lf 810742496027377708))) (node (node (node (lf 1006739467) (lf 139646433230924) (lf 1006739467) (lf 1006739467)) (lf 3825639449) (lf 69826438291535) (lf 1144021519816441908)) (node (node (lf 99516071190661) (lf 140748226986004) (lf 99516071190661) (lf 99516071190661)) (lf 1630403) (lf 140204243271870) (lf 7379508360984463310872)) (node (node (lf 417827) (lf 107763548586026) (lf 417827) (lf 417827)) (lf 1712209) (lf 3342661) (lf 927851479636181020)) (node (lf 792728653582860428) (lf 778271) (lf 107212585041944) (lf 94563637755948)))) (node (node (node (node (lf 1335435) (lf 7600959377255090946100) (lf 1335435) (lf 1335435)) (lf 4362477613) (lf 7315693637) (lf 139651063988252)) (node (node (lf 11543879818) (lf 129751499767816) (lf 11543879818) (lf 11543879818)) (lf 12752216234) (lf 7852679219) (lf 109964249694280)) (node (node (lf 31337759301641) (lf 11812470832) (lf 31337759301641) (lf 31337759301641)) (lf 15503843527) (lf 3408153) (lf 927825091759816728)) (node (node (lf 12416589989) (lf 1153049059767681072) (lf 12416589989) (lf 12416589989)) (lf 1712334) (lf 3359067) (lf 774706003769131038))) (node (node (node (lf 13221568645) (lf 9371846811632964010042) (lf 13221568645) (lf 13221568645)) (lf 16308986035) (lf 7449927719) (lf 1144021518340046878)) (node (node (lf 3288457229) (lf 96766418878476) (lf 3288457229) (lf 3288457229)) (lf 12819325087) (lf 2023667) (lf 139648916504672)) (node (node (lf 2080612379) (lf 104464611000356) (lf 2080612379) (lf 2080612379)) (lf 8560262142083443769540) (lf 3162407) (lf 837764092583575580)) (node (node (lf 10994736873683535806474) (lf 114362363281476) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 103367511432038938879508502) (lf 3457393) (lf 864777994974527518))) (node (node (node (lf 1677795333) (lf 927847081992372288) (lf 1677795333) (lf 1677795333)) (lf 828761849185206420) (lf 1941613) (lf 1144008871808172067)) (node (node (lf 12013707411) (lf 10738581518) (lf 12013707411) (lf 12013707411)) (lf 106115691323553) (lf 2007277) (lf 711652309645639704)) (node (node (lf 104464343359638) (lf 13153894438) (lf 104464343359638) (lf 104464343359638)) (lf 12248998395249496195084) (lf 3375425) (lf 900822184887795740)) (node (node (lf 59926672416805) (lf 17181802604) (lf 59926672416805) (lf 59926672416805)) (lf 729161) (lf 3441023) (lf 9371756731943835041836))) (node (node (node (lf 9597722763) (lf 7231754255613330292744) (lf 9597722763) (lf 9597722763)) (lf 1515701) (lf 17114718415) (lf 107214866579514)) (node (node (lf 810731505810817156) (lf 96766955749396) (lf 810731505810817156) (lf 810731505810817156)) (lf 97926681079912863791333380) (lf 3195139) (lf 810731502253277208)) (node (node (lf 1351717) (lf 130853293113386) (lf 1351717) (lf 1351717)) (lf 5436465229) (lf 3424585) (lf 113254932774940)) (node (lf 1062946280693858444) (lf 193520556818512) (lf 94568939094044) (lf 927836087681400876))))) (node (node (node (node (node (lf 286731) (lf 7379535397975390371892) (lf 286731) (lf 286731)) (lf 16040583345) (lf 1925349) (lf 107214866432028)) (node (node (lf 3020005387) (lf 7231862342004387381256) (lf 3020005387) (lf 3020005387)) (lf 12953526453) (lf 7449944145) (lf 1144016568389681187)) (node (node (lf 2080579607) (lf 1153022669609173012) (lf 2080579607) (lf 2080579607)) (lf 1026930679425286276) (lf 3293449) (lf 837753100017549336)) (node (node (lf 12148121765) (lf 104465416306736) (lf 12148121765) (lf 12148121765)) (lf 663631) (lf 3490125) (lf 113256140750876))) (node (node (node (lf 1409359877) (lf 1144013269854945332) (lf 1409359877) (lf 1409359877)) (lf 12953460909) (lf 15906709733) (lf 810734797835231262)) (node (node (lf 2080497671) (lf 78074720927756) (lf 2080497671) (lf 2080497671)) (lf 69823350956063) (lf 7852679221) (lf 13087014988)) (node (node (lf 10330573028832560988168) (lf 13959954512) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 44535120437257) (lf 3522845) (lf 1143997876692320280)) (node (node (lf 15637717129) (lf 134152364916786) (lf 15637717129) (lf 15637717129)) (lf 12544308436063486623812) (lf 3440993) (lf 810734799445983262))) (node (node (node (lf 13221666949) (lf 102261024522298) (lf 13221666949) (lf 13221666949)) (lf 64325255864371) (lf 15638241481) (lf 837764092583575587)) (node (node (lf 3288440841) (lf 104463000387596) (lf 3288440841) (lf 3288440841)) (lf 1564831) (lf 1693418338862825560) (lf 864774695634042904)) (node (node (lf 1279038238836817932) (lf 130852890460196) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 8560262142083443753096) (lf 3195179) (lf 94563637493788)) (node (node (lf 12550758539) (lf 17181474884) (lf 12550758539) (lf 12550758539)) (lf 1630359) (lf 3375481) (lf 86867861667870))) (node (node (node (lf 13490004103) (lf 109956800544840) (lf 13490004103) (lf 13490004103)) (lf 135252682408114) (lf 15906676909) (lf 864790095440904244)) (node (node (lf 29139004497941) (lf 96766553096206) (lf 29139004497941) (lf 29139004497941)) (lf 141300197695649) (lf 14093884496544365527102) (lf 7084324427007554584600)) (node (node (lf 105563922088088) (lf 2097190) (lf 105563922088088) (lf 105563922088088)) (lf 100949364644900102929465358) (lf 3522881) (lf 1144016568389681180)) (node (node (lf 130304007577771) (lf 8707800059272789360708) (lf 130304007577771) (lf 130304007577771)) (lf 1007691) (lf 878288798956634136) (lf 9371783753541599313964)))) (node (node (node (node (lf 1204357) (lf 837768493180338228) (lf 1204357) (lf 1204357)) (lf 16040419471) (lf 1990891) (lf 13086851100)) (node (node (lf 5167620109) (lf 97865662087176) (lf 5167620109) (lf 5167620109)) (lf 34638576115755) (lf 7315726385) (lf 927848738507571264)) (node (node (lf 10268893331) (lf 130851816718356) (lf 10268893331) (lf 10268893331)) (lf 6912811079) (lf 3375377) (lf 864774696976515096)) (node (node (lf 125906229502117) (lf 129754184122416) (lf 125906229502117) (lf 125906229502117)) (lf 6510223437) (lf 3539279) (lf 6641602572536254922782))) (node (node (node (lf 2483134469) (lf 1144013269855109172) (lf 2483134469) (lf 2483134469)) (lf 63225878437907) (lf 16443613413) (lf 878304192522305566)) (node (node (lf 113810124955787) (lf 936836692819181580) (lf 113810124955787) (lf 113810124955787)) (lf 12953575611) (lf 16443662517) (lf 139651063988300)) (node (node (lf 119307817394325) (lf 765702099425345572) (lf 119307817394325) (lf 119307817394325)) (lf 99135754527527676485877768) (lf 3490079) (lf 864777994168942620)) (node (node (lf 101166882259080) (lf 134152767569976) (lf 101166882259080) (lf 101166882259080)) (lf 974937) (lf 3539297) (lf 9371756724247253647390))) (node (node (node (lf 4764803079) (lf 900825484228100160) (lf 4764803079) (lf 4764803079)) (lf 64325255864357) (lf 7315742763) (lf 927848737165393964)) (node (node (lf 1225005487863463944) (lf 129751768203276) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 1581121) (lf 1693417238545760312) (lf 83569326391320)) (node (node (lf 1302559) (lf 8707800041680603316260) (lf 1302559) (lf 1302559)) (lf 5302214667) (lf 3195187) (lf 864790088797028380)) (node (node (lf 26941055131685) (lf 17181573200) (lf 26941055131685) (lf 26941055131685)) (lf 6510288981) (lf 3506553) (lf 1144001175227203614))) (node (node (node (lf 13490135177) (lf 113255335444556) (lf 13490135177) (lf 13490135177)) (lf 1515577) (lf 8523735143) (lf 107214464090164)) (node (node (lf 46732801187861) (lf 129751902421006) (lf 46732801187861) (lf 46732801187861)) (lf 565315) (lf 141304358887615) (lf 9371720692151699734552)) (node (node (lf 303139) (lf 101166478721066) (lf 303139) (lf 303139)) (lf 114363102445710) (lf 3227973) (lf 105559559241756)) (node (node (lf 97318390243469) (lf 1153051260938453072) (lf 97318390243469) (lf 97318390243469)) (lf 794719) (lf 927848735823216664) (lf 864785692898099244)))) (node (node (node (node (lf 1204359) (lf 864790090139303988) (lf 1204359) (lf 1204359)) (lf 1071961176731369614) (lf 1876069) (lf 10939531292)) (node (node (lf 94567463469188) (lf 107761266884616) (lf 94567463469188) (lf 94567463469188)) (lf 105015911276715) (lf 1657385143260282928) (lf 107215269396544)) (node (node (lf 10671546515) (lf 828752502127525924) (lf 10671546515) (lf 10671546515)) (lf 98531217785703672605851654) (lf 3195157) (lf 83568521478168)) (node (node (lf 1324114368157466630) (lf 8560226095687728234544) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 663625) (lf 3490133) (lf 774706002426953758))) (node (node (node (lf 4630814725) (lf 864793388674187322) (lf 4630814725) (lf 4630814725)) (lf 12148170899) (lf 16443547813) (lf 927848736225869854)) (node (node (lf 13892837519) (lf 9395552268) (lf 13892837519) (lf 13892837519)) (lf 17114341567) (lf 974963) (lf 10939531348)) (node (node (lf 7969822186296669536392) (lf 97867541135396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 114912455598217) (lf 3227941) (lf 86867861291036)) (node (node (lf 127555698294920) (lf 107764890763326) (lf 127555698294920) (lf 127555698294920)) (lf 974919) (lf 3309923) (lf 837756398552432670))) (node (node (node (lf 891795199122014343) (lf 105558754033728) (lf 891795199122014343) (lf 891795199122014343)) (lf 134702322573477) (lf 16040960235) (lf 94564442800163)) (node (node (lf 1225023082331209736) (lf 7674728317161321299980) (lf 1225023082331209736) (lf 1225023082331209736)) (lf 175926223028272) (lf 17248985325) (lf 6862900447727854010392)) (node (node (lf 10551960982613777367054) (lf 12348489766) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 44535388872717) (lf 3506491) (lf 98962489376796)) (node (node (lf 59926403964965) (lf 17181769832) (lf 59926403964965) (lf 59926403964965)) (lf 6510288969) (lf 3359103) (lf 7600869300864496861228))) (node (node (node (lf 2885787659) (lf 113256140800078) (lf 2885787659) (lf 2885787659)) (lf 4362543129) (lf 17114718443) (lf 864793393975787578)) (node (node (lf 810731505810817156) (lf 90169885884436) (lf 810731505810817156) (lf 810731505810817156)) (lf 1613893) (lf 17249067201) (lf 810731500911099928)) (node (node (lf 1351843) (lf 114360618450986) (lf 1351843) (lf 1351843)) (lf 44535523156041) (lf 3227975) (lf 109956800512028)) (node (lf 1062946280693907620) (lf 1585320401457315920) (lf 1144021517937393688) (lf 94564443062316)))) (node (node (node (node (lf 1597579) (lf 9371846808334429126708) (lf 1597579) (lf 1597579)) (lf 4362477613) (lf 7315693605) (lf 774706000279396382)) (node (node (lf 94567463469188) (lf 130851011411976) (lf 94567463469188) (lf 94567463469188)) (lf 104466155454634) (lf 16443662515) (lf 109964249792584)) (node (node (lf 31337759285257) (lf 140749300826160) (lf 31337759285257) (lf 31337759285257)) (lf 13893165191) (lf 3424537) (lf 927825092565123096)) (node (node (lf 11879620745) (lf 101167015591986) (lf 11879620745) (lf 11879620745)) (lf 14027440328) (lf 3391835) (lf 9371720695450234617886))) (node (node (node (lf 10000375941) (lf 102260219150394) (lf 10000375941) (lf 10000375941)) (lf 8929061900174174208146) (lf 1908841) (lf 810742494416699427)) (node (node (lf 5435940877) (lf 7674638245168773726220) (lf 5435940877) (lf 5435940877)) (lf 17114325179) (lf 2089207) (lf 139651063988320)) (node (node (lf 1946378259) (lf 107763145932836) (lf 1946378259) (lf 1946378259)) (lf 7969930299079227113608) (lf 3211559) (lf 864785690750451740)) (node (node (lf 10994736881380117200906) (lf 127556503011396) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1777863) (lf 3482023) (lf 864777995511398430))) (node (node (node (lf 4899151881) (lf 927847082797678656) (lf 4899151881) (lf 4899151881)) (lf 1098979476296319140) (lf 7315693613) (lf 1144021519279570988)) (node (node (lf 97866602414227) (lf 936836692953399310) (lf 97866602414227) (lf 97866602414227)) (lf 141300197744817) (lf 17181868268) (lf 711652310450946072)) (node (node (lf 855771900802154638) (lf 15570108454) (lf 855771900802154638) (lf 855771900802154638)) (lf 12249124497688531386380) (lf 3408193) (lf 102259682131996)) (node (node (lf 59926672416781) (lf 17181818990) (lf 59926672416781) (lf 59926672416781)) (lf 5973286937) (lf 3473791) (lf 7084387488397454164012))) (node (node (node (lf 11476770955) (lf 78074452492296) (lf 11476770955) (lf 11476770955)) (lf 12416622745) (lf 1144045712696983758) (lf 927848738104918074)) (node (node (lf 98966046916740) (lf 97866467393556) (lf 98966046916740) (lf 98966046916740)) (lf 97926681115941660810297348) (lf 3227907) (lf 9371756720948718764056)) (node (node (lf 10773132750418740527108) (lf 134151828045866) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 53331750412361) (lf 3162443) (lf 5637767196)) (node (lf 12819243179) (lf 942181) (lf 107213926793244) (lf 94564443127852))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837768491838160948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040468623) (lf 1990885) (lf 105564055535644)) (node (node (lf 42333143932939) (lf 9127116808) (lf 42333143932939) (lf 42333143932939)) (lf 106115288703129) (lf 7449944113) (lf 1144016568389754938)) (node (node (lf 1677910023) (lf 107762072190996) (lf 1677910023) (lf 1677910023)) (lf 125357547602052) (lf 3244301) (lf 9371783742546483036184)) (node (node (lf 12148056197) (lf 107763951239216) (lf 12148056197) (lf 12148056197)) (lf 53331750395977) (lf 3539277) (lf 6443139100))) (node (node (node (lf 2483101701) (lf 927840485727911988) (lf 2483101701) (lf 2483101701)) (lf 1581233) (lf 16443580645) (lf 810734798842003486)) (node (node (lf 5301854223) (lf 81373255860236) (lf 5301854223) (lf 5301854223)) (lf 69823216705567) (lf 7852564565) (lf 139646433067043)) (node (node (lf 10330573028832560971784) (lf 15839002732) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 57729259970569) (lf 3359007) (lf 774706000279355420)) (node (node (lf 12416589961) (lf 107764488110136) (lf 12416589961) (lf 12416589961)) (lf 12544182333624451366932) (lf 3473761) (lf 7600869293167915466782))) (node (node (node (lf 13221798021) (lf 1144016568389894202) (lf 13221798021) (lf 13221798021)) (lf 29140480991253) (lf 128108541542600) (lf 878304193461829676)) (node (node (lf 5435924489) (lf 107761535320076) (lf 5435924489) (lf 5435924489)) (lf 2089151) (lf 1693418338862825528) (lf 900803493189877784)) (node (node (lf 156132597514260) (lf 134151425392676) (lf 156132597514260) (lf 156132597514260)) (lf 5302231115) (lf 3244331) (lf 94564442800156)) (node (node (lf 15772115115) (lf 127557308317776) (lf 15772115115) (lf 15772115115)) (lf 2023575) (lf 3408249) (lf 1144001175227039774))) (node (node (node (lf 10268778629) (lf 9371873840927309676616) (lf 10268778629) (lf 10268778629)) (lf 1107989974287270038) (lf 130307833233580) (lf 878307492533633076)) (node (node (lf 46731190542357) (lf 107761669537806) (lf 46731190542357) (lf 46731190542357)) (lf 141300197630113) (lf 14093884494345342271550) (lf 7600833261072361553944)) (node (node (lf 12886220958) (lf 140751447654438) (lf 12886220958) (lf 12886220958)) (lf 100949364644900102929432590) (lf 3547567) (lf 900825483422728220)) (node (node (lf 95119232770189) (lf 1153035866970128452) (lf 95119232770189) (lf 95119232770189)) (lf 614427) (lf 878304192119652376) (lf 7379562415175108132908)))) (node (node (node (node (lf 1335429) (lf 9371783757939645825076) (lf 1335429) (lf 1335429)) (lf 16040583311) (lf 1925315) (lf 113262784528412)) (node (node (lf 5167751181) (lf 101164197019656) (lf 5167751181) (lf 5167751181)) (lf 11585104751532957909018) (lf 7315529777) (lf 105564055699520)) (node (node (lf 10671562903) (lf 134150351650836) (lf 10671562903) (lf 10671562903)) (lf 4899528711) (lf 3408145) (lf 864774697781821464)) (node (node (lf 8412526040113556504708) (lf 134152230699056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 663629) (lf 3375445) (lf 6862963501421172195358))) (node (node (node (lf 4630618117) (lf 7379562422871689527354) (lf 4630618117) (lf 4630618117)) (lf 11289920815357093109794) (lf 15906676933) (lf 878307491057238046)) (node (node (lf 13892706443) (lf 140748226920460) (lf 13892706443) (lf 13892706443)) (lf 106115691405471) (lf 16443547829) (lf 113262784577614)) (node (node (lf 119307817394313) (lf 11006165028) (lf 119307817394313) (lf 119307817394313)) (lf 99135754527527676485861384) (lf 3522847) (lf 900806791724777500)) (node (node (lf 127555698294948) (lf 17181376568) (lf 127555698294948) (lf 127555698294948)) (lf 729111) (lf 3195235) (lf 7084387480700872769566))) (node (node (node (lf 2617368583) (lf 900825485033406528) (lf 2617368583) (lf 2617368583)) (lf 64325255864341) (lf 7449960523) (lf 94563637493795)) (node (node (lf 1225023080049508360) (lf 130851279847436) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 35738356228145) (lf 8523833403) (lf 1143997876691763224)) (node (node (lf 10551960965571011592206) (lf 1153035864822644772) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 99740291179273090748661770) (lf 3211577) (lf 98961147199516)) (node (node (lf 26941055131661) (lf 129757942218856) (lf 26941055131661) (lf 26941055131661)) (lf 5973385289) (lf 3187075) (lf 7084360466799689891884))) (node (node (node (lf 900803497552822404) (lf 6443139148) (lf 900803497552822404) (lf 900803497552822404)) (lf 35737953542169) (lf 8523735119) (lf 1144013269854748707)) (node (node (lf 83418980840616371656237060) (lf 17181032462) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 614467) (lf 140754603131118) (lf 6862999526919656341528)) (node (node (lf 319523) (lf 1153022671085568042) (lf 319523) (lf 319523)) (lf 130855844044942) (lf 3260741) (lf 1144019866924613660)) (node (node (lf 130304007577741) (lf 1153052360450097232) (lf 130304007577741) (lf 130304007577741)) (lf 778319) (lf 83568521142296) (lf 9371810775139363586092)))) (node (node (node (node (lf 1597575) (lf 864790090944610356) (lf 1597575) (lf 1597575)) (lf 130854635831438) (lf 7047258181) (lf 13087014940)) (node (node (lf 9463480452) (lf 114358336749576) (lf 9463480452) (lf 9463480452)) (lf 104466155454634) (lf 1657385142991847472) (lf 1144021520621748288)) (node (node (lf 1302679) (lf 11007164452) (lf 1302679) (lf 1302679)) (lf 13893181639) (lf 3277077) (lf 83569326784536)) (node (node (lf 1324114368157466630) (lf 8781587024572645507120) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 794705) (lf 3539285) (lf 7600833264370896437278))) (node (node (node (lf 9463472261) (lf 864793389479493690) (lf 9463472261) (lf 9463472261)) (lf 16308936883) (lf 15369543845) (lf 107212987596830)) (node (node (lf 927828394254614662) (lf 93467883945996) (lf 927828394254614662) (lf 927828394254614662)) (lf 12953575583) (lf 1040503) (lf 13087014996)) (node (node (lf 7969822190145161576584) (lf 101166076067876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 128106595131529) (lf 3309861) (lf 1144001175226662940)) (node (node (lf 1044936280432214152) (lf 127556100358206) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 581655) (lf 3309933) (lf 9371783745845017919518))) (node (node (node (lf 1122313) (lf 105559559340096) (lf 1122313) (lf 1122313)) (lf 134702322573461) (lf 15906726059) (lf 94564442988588)) (node (node (lf 1204243) (lf 8560226075896518934540) (lf 1204243) (lf 1204243)) (lf 1441187619047669808) (lf 2105589) (lf 7084261376612771282968)) (node (node (lf 105014166282383) (lf 140749836845094) (lf 105014166282383) (lf 105014166282383)) (lf 59928820162573) (lf 3244351) (lf 1144013269854748700)) (node (node (lf 59926403964941) (lf 130857722298476) (lf 59926403964941) (lf 59926403964941)) (lf 794713) (lf 3383707) (lf 810742496564248620))) (node (node (node (lf 5033271307) (lf 139646433230932) (lf 5033271307) (lf 5033271307)) (lf 1405158271937314840) (lf 17114718439) (lf 878307492936286266)) (node (node (lf 83572884127876) (lf 93468420816916) (lf 83572884127876) (lf 83572884127876)) (lf 46734412161093) (lf 17249059008) (lf 7600869289869380583448)) (node (node (lf 1400995) (lf 127554758180906) (lf 1400995) (lf 1400995)) (lf 53331750412365) (lf 3293511) (lf 109957605818396)) (node (lf 1062946280693907596) (lf 1585320401457315920) (lf 89620801110044) (lf 1144008871808434220)))) (node (node (node (node (lf 1597587) (lf 927840484519936052) (lf 1597587) (lf 1597587)) (lf 401453) (lf 7852564549) (lf 774708756708950046)) (node (node (lf 11543879812) (lf 134149546344456) (lf 11543879812) (lf 11543879812)) (lf 1564735) (lf 135256306770098) (lf 1144024269602144328)) (node (node (lf 10330428896601853558792) (lf 12349341752) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1646665) (lf 3375389) (lf 9371873814539030609944)) (node (node (lf 15637815461) (lf 107764085456946) (lf 15637815461) (lf 15637815461)) (lf 1712328) (lf 3318163) (lf 6862999530218191224862))) (node (node (node (lf 11074117765) (lf 1144016568389828666) (lf 11074117765) (lf 11074117765)) (lf 1482805) (lf 860263) (lf 810742501865848876)) (node (node (lf 3288457225) (lf 97865930522636) (lf 3288457225) (lf 3288457225)) (lf 12819325087) (lf 2023655) (lf 774702701744455704)) (node (node (lf 1946378251) (lf 114360215797796) (lf 1946378251) (lf 1946378251)) (lf 8560226109437932765320) (lf 3227943) (lf 900814488306286620)) (node (node (lf 12550774955) (lf 129755526299716) (lf 12550774955) (lf 12550774955)) (lf 2023641) (lf 3506545) (lf 864777996316704798))) (node (node (node (lf 9740205143286557491204) (lf 105559559405632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1098979476296319124) (lf 7315497005) (lf 837768490630152227)) (node (node (lf 1220629) (lf 90169483231246) (lf 1220629) (lf 1220629)) (lf 141300197744801) (lf 2089087) (lf 9371657641756916432920)) (node (node (lf 104464276177038) (lf 15838576678) (lf 104464276177038) (lf 104464276177038)) (lf 1695823) (lf 3440961) (lf 927843783054671900)) (node (node (lf 59926403915789) (lf 17181868148) (lf 59926403915789) (lf 59926403915789)) (lf 729113) (lf 3506559) (lf 7379535393577343860780))) (node (node (node (lf 11476787339) (lf 81372987424776) (lf 11476787339) (lf 11476787339)) (lf 1581241) (lf 7449976937) (lf 102265520816186)) (node (node (lf 98966248267908) (lf 101165002326036) (lf 98966248267908) (lf 98966248267908)) (lf 97926681115943859833552900) (lf 3252619) (lf 7084387477402337886232)) (node (node (lf 10773348927599370608674) (lf 17181261866) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 5436465225) (lf 3244363) (lf 6443073564)) (node (lf 11879669903) (lf 876647) (lf 98966985670684) (lf 1144008871808499756))))))
set_option maxRecDepth 524288 in
private def p17710 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd9e1f7836686c30fbc1b0436587de0d920c1c16d030505f60b6817c862b170c18a44fd8b8613f22bfc5d10afd13ee2e884fa8ad717442b545158ba21452299c5d10a6514462de85108b03172c2e4457d8ba615f22bac5d30b050fae2eb83ea8ab315642ba45738ab215ca281c59f0a05142e2cf850a8a0b167c28245178b72145a1a7c5cf069d13e62e784f8880716d4201457f8b5e100a1f5c59b07d515f62ce83ea869f15f41a745778afe0d3a2bac581069d0c562ba83148a0715dc18a40078a06001a27ec4fd000d2b7e25b8a9d899e050c54e4add8872066253ec3ed14f905461f9815095b70f641fbc3ed07ed2b6600c823c89cf0fc42734a1580662852517c171145d24b621a892c942f05e450b453f84aa14fa0c7c175031d0c06178830086070bc418141c982ee072211ec17904792a6615d8a9889e30ad42784ad78102035253cc117058a057a07dc47b06e1005600a80fa87eb0f641f6812514f20fd256ac2c914a109461278251126d099e15d811704cd2b4e0898a108b570e5419645858b561612568c79101be2b3e09d814687f30fb41fc4a6d94da047a566c3f3020a0542565c0e714dd28ee1c8849685a328ec168457b8b9615ea564ca79023d159e2d68a6f0a4b159c2924a4f87e2133c5274ac7899617142eac5d707e217542714a49899e0504153813994920ebc1d68138958b12f42348ac3858e13ca560c3d7099e0a9c52442cb8596056a1d3c3a1074d2afe1c688d88abf03942af82d895230fcc5484abd8ab60b6255dc3b909952ae6521855c956f0c2c1964ab585ee0caa559c0ed028d164e07685928a03001c2cf850094730af451c4ab18572059c495488582760fcc4424a9384660ae45494aaf8742037c1d448ad8fd2026c046838d115922be45787e8955b168c290c5d30a420522507c113141d165608983c88b1316ac2ca45138ace144a093c5d70b11047e09383af023d2aae1f481468abf048c28e855e95530e841e880ed09560ea2553c08d06f6034252cc3ed150629644fc45bb8b7a16ea552c7e9011a052a51cc23314712a2e1f68a8a95470aec550c117153f05ac0ad4a8587a62a122d4c46f092d158e2d485ab0ac60b62545ca8b150528fe0738146947b0fcc51f4a3984fa28e2169c2a1020a0b4c51e8a4c953b0a9c09cc3f102712a6e2e384c89533045c0af4a9788820cb22d9c1410b652a56046814494830f5c4f884ab14812a4e13e826284cb03b4255859284c7098c1e38264827304e40a844f1897a13d42784a35857a28d2527c4b70546293a548c151147a0b5a547ca3b05a929161f68a451505171e2c885c6951b09c42ccc4ab0991154e2e985528777175c2cc83ba9517296416b45658ace1592544c5dd0b1716f42c54a8784420b62542c0e7024522be04d808d115d2a0e1eb83f895030f6c53fc441099516ce07281468aa3154420185b90b6529f61ea839307ed2996157815a8a4f156c2b185d70b56149c2d48a6502a1221644281050b5a0544297c5670a5d29ee1ec8885024629e62d2851d8b96147253bc5630b5616a41fc4a3f947e054251dca3b0ba929d615f815a94bf297c2934a738b5616a2538c455032529be0a0814694db051c535ca430a3529a60828a4c94cf149c2eb855b05a929961d783f888ef11d423b84128b270e842c94a6384660a5a530c233053129261f88a4894bf175c2d04a5d85662942524c3f90b42175c29385d51491296e1698a598b5216ac2b14a578b4229562eb85d494a70aec528c11702b5293e27185d50bae156c1694a4d87e60a840a1815094970e841e683a9141a27c2524c1510772138a2c9c3a90b26172c2918146948f044c099452d8b5614b2522ca05028d290e2e98520948313242e6c5a90b56173251fc2d3147b149c51dc5d70ab528e608984bd04cd060601a8180946f09d41ef8124946b12f42784a338382104a518c07d0129064e2128466813f10ec0c9409b8136002c04f425782f2095a517c45108c1095e06d8257142d153e29985d10a9d118603c81ba832705b40c9444b88961182516c5430a6115c62cf8570945714ec2984a298446119a513c41d10f5289606d804501f9288e2a384ff032913e627c8006944305bc21d8192845f05bc11744fb89f6001a50ac2ed083e0e8c17f430785e20c1a29fc175142914ee2e7853a89ff13fc29f4a1f8a7a15162e88544860b0bc40238437060928760b781928a87173c2a1454d8ba2153250dc3c104d12866283856d8b8615b250bc49d047906660b781988a6b170c29a4a15886a127411e800d031d16c627f85b1080506560b8804f0329284e2eb8526925b127412a84b0832f012c0cb442b836a06b421584468f4711043d143bd82de05b40b8892c868b01f40f18094832f10e40cb433f868a0ef419f44eb89d613da508c3e10269283e1f08136941b168c2c8c5d30b21282e1d38a09828a164c2e58522940f05141fb8a058a42174c2d14215837e088c10a4a03837e0a6a500c4bd09e6083414d49ff8a4e175c28c49fd87e6050c26781530273138c29685ab0bbd04c609c83c1026127ee08a815e884f109c22349f984e20b4a4fbc221071e0234068446588c6119420949f5890a12044e749f3851204d24f8c3ed079a0fe2459c3ed110b0e5c1fac3d907e921ee0b681808047008c016802710f5008e45980231109) (q (ReplayFast.packedGroup 6 0x11a423786e7016a0dc41e18268800b09e45904001826e13c45918b1301ce058c13f80010caa195c40084b700d609cc3ec8b2d0fc601642ec8a430b220ea425184a7098600141db8103020e046c0034059899e0acc270846908de089c59987fa800f01640a083f1028a01dc04480070af216aa02cc14107e20e9c2d7858f0b2e02242928b2e800b039c00284cf0742048402c805d00fe147c537407f87e229541dd84e108de11b4281406b896e039c54d84ab00d61f6459687e280d7050425b83f10cae195407384a3094e0014091811f0206041c02b805b00ba01ac0a28b2f000e163c1d3406b8a4627f421e804d844e06d2002c4cf02820fc41d085190a3629541f58a4309c216c40a24001826e2c8c58984f102c609fc08b82b301ce27c42d185a50b2216042bd851d074e0bd4554800115322cb414d82990c8618fc03f823b04721b943e880b1038e09a40108443077e0f0c03583408003039c4f885a30b220ea41d3841f094610fc26184c105da16b428985a50a3a15ec2c08a430b4229541f68117026e0acc1d0844b009a040c083811b062a05042678077028a0fac2708001000a1004046846f0dca15b218ac645072e051c201815f01122c0a026c0e713e2168c2c883a9074e107c17685a50a3a290c2d08a5507da0e8409083bb00520c8402685590282133c0a283eb09c20234041846f08da11ac18a85768ab3290c322814708070fa409e840308da1382225c0e713e2168c2c883a9074e107c2d385bb0b4a14742bd858114861f941cb86e502820514044808d05f615c42db844b018a048408181070ab1112e24c844b092d10fe4f885a30b222aa417685a50a3a290c2d08a5507da039c09b85b9023e27f41dc8103020e00a4220843f0c962cb43ed863d0ae5192e1768a550ab2196c0a08077028a0234325465b8c8a15ce0a3840387d204fc270850108051566176865b0fca05040a28007811a020c17d8573000d0d4601f809480ef0bb452a83a10282133c0a283eb09c200bc03b83510ab12cce05a8216966301fc01045b1811a020c237846d08d616c42bb4b2f94aa0e840a084cf028a0fac270808d01061566237846b0ab12cb61598b2b84f216f2594c56905f5100e2358402964f281445946e5872e1b922b6c56d05f52c9615a826896471d1c09b84f116261afc3a2874913e216842d18a550b22058c159811716460ea4074873914c22c92591c11705662c8c592c73b096e133c270846f0e7a1d0a591c2ab0e8a29842558738888b089c0d74065836a019403580208887110c222841296430aac2de456d8ada15da58fc4030ae20bea58ec11704d11f7605387dd06c92c6e0e3829a9633029c0a74b17844e0baa58ac2b105d52c4e58986e907b21ff2589c3d3079a1baa29cc5730a712c46050829f02b92b8e09d815095c316142ef4ad38b8e13123e7c7cf029d2a9e553848306b92b461d1832e954b28141fc48d780da0a0c56945cb87ca0d721e3c5810af6172a099c3c70265235618585c28fdb0f341c382f715c11fae57183a88fd3057c055c0ab016200821a5c34b0692281a3f3ca5f07ed1cf605a815e86030d9c05f8496826f1cf43f681370fce0e443f584410fd20e7c04d82f7011a235c18088d48ab315640034437886e0c1a457c58b0b4d1f3e1db836285970ddc2e1413785960f843f687eb079a1cf403683f90b46290c2c88aa90f9e0a2445781370262043c56848af85961fb41e683f90b46164455487cf0512290c0368167021e284406f8aa4915b11bc3f7c36706ca0edc3eec3e7029d1e4618b839a88ab115423342cb85961faa372c05d0fdd0b2e165873d02d613dc45742cb8dca1cf43f6839715b6169428e80e707b205ac3ee81210202041416587908fbb1fb4372873d01ce0e5c56d85a114aa05ac5888791115a1f741cd4b1195b6168450983d9020a04ec0a780b90b3d2c3e053858295372a6c1d44a8986c22a242704b0d897a2c2e16484f2961302840af4b05896e2c12557c4a1155d1f763ee82c9097a0dac2794b0784e6048c1dc84c8960b11bc2704b038142033a580c27b04d12bfe01e809495fb2aa42558a9a893f12ec11b849e95f70f942704af987d2138a57bc1c505352bd625b84e095e700e40374af1803203d23f7c3d908820cbc19683b7076a04841d184c48fbb045c0af8a99053e0b243ee87ef15df133c576c4b709c52bae1858362813b01ec04e4ae9820a04ec0a74ae7941a0e92572ca5707f12b8e2c885a307f12a0e2558a8295c30e9c2c885a307ed2b061f383629577106443d4a8387ee28341d44a7b822a037253bc29f02bd282e22d84dc940f1404201450388d6140c2014a0188520c0a4fec51d0b020f7c55d8a848b97172c26245d788820cba2e9c43d036917460238437031d173e2e683f68b970ed419545c98b420fda2e1c34706c116f61198262860310a4180455f84de157a2dcc3ed14f516d61f68a768a4f0fb429345af8742282a2cfc3ed140d16760a18ac08b370ae45004583854e27f20c0c423030111861f68a82846305bc230415387e6054a0c8c16f032105ce0b98230837705c40dd41bd82e206f217dc2ed05f50bf617682fc85ff0bb417f417f82da05fa1b1c3ef06c50ea61d083a8874b0e841d243fb87da0fea271c3f109c5053e1f9814e82ab0fcc0aa44e587e21392270c3f109c1) (ReplayFast.packedGroup 6 0x2ebe521855d150d2eb6152892b857224aa2c9c3d1095604ec2c94bab854a24aa5d4c4bd174f0af41b74ba585ee0f441d24ba3897a0af42794b0f82260a0c09a44af895e12b42094ac7896e2c3a147c4b702860a9c2678ac715da17642ed85530b021314122828e974309c45274b9f843a04325cec43d094213125cdc3891569161e1c7808f0b0e2e6212fc23304bd161e06885130b0d097e13d825e96df09ec5b741c1830a088c0d781f50382110a561c4bd15852e661c7808f08be0d725cbc223026d2c1e1118b06972b088c5b443b1876215f2277c4bd09dd07360e68948888f10942234b45942629545a24b93868e049c1f583b10b85091e49b899d048e23fa5c8c4090816111a54dc3d1153510de1348263097608f2023c047086d2b1e25b84cf054e2b1a5bec04316f92e3e0c28260971b036c11e4b8b897e12ec23244a5880e12925c4c44113d5041e0c2810694030ccc5004b8784fe2e1611382e896e708945b94b83820a2c625c0c22505d121a61e883db10d12dfe1bb83f696fb10c40c741c383860a6a5a4cb4909892a7625b8a9c862b09cc18a4b7b816600825bcc05716ef10f40264a1b877e286a5bac2a715dd2dce15882e8960f06140d74ae787ae0fe42d285810a3a2c1a3c8c3410f220cfa2e9c38705ee2b9c1fb436f88f613ca0e3c36f06e20c5c1cf41c589560ea2026c27f009904961ef81250996015c2e9406582ee089c0e381c5088601921e0c3bf07822d2a379c27104ea1bca54ec10515392dc65098a5516e12a4610d82d88bab050c1508a9085af12dc15282d71522156c1f485d496e30a945a2caed07d22b32168c2a305a22d5a4ffc2a1020a2d144ff8a3696df0ae42de4b6d87be09d426545858b0a16fa5b5c223030a2da419c81ae96d309ec0c281ac96cf0bcc1e4410d88be125206ec10d01b904ce1df813280ab044402a4987930e263c1d188fa885310a4183459987a21662308c5d90aa60a3a266c6110c260082263c4c7075a13325b2c2c7097a044c1418268951312dc267846f15110c561ef80e906292d3e14d81c501312bf608b82c502b90de6237837909292a0e1eb8a82845f115c5a74159848a08ba08ac11502b110d61278afc869f073421a42ef85de0d3a181c4330605299615d8a60830305b40c04403821e299212cc25908052d5e26782a315d9155614785550aa614b42ec8b5696c7299c0a94b6194fa0e442d385bb093129960b08a6486c30df4185836096bf133c24d4b5d93562764126894296b70a1c174458f86f2163a5acc06d05e20bcc1f08340962b089458a4b5782862d5615384e316a70ee40a84595897a16525a8caad162516ce56d8a050b652d3e0f28466969b1ab434f82f70d71048e13a81228f2b022c046879496970ae41344b49887a06ba52fc3fb14be054a5a3c05701a9065e0b78196968b050c56643fd838207d20b9c3fd02e52d0e22681ba968328ac59a4b3f80962c8a59ec07903752cee0258198967314c429d8a1c966f11440dd4b35809e2c8a597c04f03212c9e298853b03212c8e21d8198835f09ec0d74add809e2b72590c13b02892c5e25b858296270f341fb4b03955a0fea516ca2d037505664fd82df02b12bf6125894695c3009c43d4a7f805a21ea182c33506090d8e185837d06c5283e05a8a988b5f00dc2d74a0d87560edc1fb8a5f02a1126e1c0846f093613841d683b507ee22bc1b0449b8bba177c2c58a7306c20eac1fb4337917624cc0ef898c845f126c117403b807610a419b830283d3115c21881e908cd182e220860a803716ec2d3400f801e006c04a442f885e10cc26e4a0b932225240ec88d29317250446581d91315194632889488c9f282c32788b703aa22c2327c1d70c9d282e466894303a625e24fec1d7139126de220869c845308a417547f98ff20e441c586988ff31a741bf86b08e7b26dc14689768dcb144c2d6465b811a0352328c8d303a625fa327c1df1261173e2e784ca8c972c9c2d946458c86022c300463f807a03f22dcc08b0fc516de1c583f68b6301042d7c07b012d16ae1eb83910b9e29fa091c3df0245167e1f283608b1f0d1c237835d15c213821b6c15f078a0db22bcc425036115de08a815a8ae714e417d456d86d60e6a2acc34706c9146e1e88afc84cb0f441324519837e0a5a281c2b702b913060468148894b1034233444b841a13ca00ac015094a112c4b444a5839a076445b444b83a622ea00ac933002a24c221fc1cd03b625e221ac1d5131900560e788b08013002400a44038086100621a818e87e30f5c1e883df0e410f0e0b881cd030103e607c83f6862b12ac54d42f587be160428e84cb0772048a08fc2ad1405041e11481fa820701b41418a0e81ff05040a440f98baa1682058ca0d155101fe07f800d01f101de1c6808d0b3d01ae07385b880b709fc58b40598942282a000cb23026e2c4c00087fd07f2168452a84f10ffe12dc02c87e11492133c3cc84e10566045c237873d0ff1016627887ff096e0fe42d2851d0b02168c52185a114aa194432786e9055601643cc8b2d05321f5c11c80e504e62c1c25284a901f216e408f810700b6100c13f8145120a031417388f880b31ba408280050fae001e07282730b71000609b84f11646000437586ed13e212dc2d085a314aa164455486e104f200143718a49099e1b4427082b3022e))) (q (q (ReplayFast.packedGroup 6 0x2bd254dc0e515352af6110846f070a0d9c55e44ad811a1f4a24fc4ad093d155626785549793001409b437d82260df25b1ca6b17f528160468bfb140a052a526c3f9075e2932544cb63167d0ec623783b115e9272e13889ca87632a241d885d897870a8c5e44a8f951e13925d9ca2b032d2d8e5158ae08a570414295479388821e4a535ca05098124ce19c839e8a0314040dd487394d6048241fca6b15091fde0148bca8f8f053c2d083af07ed03a607481c48e330e5402f4025823a009402f46ab806e0272287c3270052117c1db4033942a00cc1d1850e8d53087c48d46a7811e1df228bc1cb0135143e28b80ee8247048c3c044f9814e04ec045821b01a21484287412382461f1c11088710b26209409d86a70d562dbc41f82a116c6054455c80a3014a0424044808b09f21fdc5f78531044605f44994123859a1aa438c8873024611825a5c08b1766052a354c78110e611842d6856517860a7c5a5882510e611842d685650b46290c08786ad0d52088416c826d14ca20fc131826914de08d41df80df161e30ae03387e8969721cc23085a30b222aa4438412390e2169428e85a31486216408c878102d62b2c073883f0246294c3e34b0382262d2a57dc22303e517260a0808b160514e621182fd0a7206021f2c27505a10df614084bd04d103e61eb837d01f20d8c09385c881f30f5c25b83e501f10d8657d83609853022c613c21b17ed309607383a6910b0a944424c23850a2e12610c21905d1307e09d84c0983b00dc03780138026025a60dc0e70289306608782bf02bd305e02b8a10980b019c09a4bf78b2e0fea069c2d901a609b45a442d7820a09d416b4bcf82f2098a5e5c41717ed0ffe21d8451180908c629d8543032a0ffc11840238052008a564cac907f12a6e255827315352cee05c8120929b11344a680751459286650c8092884310845e549cb896e166221fc43f135b27d44e3847f139110fe4e589d10916275a1a7c9ad087e0d3c4b449ad9266250c0e88930933b12dc5e78b7484a3277c26189d48387070c47f4249849209141268934849324dc124899c838709444d6406380c601a40e1802093cb0e145f9487b804e2cec515887a929b10740ef8a7e929727944a6841b12952796211841d13c9305625b852498270b9448d4c1183fe0ba2607c2b3022e0a040b08577086d2c7613d8af9858e12f458e4ae5857e280a2adc3d715ca2d5a2a4c55b0b6a149c52a83ad15f114062808548981b01f41a84b1f85da2c7a5e9c92317a6247a605c2ad0391288e5118230967b113459e435386a60c9417d4c098396119a5a0cb410305301e20c8182980b066400181ba980702d40b58afc980300d4299856b0302117c17d4bff855a2e02590c5a1158311bc1b345cf87ae173a52fcb211486168c1fd499b8276297a372c38d011e17365fd85978dca0342292c3d7088229f42e684c487bb0f744cd848513310f76244848713d50ede20b819705f615ac29e4337955203b42cb852502950cb619b8ac082370f741db811b065926964d28947048226b25fec3fb14ae2d5a1b3c12714aa0d9a19bcbfd066e07644664bfd83be076c45d4ac192862b0419b47cf824e284c3e74bfb871a0fea5fcc4bd09e50d9e1b38365076a2bea553c38317e614be2d083fa8a570d1c1bd80a7011a04ec0a7852f0a5214ac2ba8511154d2fde19382fa97eb03b445345638442158c2304acd820a001a4ffc2a102860f5c4ff8acd0baa284c06585c894bb058452e4bf3824e284c3f743ab8a561f9c2c583ab06cd2fc61528be284df09bc16943a5879a0e92434c3d710d10c061c28300878f0f6c1e34b558286295450984cf16a92d4e152846f16a514be053852f06c91f76053838317c60fec14f85a109e6284c09384690fb9054e1c1815297c70e0c1fd81530b4111e623c837096a7284c52a84e509ce0fa45a94ac183ba22c20aac39117c5054e0938a13014e05540a983b715812ee606f88d6838b0f5c0e24b4587ae2d145dc4b7b85122dea2ebc2f70bad2fbe0c287f68bab041413a85d497db12cc1344beb8882124a5f4c9d912fa07444c74411881210442584be780c22c3a5a5c2831695037611c80dc8adf018c5084123820a048a28bc5170add2dee0368a109693015c09a425584c6128412a8b48915b029c45640af815e2dea3eecbe707061f723f7c0a70fdd043610f810c97cf0edc1b3405b8562016a5f2c38307ee16845098127068e1f3e05387ce8b8f12ac55485c7098d2d862208b60954b2a945904ad395a60ea25f1c381109502c605889f095ef2bdc0104be189961314127814697bf039c1d44bdd96de2042573c0e909562b9a5edc0db008603f228cc2f70d490c0e1608518808b01141814a3b888228ea5ecc2a1054a1d925ebc28307812f561038ac294cf006c24b42338466299a5e9c2cf123508de11b8442852f05e40bb829697a313dc494458d807a03da297c58d0a5e053a5e7c5db0b0213125e6c27b17752ae616a8ab902912f2e013818297932a3c5ab4bc7812205222aac1430aa92f16111891c9787088416a4a4784fa291a5e0c21b05a92efe0458148857b0af45304a67857214620a8ca6702a123561ba88d4977b11dc5614bbb897a0b1c1344b7187ae2dc45dcc5a107f12ede11080a716c50da61b483c8976b11ec5614bb395720b625d8c08d0292) (ReplayFast.packedGroup 6 0x103c20584f108fa097c15d82f107ae0854278861b027601ac5f286ac81a3022c06842f184be103c20584f108fa1af403582bb88de277212fc2e705be103c20584f108fa08540a6801d002e02dc10b421584be085415d86170d4a1adc046833714ca19b215dc25f05e21a0a12fc21505e201ac1eb825f0576100c087816109e21a24159815d01420e0c59083f685770aec15782cd002200742048365012e0a6c5288a9915ca07fc000818f065a1364469808f011618321b2cb2d05750d8607387ea85770bc434089f100d60e042d081270566045c17884f10d1201ac0af867b01420d1c237836484bf0854178825f05761a0412f82f10cee179c1eb827507f2169428e8605150a04041628a9e8577085412f82f100d619dc15d8b650d110aee30284610b5a15942d285810b4616441eb84b70d022aa433182bb099610f45488b070c8d0aee15d84a10c0a11842d186810b222aa433185a70b7609b426182c506c2191c1c0821d0b510d860c2822317a609840958b688577118434085a114aa049c52580df11ae167c33c425f84be0f5c03582bb0d721ab45bf85a30b22186c5548a650ce50aee03584b70022007c00e8017075a0aec2668a650c0209c452042bb875a0aec3518377057e280c3298a99014230a215dc4610b461644554836108c2168c2c88aa906ee0aec54c8a650142280c3228c270c850eb61eb868b0c121a445bf85a30b222aa4532866684bf097c30686a308c2168c2c88aa906c32994334425f953201ac1eb8b7f0b42049c1bb80a10ab211a4586421584be179410a806b081e0bc43168011003e102c51a863b08fa11bc1b085f884bf0854035863907020bc4316825f146a18ec23784b707ae0fdc2d285a70b0216ec26280590925085610a85f884bf11042768630842b01ac31c838107ae0fdc2d1859105e218b410a85e50022007c31b80f715522f7c31484a104bd085610a806b0c720e041eb83f70b4e16ec2d08a55024e0eb431d84f7096e11bc18584e70c620a7c27685cf092e09b461043ad85e218b4278862f075a0bc431684f10c5e01ac31c838107ae0fdc2d685651522188c160c2c11405085610a8162875b09c451c8628842b01ac31c8381081e0f5c1fb85a70b76168452a812705e218b400e840b002e02dc0b384f105be18ec23e84b708de0c2c3188b59042a10f4311821f092d0d861b0863687570ddc1d683b507ee22bc2e1436181ee039c489433d81be2d22185c46f06c10c0610f88ba85e704ec1c180a707562fcc3e342f1861601ac18082f1070214bc52a83b109e2186a178c06b06160c041eb814107020fdc2d085a314aa290c1d882f1067a28fc179433d89e217d2179c4f10d710bc618584f100d60c041eb838107ee168452a83b105e22e441ce869f0882271a178c39b07c20bc4179806d06790ec62678b0486030ec4185806b09e21af4267846f160a176c2ee85df0af6162c2dd852d070a1fbc18086390d3a058408143b18c2e103c185806b0022007c20585f309e211f435e846f01ee1adc073890c87330fbc26783b086170e6418583e309d2185c1108519178617cc2f486bc8a3309d45d78aca89db10f45ac44e98d6e0f8e1cc830b09d2184c0a084610b46290c0a485ad0aca156c1f18275150d13a6185839909d2156c30d84bd00d60e041fd85a30b221f742fc811716ce0f842f180e9179a1802274c14108c2156c2d18a43159605241f1c2f3011a048c2d985ea87bb133c151846f151d0e661858635158a0f743fc839910d22e4403582f10c9211044f189e909da13a44f082a10a3219341f186328c9b16dc45788d48a33146435b464987ba1fe41cc8b9100d61a7434d8699162616842d381270b760b2c5cf83b50c92088c326899513d2173c27682cf13c1193634e869b1626169c2dd8b9f0c92088c326848d132e13b4274899305420f8c318464d844212521eec7f907322e444f589b708821a6c34c8b130b4e16ec1ee8b9f0c92088c110899887bb27ac207840908fe0f7451489ec8c6b1fe41cc806b05e2103c205847d09ee27bc4f3846f16990f8e5b38b6507c517b64bf899103a2276a2f4c2f30b670f842ca430b861616cc5b285e88b671a541eb806b070a18241fb85a114260c2c2d985ed0cce2c74317430b80d60e1434b84cf08de2bd42ef8a7307f61a52180c38507b6110418583008c1f050456d808b1559174e1e685d28bdb050c5c1424984922692272c7e715c503f615184cf08de1392035c06b0d6619342f680fd0d1a1ac430788b3110a168431a8a550d422a8c33e46a181fa2d5c346406b8c9a03f4035866b85922a82035c6b10c6a19342f681050c1e19342f680fd0d1a09d403586ae8c9b1ac407e868d08c2168452a864d0cfa2d5c5b286b28c9b183c23085a30b22290c35086af155219ac3268a650c69193609d8bc70466193207ecc3101fa19aa618c0050cfa1ac461885ed0c1e050423085a314861abc60d808d0d4130c635880fd0cd609e433e84f10d66183c524863505660584174860f00220074112864d012a022c45540fd81fa1aba208c0df0282291207ec23f082212ac008801f0c1e03f4076890e96cf045c5b34c2f9486307a616c59707ed2fbe27e8556884309342104bcb88d2071a576c3970b912ade28f84c086030c0455b4a57899e2bb452b84608b3f0c2c1bf846f0b3e)) (q (ReplayFast.packedGroup 6 0x30bc2d1458f85ea0aac16186b305ea0aac02d82e71406001c046809b06021ff21ccca7317f50bd617a8a5d05850bd600382f507322d8c4224399800e0bd41cc8b630f910e662c782f50732001a2c7c4f1000e0b0c17a858f10d6023443b87cb07162ee452f458f89e221dc5358a7c87332d5455b437b86f60de61a3839885eb04ec0a087b285870bd42c782af05360a6416187870d96299411c823b0ea613c43c484b704e6184c2d5864c85870bd42e582c30e42001c1c5858f08c216b42d385130b762b94374821f08be0434068837908d202840e3871a8b97172c45985ad0a26163c003838d0bd518ce0e3839a8bd70bd457282cd14a62a6400085e5814203422e5c00705ea163c1c7808d14ca01fc41580e5141e2b941cd809b1151163e17a82ad02c62e1a17ac3f105ea1a8c3b08703116616942c7880b0bca18ca2c7c6a305ea1d8438184f1108e12dc45985a70b7616b428985a30aea1a0433f8007071617ac08b82b30b1e1f8424f82790d71163e003808d08be043406885cb0b1e11a405081c7108117ae35184f104f217ac14f86308d47001c17a83f10d4613c43c484cf0b3a12dc3998bfb0b422954270846905662c143c1822716651a8e0a08a6b0b6d148e0a08bc685eb21143c38141000e1c84351882b01ca09cc2608a6d0a46015c5bb82f48d471abc27888770d46045c159849f04f21adc35a86b9876a2e540e08c1d020d1ace1408b848d630a9c16ec92312520b7448d469985621a644dc46af8d5e13c443b46af8e421ff4351821f0d5e089c48d46af8ffa087c35782e505c22642357c7fd043e1e1c04582b30d6e1ad41138983117609cc2ef85e31056061c2e746ad96ca21da351c721153a1f2231dcb750f11149e1eb863a85ab0504150852705aa1a8c0a480c90176266a351c51f1486284c2d18a4c85e71ef4179885a8d431ef452488608cfb044c5f6867c8d3f133c5828c0310b5054638686db054205422bcc1170af11a760a08bbe8d371c342ad87228d330b9c4c2468d84c62e5411a8c2a8d17178c196467d84aa06145ca812b04c119ee10f8bf68cf3019c0d6466384e20b62329c043161d193603287748c97205456687bc8c9312f4592464587020d9a31ac08b000118ce13982f516f22b22318c22702c60ba2307cc1313210dde57287fe858713c4391400786ee2154003883d058621c42ad886e86ef0ddc3e1860f02c21c5443788b30b422954003883d058621c426784b709c211a41d8886d016a071a307c3770f86183c52e87148c1f0ddc3e18007107a21bc3be811705660574325882104f202d45c0886d0fe60e0c307437790de0b0c4388007107a29243be40078c66001c3188854800f18cc31a886f07ae1df41fc85a3148618cc09d80070e2a0a041bb400790de04140038005104118c6318863594a61f0a1bbcbff06ed18ce31988550c8a208413886348c8b18c453287c28c6b18cc42a86310f8621bc23085ad0aca2b9454887f28c6721bc1cb83fb0b4a09fc3be8b6f104218cc38a816300fe03941398a99120a0bd4480856d05ce240c24388f88c670b0c43884b710de0f5c1cb83fb0b4a16042d18a430efa100c3e1813b17c210f4220804d00da2192161c2c30f8618cc2788854858718d443782c3107a045c3be864b179a208231dca5b07f10b0e16187150806215451c882110de18de1388562858713c408c82c3154118c63be886f0c6621c4524883d054a296431846338c6a18cc437463596ca1c52319c3df020a27fc41e82210efa157c318cb6f104118b615882628c53251c4c781d911a1073e4c881cf12fd07364bf81cd1321188e4c188c103ba26aa306c07d039117ae42285eb0e0517ce09d8105107e306a2f5c847168a1eca2f4c98311f6090c4c041cf839e234a297c52f0bd217ac0e788cc8bd725e42f4c1dd03a222da2f3c0ed14122aa22f2c0ed01ca1c0a099c11304c610dc13480db0265178e0d683ad035a1aac10845df8032003404a45dd825600e407a4597880a101c56c81c889cb04141ec84e48adf0e5c2cb88b2815b02b41b84111822215ba284c0a909f614222ebcbc11852028453b45678ace27c207bc07f01ee0972144c2891809173e08b85cd858a1fa22e1c07503a614b22d9c5af114116a64498889051a2232124c1c3171a09222cfc00b15e1162e46b875a888b09fc2224587891a26422bcc27f177509ae08b826a8ae72d940b545598e7a26822a7c4310af1152615f87e882af055c0b343b7864e0eda14ec2bf053914e602581908a5f263445d81d712d110d609188588387070c21a88f5049a243a296c451167e287c0dd40f781b603da068c21f01a10bf619382fc802704ac0098af28a330a942a443b780520eda273c42318010e261c484e686fb00d41be4361879a0d8202ac06100a913b601a853889d30f4c612435388360d4a011c0570045095613d825480cb09fc03244e787a2175a249c385115911f61e88ad28817087c2c343ef87de2e4a086c38f02190f8e1c685cc82a308840a882d5075e16d21dacb8b04d10eb601b8a3086fb108c2b9818086ef052404587f286cb107457042f1822e10da15dc54f04ed097e298853b013d085623d8b0a81d70ad41be40b7811203ac0a240a796de1802035c215029a097c00b801d016e01ac05383850736237212fc25f042a05340b3425f80d6) (ReplayFast.packedGroup 6 0x34a066c4a906ee0cf4323408996de3064050837908c216b428985650b46290c08780890436022c2eb82d90cc6052c0668383072609b406f80571422206a044c37915ca306405084610b46164452185a114aa049c1eb84b709be0b3420582bf01be09c43eb863d0faa0e9c52584a3083e28140a58147155602241f3836309c104fe09180ff054604fc5b784a907561a0a254c10f058a2c041df828904fa2f3c07887e88757086c5e1413f85460eac138821b178620341bc8c19104e028409f43ab8546072c16284df059a293c14182bf0b720bc42ef88c0857f0b141418263021e29d41bc8c19081608e4035812b0c7e0afc021867903fe081c27b896f1366255c49c88c30b862242151c2c5021e0a8c13e80f1179e2c041bb83bf0cb20eaa1bbc2c504fa2f3c58384a91722134a151c2c506ee09b413887d904c608ac572880d0282133c1514377896e293c1bb880d0a3621121bbc2c5021e29d41bc806b0506102c1318bcf025608e42a480430cf206cc111843d0fb2171c3fe40f181e208d453d42d5911602e4472412381fe048c1bb8b6508c216b428985650b46290c08785d704362f041c1839305b20a7c136815f014202d416a83e110cd0dde09180ff16ca1af435d810f06ee0b1413e8b0104c60efc11a83ab85121fa21bbc08b105a0cdc43b412381fe0eac5b2837708c2168c5218123058a09f45e784e501be29bc3f2868909a5139608782c516020efc144827d04c608d45e788d70fd219745c88b0682470ddc272814116c6048a272c4610b4616444078aa9108d0dde16284610b4616445b28ae514c21f6c554837688170b141418bcf16060efc1bc806b021e037409a80670b9d0eae07f8b6501fe0eac40086bb0d7a102c269c27d058a043c346440b90920504416826510ed0eae5b28ae510010cf623085ad0aca043c1cb85d685ab022c19e814a82bb1aac03d8351035903fe0ae82d509ca11842d6856508160574272855b059a137c27b82d502d603fc3688bad0dc505760ae83ab08c216b42b284d308172a445e0829f08c2168c5218aed177e04ec2058a610da9134e1d5815d01fe1bb43688ac3097a11ec3ee86e68757057407f87250dd61b7417984d282bb0b340b5815d08c216b42b283ab17820a7c52843ab82ba03fc1d586ec82bb0b340b580ff0e4a1bac08b8ac30592057410382d689cb0b5407f86eb0dba022c10d813b054a2ae216ac2cd06250b06237864481ff03fc26f82cd09ee05ac1108bc481ff0b0427284610b4203fc16a8ac308f611a427c8141058e0b340b2892305422d8c36c44f98daa279438044e585aa0b04382814101fe1b741508bb709a72ed438e40ff85aa0b340b58afd044203fa16ac2c1059a0b5418986de85830b041668ae509a305945e842d58e0e0b5439244c984fa2e3a254c06d17290c7607b8b8e80ab0c7402a42a396ae0a8c308449b8442157a009c037002512360208096889707544a642fd882e0bf2104c209089511de0138aba86a700a41a9447380822802031c29700c511c614b8af6881709c413a86d287e3044c4f943ef891a275210ac4bd04290dd61a383748757158c1368af886eb0dd457542bf857e0a5c3f4433d867a033212ec3ab04b90f8e1c38ab486c70d8c2388473163d04fe1c283e2827b0f9c1f4813f027a126c28443e381a211bc1b3850c87572abc12d41bf830a06fc57d4379816a30621b7c1ff12fd0c4e1628aa086230afc54f42f593720b3c4d7428981e60a22179c38509f10b5e10e891a82a311ec035847681ff2f5448d4087973a06da015c0870056001c0a8808d04420b5c23083e30b5a02842b2866301fe2a645b787a881ff023423085a3148603fc110838f0b5a144c32d80570aca198c08987b31016175c5ca87e085af08843e482d7108a283c54c887501420d1c4fb840b0a221ff42b082330cc620aa16bc22117861ab2165c103073d054601582c3029a059c5b28bd081c30a9455840878586217c003808710c20f5c2db85ad0a260e2c01580e1021e054441a82bf15ca057c2f2813682a3217c1eb85b70b4229541c5814106f2133c42d8af5016a2f2a070c2c310be001c1eb85b70b46290c60f87bc810f2d94015c2c305e6001c01580870e4211842d185ad148615940b5822114a6198c36d86f902762f1c11986e8810f0bcc13a856305e600ac161800702d6088452987c905ae14ac43b8ba910e900ae161800707e20bd42f885ef0e421c0c1c5846102821a6c2d085a30b4a054425e8b0d024e290c2c0811708d2085453781490e3600ac0438bcd17760eac16583ef0df209b426483130622134426984a901c2281a17ac2c305e6001c17a811702d60234110827506de21142b78b1115150dbe0a08bb085eb0bcc11082750ac621142ea87c8821b04342c28b9885e70bcc161870d10be05ac5298b6f0c950bce161883505861c3442f88b30b42295417988610d3e1a82179c2c30cd612f4161870d10be001c1c587bd09ca0a7c5fc836f08d20bca161c2f50586163c52e87328b1f0bd43c380070716163c278878907ae0fdc2d385bb0b42049c50984930f06047c3a2821f0dca172e08680a11795163e17a876105ea1e1c003838b07ae0fdc2d08a5509e218ea17ac58f05860bd420180070b9611842d18a430aea17ac08f87988bd72efc1f38b988b97163c00385ab97f6)))) (q (q (q (ReplayFast.packedGroup 6 0x234c4ed82bd03f60c144e28337073d0af60f588a1039a234c4ed899103ba1d04165839e83d70b4c0e6c1cd13b6059404d81e3057a026c0f6894903c625fc0e588a1072e27341b285310a860eac04d81cb03da25241b285310a8614ec0f1897f0ada27741ff8964839b0f9c4c888a1039a00fc04b807b0131073645089db132225240ed83650a6e15c404d81f500fa025c02089c506a6273424189dd037715b404cc0bf11dd01c64a48991006e116c040837303d628c404c897f039a01c416c89dd08aa0e7c217831f037507ae1b9845b0102072c0f5897f05b227742b6839f11de0c7c19a8079037727141e184ed06fa14c458985430b4606ec2ba845306b90b6649982d886cf02fc1b342e19292264421283f503960b821fac473138a108c57085310a7602fc477856d13ba2cfc4b243e793b626441f3848f13990f9e4c889db073e0ce41f743df89ce14f21d5cb3d11dd024e1c6809286ef22841bb89cd0666275405c88ef063b15b418e4377818e228219bc31f0596106c0ee80c9067a02ec4e6807511de0cdc4bf436388360cf423f807306c50dae05d8367890e0d8e477856d13b90d662288a2d03010d5e2b688ef12ca08c42988180867b00bc50c82fa866f0ce410689d5063b11fc4ee42bf859e0afc4ea84770a62150c05c88ef0ada07fc4ee8b3712fd0afe212822f12fe02e41cd88ef06d60afa180c94906b2077c1be40f591a6264406480f485a70b4c46942cf80ea01cc16742f3873e0b8e06389cc85c3119c22b81cc82cb05944c8822100b61db216cc48713a90b5e06288d2812302444e642d3818a2642167c36f11dd0b2e1ab8359139a0cd44e241658446059215fc9dd0b86259215ec9db12fe11340e581ab033a27540fc89650b5e10e451188ee8523072c04c40918192030c065809084f71104397426783022522132cbd90eb20a9c3b741658e8e1dfc04d808f11a503d61cf89cc812323bc2d988d2807b0594048803d01ea046407289110b3e072c57f8264843b117c46640918122059607a81cb0112205c045809b02c9024601e80e5023203d4048807f0586099c10e4273918224dc0e9896c84cf039417388f0843b23ec133821d1215099e0e581db03ba074447a8bf5181a23da10ec4d50956243a09fc8c1126e077c4d54091839605ac04588f1012222aa059c0b5102502462cf8afe807b099c10e8091016603d41408273007a04fc406403d8396022c0b2811305020aac5a7803d006e2f5c09a427384ce024413982c30276179a0b2c8d302ca22aa139c08b01e9099e10e809101ea072c04d808b14ba1f14469821f071e22ec46482e70595087607a81cb0116026c10e814d02c622aa10ec0f50396026c38b808b01221b7410e80b30122099c382814115fa02d41bd871c84cf0abc528409181ea022442f8089102e215c048833684cb022c469422b928609044d1422981b618fa080c945119e074c4bd40b3820220b404480b310c50876469816585ce0c02080c08910c61f343928403181d03d608080f502ca1f64059c13b0165059608080f50586087409d859302c9087608f810082cb20b440684b7099e0a9c5ba85d90aa60a440dc858301420ac41128210827f0a9c2aa8115845618b2080c0f5029a059c5e840f5827e03d43d587d904fe0acc114882d15ca20340a080ff022a028405a8827070a11bc1b3851f0982208a07ac101027e03d413f82730232058c48f40f5820204fc0b28101027e0acc072811904fe09cc48f82e701ea098a0b2c27304fe26ba09fc089102e02240808863027e217a0a4c469166503d647f80db11fe260c07a85dd007a223c06288c0828f0b8c1708928827f12dc54d4125897608ec13341018202049452e879b0f561f3425b82810f9203b4255847d087a2dcc158804d088a098c095892d121d04960448137102e1efc57288370282099442f410181121c3c37d86dd0dd62b9438281410167099416140558166015207fc2b704fe0bc2044c08901fe041408084610b4a147451b82750b5a159416c813b0b46290c06281488203040404480ff020a04ec09f827505a628f414f8bf9024a1f8c179847b1085049609282bd02010496080808901fe041413a813b147a0a7c5fc83df024a11ec0a3821d0abd051e07f82f3104d049607f8089020a04fc1ef849b0fb1040604480ff020a04ec09f8275147a0a94400808b0be600aa07fc08904ea0b3c23085ad0aca2a4415f8ac308f601ac0a3849f059e022413a84610b5a159416c82190b4a14742c08119059a03fc0b2813f0c3e1e5c5de8bcd04f60e0420a81890202245448c812507ea12e443d42cf811203fc09f82750f362a442ae8a43059e1ed429187c4859f0afc56182c70112046416680ff02ca051c531820105ad0afe0448119059a03fc26841d99182260c0ec8936854712fc1344147827e022413a814708c216b42b280ff05462a443c642a38112051c573802a828f022408c82cd028e0c4c3d54147827e03fc3cd821d0112039413a8b4a827f03fc044822302320b340b281238442246a07fc2cd0112046418940f9947e00aa069c1850639033626a83fd095d022607f8b65059a02240b382cd17a1022607f8123027e02242ad80cd08c216b42b280890a26156c08782c50506098c13482f1077e036c4fd88d7014202d42b18271100a20241c980f9059e) (ReplayFast.packedGroup 6 0x1c7c1c180d085df0adc54c82af140611842d085ad0a260e5c17e42b7856e02c416140ed81da159a15bc4f101a61bf437782b308c216842d18a5514861a743708225096e133c270846907622ccc37b428587160e0438941478fda0bdc1c385d3061a0c3c071835b0946129c1a540d3963a034c27b892901a605aa090c18704c1046e0a3860e81a72c7406941078942037c13040d38242034c08340839166168c2c88a430b420fb41d080e706c213a405b8c1b02360fac54a84a701060bbc5944121820e0a1415b822705d20e5c45985ad0a26022408b800101a32c2406840d382420a140694305879e2e6a180c2830cf90bd65e783b482670a0c099412189420bd208dc8b30b4a14742bd85810b4616442d083d907da0e442208a8102360482055c0b500d602aa083c11704f20adc1518bcf093e0c0418285f508ca2e541318107046a00dc3f44305844a11842d2858104f20adc1eb84b704ab0954069cb95171e00e4069430194ca0c043838aed0dd90c0623085ad0a2616841cb8117056e057c17ec0a1016a034404c86e685eb0d8416142f381160e5c616413587c204d2175c441079a2b8c50683b906560e8c29241218742039c27483bb06420482171c61701121a52170c73701121f0216cc0890ec90b5e3df80890e690b2e0478c2c857f11ec277413584fa044c07980690269050e0a1875880e3045c038425182760414128410d868e11bc0864267896e0c52128c3d3147e039c439424381121caa118c7b901121cba107c3db152d07c609d87ae83df028404cc385158101c61628b0080070264001805b00e202240f788d301162e5a04cc99100b6228404c80cb139a24a40b380b5073502664c88099114106ee12881ba83d7238c0e988de8347068c43c41d580520bf207bc0f70c2906ee4e38897064e26ea0d1c88903a6220a0aec97703a6250207bc0890d2502ee45388c707462342049c8a7048622fa048c93b12e2074c4624035857e2202001c093037603dc001899111a602ec47789db1322083401a40039322276c1f7807d1322276c241848f13ba273422c815d0006068c048415d9322072c0ed8c0b03d6252207bc1bb1322276c4bf80f711a6112c4a480c5114206941f740f7837626444ed83ef037605740fa89910126276c0d281a311420bac07b848311de083c4ee415d837626444ed83ef03762644049896513b6123c4e68473138a0754477827f02b907562f6897f01ee08c44508531034a099a0ddc2270127276c04989d50b0e06ec469809300e202244ed81f103aa25fa0f8c9d513b611fc10089dc83ab075c5cb41bb812601c404489db0376067401b8345129225fc0ea8b96837706ec0f6809a837722844ea8965129211fc24589dd139a08042b6897f03e223ba07bc0bf1321024e038808913b6024c4c880f711a6077409b81fb034a031445040f7812626444ed8483091e27744e68003034a06ec450400388e6000a049c0710112276c0cf89490126234c0ef8b9681272594049836f12ca276c0cf8949083a06ac45081d501ed024e0cf89490356228401389db083a23bc0f8897f0402078c04989dc83e3075416541e583ca07c216ac07d03ce0d42169c97513fa2322167c31f073d0b2e118853106c90afe45580b911b50af6444889b03ae21e2128c251137a0ca444a425186460c9444c4241848224d412188f48483090412588fc845f23b445281df11bd082e4e4893f03be23220f8c2d5117507ae0d182ea83cb079443c80bb10f9079605f80c5114907362a183fe82cb245c0ed892681ef2b84298853b0a7103d612889ae81272d0403e81a9135e092c57f89108123079c1058090806b120c4ee4003938a252401a89db1322076c4b28a270a6214ec2a1848313ba024c4bf8b4300062c9a049c20d165e23ba048c99105ea0bac09b4071812201c40ce8071039a07bc469894901ea273404981d312fe07fc05e88ee8127024c07a89cd02ca0e2c3a0409381ea273415e831f12920734048807103de234c01682cf02ca072c04985070a6a03dc4e2803b13aa106453f40f788460d5419e40f580e207344a48091073e0cd44e281ef11a603d40e9808f12fe08bc21689df000e24a41d18911007204ac0d380f681eb03d4048816500e207341cf8335138a0cc41cd837303de234c167821908b61d040f28469092a0e642df41e593ba0dc40ff835912fd03d60488071039a0e7c19a89c503de234c16781cb03ca25fc1ab835913b901c64c880f513aa01c424889cc80e301c40e681f111a603d44ea836b132103d603881a5012101c60f58991012207340b2807111a603d419c836b13a903d60b28091039a01c407a4091839a228404881ef11a60b8c15f804701220afc1cf819f0f220f840488929044e05aa15fc165057e0e5c4e642bf9142252404881cd03de234c15f81d312fe07fc16941ef83de026a048c8a113220b5c04881cd03e307c404d42bd82ca0af41c88164857b0e2c3b840919142264416b899111420734048899105c20d9c4ea41cd839a07ae4e6839702c907360f582bd039a06744a441cd857a24cc4ea81cd11a6276c0ef839f063e0b2c19a836313890af60e688d311420af4169c0b911dd0af64ed82bd063a275215ec2bd033e07aa15ec1cd11a6228417981cd11a6276c18f8377060227120f5c991012207ac4508991039a)) (q (ReplayFast.packedGroup 6 0x20c39a87630f162b7c1d78107009a1d52083cadf075e2d542e28300809b0a3c21e8441009a01b43bb408385860ac4112827f09e202940838111096e27c42d285810b4229541eb859d010627c42d285810b4616441eb84ab038a131406f88d704f504464f885a50b02168452a83d70562089408680838602020a086c9f10b46164425581c5182a037c2c5410793e216942c085a30b220f5c07883010ead03c608984ab038a037c46b877904d212cc29240e58e4a034c36740dd8d320b72067cbcf030a098c11b81ae81672e9408387ec81071d2c5ba872880ef0f4c1d4406983ba2622031c06708e1012606782ad05160b0c1e683f90b46290c041813b016e04f42c88aa90b4a15ec2ba85a109e2012404480690dfa19cc33786710222209414081131052023403b80e50166037c3ed881d01ba018c5084069819e047c03440a584fe2dca034c2c3079a0fe42d08a13024e020c24980cf055a04f42d18591155201240788281022604340908aa501be2e1406e80690149048604584ac821b01ac32180e50cd1029604d839705860f341fc85a31486020c09d80b70b222aa42d2857b0aea01241cf80a50c7a19043e987d1011a02ca052c08b043e0292078c6f70dea039437040cf85860f341fc85a3010604ec09e8591155213c402480cf149216ac41240cf85860f341fc85a3148602dc2c88aa90b4a15ec2ba86610cbe1bbc403808d00ee02cc06f88d71009020e16183cd07f2168c2c88aa909e2012403287ad0106033c08f878c819f01943d280e5021a1e9a041c04905860f341fc85a30b222aa403284f10f5a12dc1cb85ad0a2616942c085a114aa0e841f680890f3e050426783b107d62bd43d3844f08d2020c3698113050203c418b83710f4a028404680770386033a078caf508da12dc31286270f4607ba072c3f90b4e16ec10f85cb05e501260028048814b22f417388d880930b0c1e683f90b46290c02480a5159d038e0fd81f7031a28ca052c4f1026204d43428687072e0b0c07180df079a0fe42d18a43009204ec05b85ad0a2616942bd85a1142604841438089022603943f2808b043e03c406a80a50146015c27e8a110aae20ec15482ea826b037c090828702260ac415180590242044c14382b105460e5c09880df05860f341fc85ad0a2604d446b8144826b044c1e683f9072e037c2d2857b088230541d1832f00ae04d20a2c7df044e022c10f8b47085504c616183cd07f201242d18a430d3a292409080e509e20e5c16183cd07f216942bd8113050e0ac415180df079a089c46b8b010fe210ac259844100ae2b44292404980920484072c22505860f341fc85a50b020a1c158830116e502ce22080e480b32e3c58388d7084d012627882c3079a0fe42d18a43072e16b4289859100ca012416183cd07f202cc1cb85ad0a26048403280df04761edc3c784b70116087c06a805900ae1ec41f083f081670b0c1e683f90b46290c1cb85ad0a26164403284f5026201261d382ed04ba18ac3db878f0116087c07880d5028a0124059425d879a0fe42d18a4300ca05043ca814482630b0c06f83cd07f213d42d6851302420a1c032839704761e3c045821f01aa015c09882df022604d609a83f084770f341fc85a50b02168c52185a114aa046411f806501121a743ce84cf02262dec57a846b08da12dc310861d0f2607be26584c504ee129c251855082a7299c1fc41118706054a034ca11022201a423841539426054c3e78b19069a0aa4085810917dd070e06f8c16827b169428e85a314861684509813b01ce04145748b3b183502ce014813c810f061c03380870165051e0bc817504b904d61df8b008243019413c80f3856218c2078c3970cf502ce079812080cb01945b280f101a60224059886080b3149402c8b608167034c04480f1016620e423085a30b222aa4532881881e30194078837901e2034c044813510b6001c1a38bfb15ca168c09b8575173104d64f885a101e2137c069806501120e6c27b8ae5183204dc04d80a101162afc04c885281e3034c0598089106a02cc069808908c2168c2c88aa9100603c433a867701da0192078c0b301a6022441784610b4e16ec2d08a55024e0e4c25b84df09ee149418584a11066137405a845b17962faa076c13501e2043c2e640e5828e0c12059c3d70112034c1cb83f70b461644072806501662aa401540b38506168452a828b021e2d941628819086e0ec405989fa81cb05040728065021e2dec208806516ca034c1eb806509ee02241cb83f70b461644521823f0282046413e85c9026e061426484a1005602dc1d2839f129e26c421182bb0305039606f8a4481a72974032c0d300ca19aa069c0ed00ca034c0b581c301ca13dc03f88f281db070c044806502d6294c37f80ed0e19070e032816b15aa019404480d31032019404480d30de222cc2d0816b18062bf40f7881280cb15e403240d1884e070a032c0d100ca03a645985a30b2203a4161406581a222cc2d68513022e0acc04482b714a62a6414c829b014208e411d8a0f140607fc035827f054601941cb842b00ae18d406742b781a20acc1ec80d301fe27ec05080b50586039c15b880f028201dc41242b79166039c2d083d9056e050403b82c1103d0ade160880881a30adc06882af8b362a62068c2b7055e045c17784610b5a144c5018a0f0dda) (ReplayFast.packedGroup 6 0x1ae0088b8a80cf0044232402180220082024c7bb01121cc200ec155109e0dfc42e400f803a003c02486650c0e02c4347401d80ce01ac00e80890092186404d85f680cf02240bb817900ce0a743014067801e019c035808917421862035c0950112003c033806b0bee09bc046409580920f5c044800f00ce180c13885b502f22a441818000811b2d942f0406b897a05e4164826a809b088c0004049801e03da00fc1f5069e000200ec067001f05dc009800102ea089c00a8013001d005e0088177166100460088089012a01ac00b82e30c5e1a5c3488a49016219dc5b78666802f004404a806b0586013402486390276004c000808b0bce19b413c801300020ac410f85bd0d060a9c06e4011812a01ac008801f003a005c30d84cd0bf2185c1eb859d13e218142d280550b02182404680a6812b004400e80cd0026025406780130002022c032840f08121a94233821c819f015430b40cd85c601ac008801f003a005c032861b099a01941eb860913e2156c2d286050b020234532860080d72ed403540b78a5e07dc00040a383f2193c000409b8a320a944fc408d896e2a32000c0d1011204dc27880d1011a000401e408d81a202240714001819a0344044813700aa023404d879b022e0004281409b81a2022409b8055011a1bac06987e304f2053454e8801056a18c2046c0e501a2034c044813700aa1f8c07481610f3603ac06780d1011204dc02a8b1701462d5428f8adf021604241d98b750bb2133c15382b107e6050432a86570afa026c3fa808d069202dc45c40e981a2022409b82b101a2022409b8055019a044c281879b01a61f8c5ad821901d602243588136816f02dc28040cd8142034c0688089026e01543f180cd0f3603a458b80eb81d62002074c0d1011204dc02a879b0dd62a742788800819b0344044813714ba000406640e581a2022409b827901ca0acc52e800118222bf2000c0d101120002072c0d303720344044813700aa1f8c0a082790f3603943fd80e910020a9c2678aef0bb2154c08a829281d312f43248209078a03ea072c0d1011204dc02a879b0fc6022409b84f1158e2002069c0d101122f22068c74701a6034402a813702ce085450780e90e910346068874901ca0afc06940d181ca1d1c076872700aa04dc5b886bf02060a0c39f8921072609c45fe80d10e7503b63a3805514a604dc074c55b0e7503963a380e30e820b3427b80e515aa1c9a072c747071a0f5c1fb85a11426039439d8a6916ca1afa072c4bd174e034e3a380d301c7015409b40d38e8e1d0c1c183fb0b422954071874901a62d5c39d40d38e86038c3a4874701a61c9c1c183fb0b4a16042d0812715320284072873f06ea1d02072c117059a0c442fe85fb01da1ce425b82710b32033a071c2cd0e861d1c06987270ae62b52069caa717e22f8c234874905422e8c39d40d196de1ce2067c2c3026e02243a240af88be021e42b80890efd019e33280890bfd015613f804909e2019c02a80cf0562098c11380d31436058c230811301c6168c2d285910af60b0c078875704a62dec587877900ae0e243c0405580ce03cc089805500ce034439586030c0a033c1588263044e0a8c13484b30976038c1eb84610b4216941618a13024e160408684930e961d7c0438235031202bc10880ab0825034e1588b8481a312dc1eb84cf019e019c23085a114aa2d5457784e1053e11a41138397043e085c05082cb0e61033e009805509e2019c02487490e761674393406780260b34068816100020acc08b815f014203440b08055043e1b9411380b5019e019c06988b30b420b043bd40d180aa03361598577184603fa033c4f101a60acc009811700ce057a055c459042d019e3a4821f01421b943c0406385ca033202ac4f105562cac113805504fe0aac02482e902c60a6408b812504720a8c0318a99052e283c58d80ab00d6062c209406384fe0aac17481631532028400980630e72087c372874e80c70aac14c823904fe0aac08b82a3024a0ba414b8a0f035a111458d806b0bba110c06840558556012413f840301ca0b0c4f885a100c6049c50987570c021ca4249875104c60f0402a823908e2019c329406393e216942c085a30b22098c1e08239160612cc1e681c50956037c26288d7161e2f9c305806281cb0124072822700261ce415580e281cb089c15580490026038c3a4839705862a0c25580df182a235c39f40e384fe044c1518013035a178c222806d088e0cb2066c165023502961968a31069d020e1a7832d00fa072423a8ac280b300f43aa404d8c36012435e4013814a01340b0827f162a089406682b3179e098c0728b07046a004c008806b172202ac5b5836c80272e540c2811704d212ec1518bcf05ea0164041801301c5039627882c301ca00f43c582670ea9039601e86cc819b0134052816104fe0acc112811f019e033425b83d7072e22cc2d085a50b02095415980d301fe27ec05080b5158203a43a840cd856609fc08b82a3014a058458a822501a62f3c278861b019a13c406980e90ead033e1eb80d3056613c407286c307f2133c2d08a5507622bd40a486c8819b127c17a80e304c6061411a858d0105016624f8bcf019e118c0e0404d814a058c0268049022609fc15882a309e2016401e4083819a098202cc05902562e52026c11f05620894052816309e2))) (q (q (ReplayFast.packedGroup 6 0x14cc0b1823f049608ac114890a802f06a4007889b0336250c4af89cf0a2e2ecc23b400f93b6003c00489d7040a069c0d580cf13b200dc5e782631436127427b815117762d9421983c500a60cec037400f80ae020410c800906e6035428985c10929002600789c9039a003c4e48009033e27d2007c0171136003c4c680c5119a02fc4768009007e027400b889b001e263405f88ed124e00b40e28156805b003c4c68017113611a400480c5119a03c410940178012003c23481a50135003e0078469073e0e6c0ff831706e1003e0048979033606740cf89ab1136273c4af804b001e2cfc2a08505002e26fc1938025019e242c07f89d8802f011c004400f801203b42968075119900260048943001e007c071895f0876005c44d811b0b6226fc59c8180802f257c00780e30a2e003c071801712862cfc51580a4801f250c007889b004e005c00481ff12be028c59f807b0a7a14cc0528041137e108c0c180611286003c44d800912be2cfc29e8533002e07fc05180a500821504282897908a210ec4df82ed0ad614cc025802702da06a44e78419180e0c9c0ea857f0043017c25a8314801f0234004800f03fe0484051400f9286106400481a71356003c0bf853103fe257c05d8978802f01f444d8017034e076200bc00900fa226c4d5800f1286005c4858031135a00840c18423007626fa010c0eb12bd005e4d5807d113600b44e7809f0a6202f403e889b007200240078051002e257c06b80db1346288429e80210a9a05ca04fc9430a76027c4af40bd8356007a016c485139100864a1817f030600b409088cc801f01444a1823f0456092c007890b0072036c00b8021014501f64a18027017a26b403e895f135610ec43d8423137e03ac0be823f0456092c512890a81d7097c4a1407d80fa06a44c640bd80fa26344e48009135a07fc4a1800912be009c051807b017a03ac0d489aa817b2cfc2a0850500961c62030c0bd13550106020809c801323b4030898d001202fc44d40bd849602f2075c11d017b04dc48540a588ee06044e78473137d01f624489c88013002401b8061003e01f4476894312be013c591853d0a6602940c0848d137d02960528061801223b403080eb12f228bc2a384ff03b502360d589ce80c3145c004c8ed119a02f40f380e3035623340f381e3137e0bb44a189cf0832233401680730146038c0b6895f009e2cd45a0853d047e13ec06b81a713562d74125822b1216285c01c8295011a018400441e381c6078c0f581a7113507ae05c88cc83c7250c4e78419119a00b40f181e78172226a0f1c9ab12860cd44af8b4104962d74022890a817b23b44e480bd1199076e59a895e83b327240e6c4891319072e16a803f0393027410841c5844e263410f8000823f047c4ec4033849e00ca0dfc2e50315008601b807b004106b613f805b0562004c1314147837e264208fc98f03ba234204dc98d139e121c4eb4063924e246c0ee88aa8027089c00981ad002613540314083891612444c64063844e026c113800105ca0b7c08f4013830a00040318227003e020c14a822700260002041c227003e038c0008145081a051c0418055038a098402c41c58002070e03e813683831b14032870e8287050c0a081f08287050c39641bf91a607744ed41b992fa074c46841af930609144c04067893e019a0d6c4d501c5064e10080a2831f0904123402180a200820c6c8f703a623d20c2c001031a062c0c2818f05be0b6c0e7418f844e00040c6818f0222084a0c7c431031a06141138014831b062c22b8185000207a46048425085a089c00086291316130c50582e503b1062e00082270d51061628b800082f307ac452409981321d320adc05500b1026604487550112056c04c872902f212f45618ba708d22a9c3a841798112056c04c8729059a05841508be3176a1d420adc08902b61d5c04c8729059a13dc152859d02ce24ac3a5415b81121d5204cc08902b62a6405081790eae06143608755072e0fec2d0809906f21d420c2c08902f21d5c0ad8a99014209d45078abd0ea105e6157815b822e0b340b58b6501120b340b0875704420b140ad89fb05a20b1413682f082b70b340b080890eae088405a83dd0ea1045e08b82c502b505de1ea83e2828f08fc12440dd828e003a00ac01501b9038e19680e282eb212c0448772829300ac3b0410784a6041a03cc45100f206f2095c12b02d5007600e80890291059604486ce82c7009c0be41618e9602244014155906e02243b1414982921e141bf877682930e441c087728037126400d83f6828b072c30640838396020a052c1cb0149004e0e5868a8003004c000413d839629c209bc1cb15fd04d62648000826306fc00041258396165a090c1cb0d55047e0e585e28237072c1d64095812a000208ac1cb032504460e58454821b072c2e8410b83961002084cb950001041e0e58b7c8207072c252406b80d6000204ec1cb013903fe0e5825881f7072c29f40f794060002033c067000103ce0e5818e81e3079c00040ed83da0002075c1e3000103a60c2800081cb072c0e440e383f6000206ec1f30001034e572800081a308cc00040cd8026033400040cf9356130c4e740cd814e0b0a05dc53b0399029e4c380bb03ba242c4df83a313b1026e0098001124e245c0ed891a80230044254409580220bd2046c01108e1) (ReplayFast.packedGroup 6 0x25dc103820301da114459f853d0a8a06f41458559020e03ec484803313a501ce0018015033602141938197008a239c4d3853d12e6081c101854501da26d422881bd05160a344cf80fb0986270a027c19b011e0214027895b11c225744aa820703fe080c3fb896112a225642b484510a8606f4145828d0986254c07d8962809f0214025804f007223ac4d48977040e080c4e88451167e14f42a085450a0a06f40128559020e2422027c04b011e02140cb83b70a7a150402288e7134e15142828973040e080c01289c1136a241c2288107037a0a344cf402f8172009a007c027000600bc00a8009001e013c02288c6809f080402788cf08fe232a027c1ff007202e428788e0808b02e40ff88e6807302e40ff88ea805f067c00a400f802a067c00180090072003c013850f005d00e646381d712e500be4bb81d71195009e43c8027111201d40d182bd0006225400a808f033e22644438439005e21f41038203113a114450e853d0a8a15ac0de828b007216a2017c015004e068c0cf8899110e10e40018895082e066c4478879011e222403a8171057a0bb40178195009e14f42a6856b09f6011444e820500e622342d4815901b2227c07f887e80e7000c44a810710fe2854496889e808b15ac2a2817100062254176845100f215fc145822d111a00e608380fb10fe285444f4027808a115c08a8003112a226420b801510f207fc43e8073005e023c01a8887004e14f42b582fb063e005400180391132221c01385410a1607fc43e804f073a0d7c054814d0031011643c8003002a002402288990402032a022c01503be067c441402783fe2b7443e40038a2e000c01380470145009e28b80150006002410081ff0182046c063811d0172233c45a8b3f0a7a14cc22e847f1196067c0d48333116204fc0138b4104961084453804511a1047628b8003008e08ba063c5170006002443c81df008e220a060c0c109022272060c0c1018e229208dc89701e223a2086c2010217233c0ef894481fb25440e988b481e7135432840f1818202e446440d58682003200ac5170029010e06a80428007136400140c983d2282a00ac1e5002a03241cd80b50032018a00ac0f1002a115c2a78c0881e313640f481ce819711fc44e89610a1e2702064c0c90196262406388ba8197032c06288c88193222c44b80c910f103b644e89c1064e2742075c88712b60c9c4ae40e5862e0032070c0810261036e106820700290006000814281ab00040e0409980020262067c0010255033600081548093000402440c380020b5a05ec00102c1021e0008086815f000405740bb80020b8205bc00104c902c600084348157000434940a5800205a204fc00110ad0276000876a81370004385409380022172046c00110bd020e000870e80fb0004388407b80021d62038c001106101be00086fe80db00043b6406980021da2030c0010edd016e00086f080b3000427b405580021cb2029c0010f5d014600087a08087000436b40418002206201fc00110c500ee0008838807306ec19f800c806f00043af8089106500c6036800c805b0004189401f81d206da00bc395171100360008031002e02243bc800d005a0e5c00b803101121de41fd85a11426049c5618bb508d21fbc00f400d8462085400640318062005e0008037005a1d9c00b823100722144524882f15262044058884c80732d9401bc0010e1200b400b8231006e20bc2ce8851005a2ed456188b3072e007c2348bf30b4100de0008709002e08c40168767159a2f72018c089005a156c3ad8001006e00b41eb84df09ee0fe42d0803101c208c2018c379183202840184037800200dc044802d0eb61b1c0b58b7114a608c201bc0890d8e00b45ab8bfd0bb6160425b83e509222db2018c2c1003d00b6000884f01121dda006c089003e1ddc00685a1005a1de425e85ad0aca2d9403886f3150d00360448777001a0fea016c08914aa0b0407e80a115321d6a00fc00102e90076000816a802f000400b40198002059a009c0010ed20194043400d80020072002cbd1000306b4000802d00b50006000822703960012005c00d1391001600980050015004e11381850016000408682ab05322f6c00082c3125a029a006c0691191002e0c2800d0002016c27a802d044e01540058187003e003402d84f500aa002c0c3802d044e000400c80128017002c02c4013830a0034000801301f6089c0c4818704a60c1c066401f839202da00cc09d01560512009c03100b5003602d81bf00160614009800d04b613c40ad400d844e007c00081c301c5002e0c2805b0002089c0df800b003e038c00981c3031d002e0df8227038a08fc000800b01e6101c006823d024a006414880b6801b08fc00580f3080a042c006814517d206bc0e8896d048a25aa006c623023e06bc12281dd117d002e11f800b001a00fc02180b70c460394206823d0bd207740494031805a06fc131402d85be062a00bc84f00ca1d9a007c8b503ae2542004c00913ae003c4c681c5002e276c01688ed017e226c493816b02ce04a4097806d073a057c2758368805b005c004856d13ad005e00489d7001e26344e480c311da032c44d8083139e08340d2801e801f089c007800913ae005c44d819d0325005e00788cd0012275c05c820711d9003e007889b002e145c4af89ab009603b44a181910a7a)) (q (ReplayFast.packedGroup 6 0x345618058801b253c4518a8912cd0016008801d003200a41388003000e03a41368009072e0fec2d385bb0b4a15ec00f8221000a00b4018800d002e165402c40318062005c5868058805b0c240168057041e00c2016c04d036d00162348a3b009a0012014c5630011002e1fd85a70b7616942c083d70036125c26584c708b611a425984a10016137200fc007009a0b3c1cd80e5002200640038033003a003c01880d5087a08840048397021e0fec2d385bb092e11a405683d70036116c00f86370005007e0748289012e038a008c007009a048a004c009010e0e3c25e82c709e611ec1cd8b650021002600482211786007a004c009005a00a40618019002a0e6c5da801f00b22eaa017c28b005d00061458000806f2d940104035834a06ac0714033859e01240258047009a06c2017c02f0025000e0018098805f000c05b402b80060272012c00300d9008e00180688043000c030401f80061e2a009c00300a9004600e8924800b00c400f4003800a2d940014005800e00bc068802b002227c42d2857b0b4616441e68065005e001c0018089000a000400980590716044c13e80390046037425084dd00a60084012829f14ae02ec5068177001e01141e4402393e2168c2c88a4b174a037c0078019148d0046044803f005e001c001802b07a200cc002814100b200e401180110185008e25b80ab0b06267405084a109ba014c04f802306f6024a019cb6f005f00f4015808900ca27c42d1859115520144020859d004f001415c8026800700ac00180890106010c4f8813b0b46290c0038033005e167400280d11566016a019c0030112010c015808313e216845618bb508d200cc1428bf2805b013c00240138026292405840038006019445985a314860224016800101f100b600380030232019405288b30b46290c01580e711e2052c070807e8007046400e8003022e030a001c0890006015c128808c800704640a680a5020a04ec0018881009a246c05f80c5029e148429440298572001602f8037005a00d401d80cd000a0e0456d85a116a600a40318ac280bf001c5da803b0442001408c802d014a013402c891c805b001408c802c8077033403d80650002017a01cc43d08820a0c0268031036900160668039007600645b280048077017401d800300ce042405e406780ca01ec01b838307f616942c08b650052272c0a4406388d211ec55380368077052401d806500f627c42d2858116ca00a44e58011017900ee5b28283006a00640148063017a052401889f10b46164400380e9016600ea031c4b700ae08fc0188133072629f414f85a10b4a29542bd84e307d22834107405f96c600ea02ec0b514f1014e0038066809f001c069400d86860032025c3330019012619a800c808b0c64006403b80e202243ae403980de022436140358486014a019c09b01121b22017c16500f900a616c803a804f001c07b4025800e0252011c31b08f1004e044801300910086003806a802b0064492400b89e60162003c00700130e3c1cb8086800f001c04080090016005401280e2802b00540238007001602040a3800309ae020404586a7014e033c031400b8012001c04084d909b6000c00581a5034203d2005ca0b00461942004c009000e020400582d30416000c0d28201087d001e28b8006801313644e64007804200a40138009015e117c009804900d2001c09d8b508053136406481ce804f145c10d88bb0a2e008601384d909b623641cd80210ca2066c0cf80f4804f145c00a820b004b028c011c39b004307fc10081c6802b0674001400f87c20032001c517000600a40128457001e04540d94003804a008c01080270006005402280b9011e06a447083b711d5009601080270046003c05c81788047008401480270006003c00a81ff01b6080c0808091011e008c0e980fd12e60edc59f815d0a7a06a42998273084203cc0dc4023811e022c04283bd004624f4498892f05da1144025843b076e2cfc0ae853d0a8206a428a85450ad613ec2828273037a035c145828d126a009402e802f0afe0bfc251865109aa251a017c41f05f2251c50b8257047e03bc0c6402585f6009420f88f504ae251a010c015005e22940ff88b70006231c00788b1084605b41768027004622d4025803311960c9c21c8207119e2cfc228853d0a8214cc2b5857f0a0a060c01081d48067009c00788b1116a012c0148015005e22940ff80db119e10ec0cc853d0a6606a4460842101e62342017c015004e000c463800f1162108c0148023005e10940d488b51182040c09e88cf168208fc12684b111a100be01480270006003c01188c71162232c01788d1085a03c405081110c6500be211802f030614c429d8197116900be45a8add0a7a15ac25581d48053003c00a8029041600240518481021900a60078027002a00a405180b903fe08ba014c003001e00240148027002a00bc18f88b10146002410088b502160f7c59f402f801e028c00a839d03fa08040ff8371006a0f140af80188053231c0ef893c801f005410c817b001e116c01781e10a96162401388b5009605bc00188c700520bb4218819f0336232c4608197064e10e420b853d0a8230242b585050892075402f80250afe128c03b402f802a009c007802f033e000c00a804f01d6000c00a805d010a022c047819b00e626f401c88eb1352) (ReplayFast.packedGroup 3 0x6001c0008021000a2b540094005800a00040108025071605345da839b0029001e00e80370003137c01384cf004a001c009802f000204e2003c027004a001c02e802a800f00141a38b5e800b008c001c011003a00241cb80070442007c00283cb001e04bc09683f70882169400d815308d2002c138800301d204d42508ac3078e016420d800c8017004400e800f088200241cb82210a4e0a7c0054005803e004400e801900120e5c003822107ae0fec2d685a70a2616ec01482710006001421e801b092e116c00b805715ae00d200bc469021e0a2407484291296)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17710 : (runProg 6 (evenMask 217) (s17710,get4 s17710 0) p17710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h30 h56 h60 h64 h72 h78 h84 h87 h91 h94 h110 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s17710 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5502 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u87 Z1178 87),(R u49 Z2501 49),(R Z4140 u78 78)⟩,⟨⟨Z247,(R (R (R Z6770 u16 16) u30 30) u94 94),Z247,Z247⟩,(R u91 Z1445 91),(R u56 Z2843 56),(R Z4532 u106 106)⟩,⟨⟨Z512,Z7251,Z512,Z512⟩,(R (R Z1778 u102 102) u106 106),Z3325,Z5005⟩,⟨⟨(R Z906 u20 20),(R (R Z7634 u30 30) u94 94),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u56 Z2057 56),Z3670,(R (R Z5171 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5626 u102 102) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u56 (R u8 Z1221 8) 56),(R u49 Z2531 49),Z4195⟩,⟨⟨Z300,(R (R (R Z6855 u30 30) u64 64) u94 94),Z300,Z300⟩,Z1575,Z2946,(R Z4624 u102 102)⟩,⟨⟨(R Z587 u16 16),(R (R Z7361 u16 16) u64 64),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1841,Z3452,(R (R Z5042 u106 106) u112 112)⟩,⟨⟨(R u84 Z1029 84),(R (R Z7700 u30 30) u94 94),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u45 (R u43 Z2103 43) 45),Z3758,Z5237⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5732 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1309,(R u60 (R u56 Z2645 56) 60),Z4319⟩,⟨⟨(R u8 Z360 8),(R (R Z6992 u30 30) u94 94),(R u8 Z360 8),(R u8 Z360 8)⟩,(R u87 Z1613 87),(R u60 Z3056 60),(R Z4908 u78 78)⟩,⟨⟨(R u45 Z628 45),(R (R Z7456 u30 30) u94 94),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1887,Z3505,(R (R Z5094 u78 78) u102 102)⟩,⟨⟨(R u87 Z1072 87),(R (R Z7779 u30 30) u94 94),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u107 Z2230 107),Z3832,Z5276⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z5778 u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,(R Z1359 u94 94),(R Z2759 u62 62),Z4427⟩,⟨⟨Z465,(R (R (R Z7086 u30 30) u83 83) u94 94),Z465,Z465⟩,Z1668,(R Z3232 u64 64),Z4953⟩,⟨⟨Z809,(R (R (R Z7536 u30 30) u83 83) u94 94),Z809,Z809⟩,Z2017,Z3617,(R (R Z5142 u78 78) u106 106)⟩,⟨⟨(R Z1121 u30 30),Z7803,(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R u107 Z2277 107),(R Z4050 u78 78),(R Z5458 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5601,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u87 Z1188 87),(R u113 Z2509 113),(R Z4152 u78 78)⟩,⟨⟨(R u8 Z258 8),(R (R Z6809 u30 30) u94 94),(R u8 Z258 8),(R u8 Z258 8)⟩,(R u84 Z1453 84),(R u56 Z2850 56),Z4552⟩,⟨⟨(R u43 Z525 43),(R (R Z7260 u30 30) u94 94),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1784,Z3384,Z5012⟩,⟨⟨(R u84 Z924 84),(R (R Z7654 u30 30) u94 94),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u56 Z2061 56),Z3680,(R (R Z5182 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5637,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1238 84),(R u113 Z2551 113),Z4204⟩,⟨⟨(R Z326 u23 23),Z6911,(R Z326 u23 23),(R Z326 u23 23)⟩,(R (R Z1594 u23 23) u27 27),(R u60 Z2961 60),(R Z4646 u102 102)⟩,⟨⟨Z596,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z596,Z596⟩,Z1856,Z3462,(R Z5060 u78 78)⟩,⟨⟨(R u84 Z1033 84),(R (R Z7736 u30 30) u94 94),(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R Z2178 u46 46),Z3762,(R Z5241 u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5746 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1316,Z2681,Z4336⟩,⟨⟨(R u8 Z369 8),(R (R Z7003 u30 30) u94 94),(R u8 Z369 8),(R u8 Z369 8)⟩,(R u91 Z1617 91),(R (R u60 Z3075 60) u64 64),(R Z4914 u78 78)⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z7460 u30 30) u64 64) u94 94),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,(R u45 Z1898 45),Z3524,(R Z5101 u78 78)⟩,⟨⟨Z1093,(R (R Z7783 u30 30) u94 94),Z1093,Z1093⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3860,(R (R Z5298 u106 106) u112 112)⟩⟩,⟨⟨⟨Z182,(R (R Z5802 u106 106) u112 112),Z182,Z182⟩,(R u91 (R Z1411 u83 83) 91),Z2787,(R Z4440 u102 102)⟩,⟨⟨Z475,(R (R Z7139 u30 30) u94 94),Z475,Z475⟩,(R Z1672 u94 94),Z3242,(R Z4960 u106 106)⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R Z7569 u30 30) u94 94),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,Z2028,Z3632,(R (R Z5149 u78 78) u102 102)⟩,⟨⟨Z1128,Z7834,Z1128,Z1128⟩,(R u45 Z2311 45),Z4084,(R Z5465 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5608,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u87 (R Z1195 u83 83) 87),(R u113 Z2518 113),(R (R Z4166 u78 78) u106 106)⟩,⟨⟨Z267,(R Z6847 u64 64),Z267,Z267⟩,(R Z1490 u30 30),(R u56 Z2859 56),(R Z4568 u106 106)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u43 Z1801 43),Z3395,Z5020⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z7659 u30 30) u64 64) u94 94),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,(R u56 Z2066 56),Z3708,Z5212⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5709 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1278 u27 27),(R u113 Z2555 113),Z4220⟩,⟨⟨(R u87 Z343 87),(R (R Z6937 u30 30) u94 94),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u91 (R u87 Z1603 87) 91),(R (R Z2996 u106 106) u124 124),(R Z4656 u112 112)⟩,⟨⟨Z612,(R (R Z7414 u30 30) u94 94),Z612,Z612⟩,Z1870,Z3488,(R (R Z5065 u78 78) u102 102)⟩,⟨⟨(R u84 (R Z1038 u83 83) 84),(R Z7758 u64 64),(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,(R u43 Z2216 43),Z3769,Z5259⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5760,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1327,(R u49 Z2694 49),(R Z4347 u106 106)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z7007 u30 30) u94 94),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,(R (R Z1647 u30 30) u64 64),(R u45 Z3124 45),Z4922⟩,⟨⟨(R Z747 u16 16),(R (R (R Z7492 u30 30) u83 83) u94 94),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1950,Z3585,(R Z5120 u78 78)⟩,⟨⟨Z1099,(R (R Z7788 u30 30) u94 94),Z1099,Z1099⟩,(R u60 (R u43 Z2245 43) 60),Z3868,Z5434⟩⟩,⟨⟨⟨Z194,(R (R Z5827 u102 102) u106 106),Z194,Z194⟩,(R u60 Z1426 60),Z2801,Z4467⟩,⟨⟨Z488,(R (R (R Z7179 u16 16) u30 30) u94 94),Z488,Z488⟩,(R u113 (R u65 Z1714 65) 113),(R (R Z3260 u111 111) u125 125),Z4981⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7597 u30 30) u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R Z2048 u101 101) u111 111),Z3639,(R (R Z5157 u78 78) u102 102)⟩,⟨Z1140,(R u45 (R u43 Z2394 43) 45),(R Z4099 u106 106),Z5480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5616,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1201,(R u49 Z2526 49),(R Z4186 u78 78)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z6851 u30 30) u94 94),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R u56 Z2866 56) u64 64),(R Z4592 u102 102)⟩,⟨⟨Z565,(R (R Z7310 u16 16) u83 83),Z565,Z565⟩,(R u107 Z1818 107),Z3432,(R Z5035 u102 102)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z7677 u64 64),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,(R (R (R Z2096 u102 102) u112 112) u120 120),Z3716,(R Z5216 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5716,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z1292 91),(R u49 Z2579 49),(R Z4236 u112 112)⟩,⟨⟨(R u8 Z354 8),Z6963,(R u8 Z354 8),(R u8 Z354 8)⟩,(R u91 (R u87 Z1609 87) 91),(R u60 (R u43 Z3007 43) 60),(R Z4692 u106 106)⟩,⟨⟨Z617,(R Z7452 u64 64),Z617,Z617⟩,Z1882,Z3496,(R Z5089 u78 78)⟩,⟨⟨Z1042,(R (R (R Z7775 u30 30) u64 64) u94 94),Z1042,Z1042⟩,(R u43 Z2224 43),Z3823,Z5268⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5767 u102 102),(R u8 Z146 8),(R u8 Z146 8)⟩,Z1353,(R u113 Z2720 113),(R Z4352 u112 112)⟩,⟨⟨(R u1 Z414 1),(R Z7026 u64 64),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u126 (R u110 Z3198 110) 126),(R Z4929 u102 102)⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R (R (R Z7531 u30 30) u83 83) u94 94),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,Z1962,Z3613,(R Z5138 u78 78)⟩,⟨⟨Z1107,(R (R Z7792 u30 30) u94 94),Z1107,Z1107⟩,(R u43 Z2249 43),Z3882,(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6722 u30 30) u94 94),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u91 Z1440 91),(R u87 Z2832 87),Z4520⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z7228,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,Z1745,Z3317,(R Z4985 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7601 u30 30) u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u56 Z2052 56),Z3652,(R Z5164 u78 78)⟩,⟨(R Z1146 u94 94),(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z4124 u78 78),(R Z5488 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5598,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u87 Z1182 87),(R u49 Z2505 49),(R Z4146 u78 78)⟩,⟨⟨(R u8 Z249 8),(R (R Z6784 u30 30) u94 94),(R u8 Z249 8),(R u8 Z249 8)⟩,(R u91 (R u84 Z1447 84) 91),(R u56 Z2844 56),(R Z4536 u112 112)⟩,⟨⟨(R u43 Z516 43),Z7254,(R u43 Z516 43),(R u43 Z516 43)⟩,(R Z1780 u102 102),Z3327,(R Z5006 u106 106)⟩,⟨⟨(R Z907 u20 20),(R (R Z7643 u30 30) u94 94),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u8 Z2058 8),Z3672,(R (R Z5172 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5627 u102 102) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u87 (R u84 Z1228 84) 87),(R u49 Z2532 49),Z4196⟩,⟨⟨(R u8 Z302 8),(R Z6873 u64 64),(R u8 Z302 8),(R u8 Z302 8)⟩,Z1576,(R u60 Z2949 60),(R (R Z4628 u102 102) u106 106)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z7362 u16 16) u30 30) u94 94),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1849,Z3454,(R Z5046 u106 106)⟩,⟨⟨(R u84 Z1030 84),(R (R Z7701 u30 30) u94 94),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2175,Z3759,Z5238⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5733 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1310,(R u84 Z2664 84),Z4320⟩,⟨⟨(R u8 Z363 8),(R Z7000 u64 64),(R u8 Z363 8),(R u8 Z363 8)⟩,Z1614,(R u60 Z3067 60),(R Z4910 u78 78)⟩,⟨⟨(R u45 Z634 45),(R (R Z7457 u30 30) u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1888,Z3517,(R Z5095 u78 78)⟩,⟨⟨Z1076,(R (R Z7780 u30 30) u94 94),Z1076,Z1076⟩,(R u107 Z2238 107),Z3854,(R (R Z5286 u102 102) u106 106)⟩⟩,⟨⟨⟨Z176,(R Z5782 u112 112),Z176,Z176⟩,(R u91 (R Z1407 u83 83) 91),(R u126 Z2769 126),Z4428⟩,⟨⟨Z466,(R (R Z7098 u30 30) u94 94),Z466,Z466⟩,Z1669,(R Z3234 u64 64),Z4955⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z7537 u30 30) u83 83) u94 94),(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z825 u72 72) u78 78) u112 112)⟩,Z2018,Z3618,(R (R Z5143 u78 78) u112 112)⟩,⟨⟨Z1124,Z7818,Z1124,Z1124⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z4052 u78 78),(R Z5459 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5602 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u87 Z1189 87),(R u113 Z2513 113),(R Z4156 u78 78)⟩,⟨⟨(R u8 Z261 8),(R (R Z6820 u30 30) u94 94),(R u8 Z261 8),(R u8 Z261 8)⟩,Z1466,(R u56 Z2852 56),(R Z4560 u102 102)⟩,⟨⟨(R u43 Z530 43),(R (R Z7261 u30 30) u94 94),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u43 Z1789 43),Z3388,Z5014⟩,⟨⟨(R u84 Z925 84),(R (R Z7655 u30 30) u94 94),(R u84 Z925 84),(R u84 Z925 84)⟩,(R u56 Z2063 56),Z3684,(R (R Z5186 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5638 u106 106) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1254,(R u113 Z2552 113),Z4209⟩,⟨⟨(R u87 Z340 87),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u91 Z1599 91),(R u60 Z2962 60),(R Z4647 u102 102)⟩,⟨⟨Z602,(R (R Z7376 u16 16) u64 64),Z602,Z602⟩,Z1858,Z3464,(R Z5062 u78 78)⟩,⟨⟨(R u84 Z1034 84),(R (R Z7737 u30 30) u94 94),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u43 Z2212 43),Z3763,(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5754,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1321,(R u49 Z2682 49),(R Z4337 u102 102)⟩,⟨⟨(R u8 Z372 8),(R (R Z7004 u30 30) u94 94),(R u8 Z372 8),(R u8 Z372 8)⟩,(R u87 Z1618 87),(R (R u60 Z3077 60) u64 64),(R (R Z4915 u78 78) u106 106)⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z7468,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,(R u45 Z1899 45),Z3533,(R Z5116 u78 78)⟩,⟨⟨Z1095,(R (R Z7784 u30 30) u94 94),Z1095,Z1095⟩,Z2242,Z3861,(R Z5302 u106 106)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5806 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u91 (R Z1412 u83 83) 91),(R u56 Z2789 56),Z4444⟩,⟨⟨Z477,(R (R Z7140 u30 30) u94 94),Z477,Z477⟩,(R Z1673 u94 94),Z3244,(R Z4961 u112 112)⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u112 112),(R (R Z7579 u30 30) u94 94),(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z829 u72 72) u78 78) u112 112)⟩,Z2032,Z3633,(R Z5150 u78 78)⟩,⟨⟨Z1131,(R Z7836 u64 64),Z1131,Z1131⟩,(R (R u45 Z2312 45) u46 46),(R Z4092 u102 102),(R Z5467 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5610,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 (R Z1196 u83 83) 87),(R u113 Z2521 113),(R (R Z4168 u78 78) u106 106)⟩,⟨⟨Z272,(R (R Z6848 u30 30) u94 94),Z272,Z272⟩,Z1492,(R (R u56 Z2861 56) u64 64),(R Z4570 u112 112)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z7291 u64 64),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u43 Z1802 43),Z3399,(R Z5029 u102 102)⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z7661,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,(R u8 Z2067 8),Z3710,Z5213⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5710,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1281 91),(R u113 Z2556 113),(R Z4224 u102 102)⟩,⟨⟨(R u87 Z345 87),Z6939,(R u87 Z345 87),(R u87 Z345 87)⟩,(R u91 Z1604 91),Z2999,Z4672⟩,⟨⟨Z614,(R (R Z7425 u30 30) u94 94),Z614,Z614⟩,Z1875,Z3489,(R (R Z5067 u78 78) u106 106)⟩,⟨⟨(R u84 (R Z1039 u83 83) 84),(R Z7767 u64 64),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,(R u43 Z2218 43),Z3771,(R Z5262 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5761 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1341,(R u49 Z2700 49),(R Z4348 u106 106)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z7008 u30 30) u64 64) u94 94),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u45 Z3125 45),Z4924⟩,⟨⟨(R Z748 u16 16),(R (R (R Z7513 u30 30) u83 83) u94 94),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1955,Z3591,(R (R Z5121 u78 78) u106 106)⟩,⟨⟨Z1101,(R (R Z7789 u30 30) u94 94),Z1101,Z1101⟩,(R u43 Z2246 43),Z3875,(R Z5435 u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5831 u102 102) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u60 Z1429 60),Z2804,Z4468⟩,⟨⟨Z499,(R (R Z7187 u16 16) u64 64),Z499,Z499⟩,(R u113 (R u65 Z1720 65) 113),(R (R Z3263 u111 111) u125 125),Z4982⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7598 u30 30) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2049,Z3641,(R Z5158 u78 78)⟩,⟨(R Z1142 u94 94),(R u45 (R u43 Z2395 43) 45),(R Z4104 u112 112),(R (R Z5482 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5618,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u8 Z1215 8),(R u49 Z2528 49),(R Z4188 u78 78)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z6852 u30 30) u94 94),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,(R (R (R Z1516 u77 77) u94 94) u125 125),(R u49 Z2902 49),(R Z4600 u106 106)⟩,⟨⟨Z573,(R (R (R Z7334 u16 16) u30 30) u94 94),Z573,Z573⟩,(R u107 Z1827 107),Z3433,(R Z5036 u106 106)⟩,⟨⟨(R u84 Z1026 84),(R Z7681 u64 64),(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R (R (R (R Z2099 u72 72) u102 102) u112 112) u120 120),Z3733,(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5724,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z1293 91),(R u49 Z2588 49),Z4252⟩,⟨⟨(R u8 Z356 8),(R (R Z6973 u30 30) u94 94),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u91 Z1610 91),(R u107 (R u91 Z3041 91) 107),(R Z4706 u112 112)⟩,⟨⟨(R u45 Z622 45),(R (R Z7453 u30 30) u94 94),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1884,Z3498,(R Z5091 u78 78)⟩,⟨⟨(R Z1065 u23 23),(R (R Z7776 u30 30) u94 94),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u43 Z2225 43),Z3829,(R Z5269 u102 102)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z5768 u106 106),(R u8 Z152 8),(R u8 Z152 8)⟩,(R Z1354 u94 94),Z2734,Z4365⟩,⟨⟨(R u65 Z440 65),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1659,(R u126 (R u110 Z3201 110) 126),(R Z4931 u106 106)⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R (R (R Z7532 u30 30) u83 83) u94 94),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,(R Z1965 u46 46),Z3614,(R Z5139 u78 78)⟩,⟨⟨Z1108,(R (R (R Z7793 u30 30) u64 64) u94 94),Z1108,Z1108⟩,(R u60 (R u43 Z2250 43) 60),Z3883,Z5442⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6724,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u91 (R u84 Z1441 84) 91),(R u87 Z2833 87),(R Z4524 u102 102)⟩,⟨⟨(R Z509 u106 106),(R (R Z7229 u30 30) u94 94),(R Z509 u106 106),(R Z509 u106 106)⟩,Z1754,Z3319,(R Z4986 u112 112)⟩,⟨⟨Z883,(R (R Z7602 u30 30) u94 94),Z883,Z883⟩,(R u8 Z2053 8),Z3654,(R (R Z5165 u78 78) u102 102)⟩,⟨(R Z1147 u94 94),(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z4130 u78 78),(R Z5489 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5599,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u87 Z1183 87),(R u113 Z2507 113),(R Z4148 u78 78)⟩,⟨⟨(R u8 Z250 8),Z6786,(R u8 Z250 8),(R u8 Z250 8)⟩,(R u84 Z1450 84),(R u56 Z2846 56),Z4549⟩,⟨⟨(R u43 Z519 43),(R Z7256 u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1781 u106 106),Z3357,(R Z5007 u112 112)⟩,⟨⟨(R u84 Z920 84),(R (R Z7652 u30 30) u94 94),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u56 (R u8 Z2059 8) 56),Z3677,(R (R Z5173 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5631 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u87 Z1229 87),(R u113 Z2549 113),Z4201⟩,⟨⟨(R u8 Z305 8),(R (R Z6892 u30 30) u94 94),(R u8 Z305 8),(R u8 Z305 8)⟩,Z1582,(R u60 Z2950 60),(R (R Z4632 u102 102) u112 112)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z7364 u16 16) u30 30) u94 94),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1850,Z3458,(R Z5050 u112 112)⟩,⟨⟨(R u84 Z1031 84),(R (R Z7703 u30 30) u94 94),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R Z2176 u46 46),Z3760,(R Z5239 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5738 u106 106) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1311,(R u84 Z2670 84),Z4325⟩,⟨⟨(R u8 Z365 8),(R (R Z7001 u30 30) u94 94),(R u8 Z365 8),(R u8 Z365 8)⟩,(R u91 (R u87 Z1615 87) 91),(R (R u60 Z3073 60) u64 64),(R Z4911 u78 78)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z7458 u30 30) u94 94),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,Z1889,Z3519,(R (R Z5096 u78 78) u106 106)⟩,⟨⟨(R u87 Z1082 87),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u107 Z2239 107),Z3858,(R (R Z5287 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5790 u102 102) u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,(R u91 (R Z1408 u83 83) 91),(R u126 Z2778 126),Z4430⟩,⟨⟨Z471,(R (R Z7109 u30 30) u94 94),Z471,Z471⟩,Z1670,(R Z3235 u64 64),Z4956⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R (R (R Z7538 u30 30) u64 64) u83 83) u94 94),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,Z2020,Z3619,(R Z5147 u78 78)⟩,⟨⟨Z1125,Z7819,Z1125,Z1125⟩,(R u45 Z2309 45),Z4056,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5603 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 Z1190 87),(R u113 Z2515 113),(R (R Z4160 u78 78) u102 102)⟩,⟨⟨(R u8 Z262 8),(R (R Z6830 u30 30) u94 94),(R u8 Z262 8),(R u8 Z262 8)⟩,Z1477,(R u56 Z2853 56),Z4564⟩,⟨⟨(R u107 Z542 107),(R (R Z7262 u30 30) u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u43 Z1792 43),Z3392,(R Z5015 u106 106)⟩,⟨⟨Z927,(R (R Z7656 u30 30) u94 94),Z927,Z927⟩,(R u8 Z2064 8),Z3688,Z5209⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5646 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1273,(R u113 Z2553 113),Z4212⟩,⟨⟨Z341,(R Z6926 u16 16),Z341,Z341⟩,(R u87 Z1600 87),(R u126 Z2979 126),(R Z4648 u102 102)⟩,⟨⟨Z604,(R Z7398 u83 83),Z604,Z604⟩,Z1862,Z3465,(R Z5063 u78 78)⟩,⟨⟨(R u84 (R Z1036 u83 83) 84),(R (R Z7739 u30 30) u94 94),(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,(R u43 Z2213 43),Z3764,Z5246⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5755 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1322,(R u49 Z2688 49),Z4344⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z7005 u30 30) u94 94),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,Z1625,(R (R u60 Z3078 60) u64 64),(R (R Z4916 u78 78) u112 112)⟩,⟨⟨Z724,Z7475,Z724,Z724⟩,(R u45 Z1905 45),Z3555,(R Z5117 u78 78)⟩,⟨⟨Z1096,(R (R (R Z7786 u30 30) u64 64) u94 94),Z1096,Z1096⟩,(R u43 Z2243 43),Z3863,(R Z5306 u112 112)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5817 u102 102) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1413,(R u56 Z2792 56),(R Z4452 u112 112)⟩,⟨⟨Z478,(R (R Z7141 u30 30) u94 94),Z478,Z478⟩,(R u49 (R u1 Z1688 1) 49),Z3246,Z4965⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7588 u30 30) u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z2044 u101 101) u111 111),Z3635,(R (R Z5152 u78 78) u112 112)⟩,⟨⟨Z1133,(R Z7839 u64 64),Z1133,Z1133⟩,(R u45 (R u43 Z2383 43) 45),Z4096,(R Z5468 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5611 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1198 87),Z2522,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z6849 u30 30) u94 94),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1503,(R (R u56 Z2864 56) u64 64),(R Z4572 u112 112)⟩,⟨⟨(R u107 Z551 107),(R Z7297 u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1807,Z3413,(R (R Z5030 u102 102) u106 106)⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z7673,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u56 (R u8 Z2068 8) 56),Z3713,(R Z5214 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5711 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1283 91),(R u113 Z2557 113),Z4228⟩,⟨⟨(R u87 Z346 87),(R (R (R Z6950 u30 30) u83 83) u94 94),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u91 Z1605 91),(R u60 (R u43 Z3002 43) 60),(R (R Z4674 u106 106) u112 112)⟩,⟨⟨Z615,(R (R Z7435 u30 30) u94 94),Z615,Z615⟩,Z1876,Z3491,(R (R Z5068 u78 78) u112 112)⟩,⟨⟨(R u84 (R Z1040 u83 83) 84),(R (R Z7769 u30 30) u94 94),(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,(R u43 Z2222 43),Z3773,(R Z5263 u112 112)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R (R Z5762 u102 102) u106 106),(R Z139 u83 83),(R Z139 u83 83)⟩,Z1342,(R u113 Z2708 113),(R Z4349 u112 112)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z7016,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u126 Z3195 126),Z4926⟩,⟨⟨(R Z749 u16 16),(R (R (R Z7522 u30 30) u83 83) u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1956,Z3595,(R (R Z5122 u78 78) u112 112)⟩,⟨⟨Z1102,(R (R (R Z7790 u30 30) u64 64) u94 94),Z1102,Z1102⟩,(R u43 Z2247 43),Z3880,Z5436⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5838 u106 106) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u60 Z1432 60),(R u87 Z2828 87),Z4514⟩,⟨⟨(R Z506 u78 78),(R (R Z7193 u30 30) u94 94),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1731,(R u126 Z3294 126),(R Z4983 u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7599 u30 30) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2050,Z3645,(R (R Z5159 u78 78) u106 106)⟩,⟨(R Z1143 u94 94),(R (R Z2456 u46 46) u64 64),Z4120,(R (R Z5483 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5624,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u56 Z1216 56),(R u49 Z2529 49),Z4193⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z6853 u30 30) u94 94),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R (R Z1518 u77 77) u125 125),(R u113 Z2928 113),(R Z4604 u112 112)⟩,⟨⟨Z579,(R (R Z7342 u16 16) u64 64),Z579,Z579⟩,(R u107 Z1828 107),Z3434,(R Z5037 u112 112)⟩,⟨⟨(R u84 Z1027 84),(R (R Z7688 u30 30) u94 94),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R (R (R Z2100 u72 72) u112 112) u120 120),Z3735,Z5221⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5726 u102 102) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1305,Z2628,Z4317⟩,⟨⟨(R u8 Z357 8),Z6976,(R u8 Z357 8),(R u8 Z357 8)⟩,(R u91 Z1611 91),(R u107 (R u91 Z3044 91) 107),(R Z4708 u112 112)⟩,⟨⟨(R u45 Z625 45),(R (R Z7454 u30 30) u94 94),(R u45 Z625 45),(R u45 Z625 45)⟩,Z1885,Z3500,(R Z5092 u78 78)⟩,⟨⟨(R Z1068 u23 23),(R (R Z7777 u30 30) u94 94),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u107 Z2228 107),Z3830,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5769 u112 112),(R u8 Z159 8),(R u8 Z159 8)⟩,(R Z1355 u94 94),(R u56 Z2747 56),Z4368⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z7062 u16 16),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,Z1660,(R u126 (R (R Z3206 u94 94) u125 125) 126),(R Z4932 u112 112)⟩,⟨⟨(R Z775 u111 111),(R (R (R Z7534 u30 30) u83 83) u94 94),(R Z775 u111 111),(R Z775 u111 111)⟩,(R Z1967 u46 46),Z3615,(R (R Z5140 u78 78) u102 102)⟩,⟨⟨Z1111,(R (R (R Z7795 u30 30) u64 64) u94 94),Z1111,Z1111⟩,(R u43 Z2251 43),Z3884,Z5454⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6739 u30 30) u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u91 Z1442 91),(R Z2834 u120 120),Z4528⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z7239 u30 30) u94 94),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z1755,Z3321,Z4990⟩,⟨⟨(R Z904 u20 20),(R (R Z7603 u30 30) u94 94),(R Z904 u20 20),(R Z904 u20 20)⟩,Z2054,Z3661,(R (R (R Z5166 u78 78) u102 102) u106 106)⟩,⟨(R u87 Z1176 87),(R u49 Z2492 49),(R Z4132 u78 78),(R (R Z5494 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5600 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u87 Z1184 87),(R u113 Z2508 113),(R Z4150 u78 78)⟩,⟨⟨Z256,(R (R (R Z6797 u30 30) u83 83) u94 94),Z256,Z256⟩,Z1451,(R u56 Z2847 56),Z4551⟩,⟨⟨(R u43 Z521 43),(R (R Z7258 u30 30) u94 94),(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R Z1782 u102 102) u106 106),Z3375,Z5011⟩,⟨⟨(R u84 Z923 84),(R (R Z7653 u30 30) u94 94),(R u84 Z923 84),(R u84 Z923 84)⟩,Z2060,Z3679,(R (R (R Z5178 u78 78) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5633 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u87 (R u84 Z1232 84) 87),(R u113 Z2550 113),Z4203⟩,⟨⟨(R u8 Z309 8),(R (R Z6908 u30 30) u94 94),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1588,(R u60 Z2960 60),(R Z4645 u102 102)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z7366 u16 16) u30 30) u94 94),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1853,Z3460,(R Z5058 u78 78)⟩,⟨⟨(R u84 Z1032 84),(R (R Z7734 u30 30) u94 94),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R Z2177 u46 46),Z3761,Z5240⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5742 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1315,(R (R Z2675 u120 120) u124 124),Z4328⟩,⟨⟨(R u8 Z366 8),(R (R Z7002 u30 30) u94 94),(R u8 Z366 8),(R u8 Z366 8)⟩,(R u91 (R u87 Z1616 87) 91),(R (R u60 Z3074 60) u64 64),(R Z4912 u78 78)⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R (R Z7459 u30 30) u94 94),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,(R u45 Z1892 45),Z3521,(R (R Z5097 u78 78) u112 112)⟩,⟨⟨(R u87 Z1083 87),(R (R Z7782 u30 30) u94 94),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u107 Z2240 107),Z3859,(R Z5291 u102 102)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5801,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u91 Z1409 91),(R (R Z2783 u102 102) u120 120),Z4432⟩,⟨⟨Z472,(R (R Z7138 u30 30) u94 94),Z472,Z472⟩,Z1671,(R Z3236 u64 64),Z4959⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R (R Z7556 u64 64) u83 83),(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,Z2021,Z3620,(R Z5148 u78 78)⟩,⟨⟨Z1127,(R Z7822 u64 64),Z1127,Z1127⟩,(R u45 Z2310 45),Z4080,Z5464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5607,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u87 Z1194 87),(R u113 Z2516 113),(R Z4164 u78 78)⟩,⟨⟨(R u8 Z263 8),(R (R Z6839 u30 30) u94 94),(R u8 Z263 8),(R u8 Z263 8)⟩,(R Z1489 u30 30),(R u56 Z2856 56),(R Z4566 u106 106)⟩,⟨⟨(R u107 Z545 107),(R (R Z7263 u30 30) u94 94),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u43 Z1793 43),Z3393,(R Z5016 u112 112)⟩,⟨⟨Z934,(R (R Z7658 u30 30) u94 94),Z934,Z934⟩,(R u56 (R u8 Z2065 8) 56),Z3707,Z5211⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5708,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1276 u27 27),(R u113 Z2554 113),Z4216⟩,⟨⟨(R u87 Z342 87),(R (R Z6931 u16 16) u64 64),(R u87 Z342 87),(R u87 Z342 87)⟩,Z1601,(R u126 Z2990 126),(R Z4652 u106 106)⟩,⟨⟨Z609,(R (R (R Z7402 u30 30) u83 83) u94 94),Z609,Z609⟩,Z1863,Z3467,(R Z5064 u78 78)⟩,⟨⟨(R u84 (R Z1037 u83 83) 84),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,(R u43 Z2214 43),Z3767,Z5258⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5756 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1323,(R u49 Z2693 49),(R Z4345 u106 106)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z7006 u30 30) u94 94),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,Z1630,(R u45 Z3121 45),(R Z4920 u78 78)⟩,⟨⟨(R Z746 u16 16),(R Z7478 u64 64),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1913,Z3582,(R (R Z5119 u78 78) u102 102)⟩,⟨⟨Z1098,(R (R Z7787 u30 30) u94 94),Z1098,Z1098⟩,(R u43 Z2244 43),Z3866,Z5433⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z5823 u102 102) u106 106) u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1425,(R u56 Z2795 56),Z4465⟩,⟨⟨Z485,(R (R (R Z7144 u30 30) u64 64) u94 94),Z485,Z485⟩,(R u49 (R u1 Z1697 1) 49),(R (R Z3258 u111 111) u125 125),Z4980⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7596 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z2046 u101 101) u111 111),Z3637,(R Z5156 u78 78)⟩,⟨⟨Z1137,(R Z7841 u64 64),Z1137,Z1137⟩,(R u45 (R u43 Z2393 43) 45),(R Z4097 u106 106),Z5472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5612 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u87 (R Z1199 u83 83) 87),(R u49 Z2525 49),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z6850 u30 30) u94 94),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,(R (R Z1514 u94 94) u125 125),(R (R u56 Z2865 56) u64 64),Z4588⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R u107 Z1815 107),Z3417,(R (R Z5031 u102 102) u112 112)⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z7675,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,(R u56 (R u8 Z2069 8) 56),Z3715,Z5215⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5712 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z1284 91),(R u113 Z2558 113),(R Z4232 u106 106)⟩,⟨⟨(R Z348 u72 72),(R (R Z6962 u30 30) u94 94),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u87 Z1606 87),(R u60 (R u43 Z3005 43) 60),(R (R Z4676 u106 106) u112 112)⟩,⟨⟨Z616,(R (R Z7444 u30 30) u94 94),Z616,Z616⟩,Z1879,Z3495,(R Z5072 u78 78)⟩,⟨⟨(R u84 Z1041 84),(R (R Z7771 u30 30) u94 94),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u43 Z2223 43),Z3816,Z5267⟩⟩,⟨⟨⟨Z141,(R (R Z5763 u102 102) u112 112),Z141,Z141⟩,Z1343,(R u113 Z2714 113),(R Z4351 u112 112)⟩,⟨⟨Z406,Z7022,Z406,Z406⟩,(R (R Z1650 u16 16) u64 64),(R u126 (R u110 Z3196 110) 126),Z4927⟩,⟨⟨Z758,(R (R Z7530 u64 64) u83 83),Z758,Z758⟩,Z1959,Z3609,(R Z5126 u78 78)⟩,⟨⟨Z1105,(R (R Z7791 u30 30) u94 94),Z1105,Z1105⟩,(R u60 (R u43 Z2248 43) 60),Z3881,(R Z5437 u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5856 u106 106) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1434 u20 20) u27 27),(R u87 Z2831 87),Z4516⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z7218 u30 30) u94 94),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,Z1742,(R (R (R Z3315 u112 112) u120 120) u124 124),Z4984⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7600 u30 30) u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2051,Z3649,(R (R Z5160 u78 78) u112 112)⟩,⟨(R Z1145 u94 94),(R (R Z2457 u16 16) u46 46),(R Z4122 u78 78),(R Z5487 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5625 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u56 (R u8 Z1217 8) 56),(R u49 Z2530 49),Z4194⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z6854 u30 30) u94 94),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,Z1572,(R (R Z2942 u105 105) u125 125),Z4620⟩,⟨⟨(R Z586 u16 16),(R (R (R Z7353 u16 16) u30 30) u94 94),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1837,Z3451,Z5041⟩,⟨⟨(R u84 Z1028 84),(R (R Z7698 u30 30) u94 94),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R (R (R (R Z2101 u72 72) u102 102) u112 112) u120 120),Z3756,Z5236⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5731 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1307,(R u60 (R u56 Z2633 56) 60),Z4318⟩,⟨⟨(R u8 Z359 8),(R (R Z6983 u30 30) u94 94),(R u8 Z359 8),(R u8 Z359 8)⟩,(R u87 Z1612 87),(R u107 (R u91 Z3045 91) 107),(R Z4906 u78 78)⟩,⟨⟨(R u45 Z627 45),(R (R Z7455 u30 30) u94 94),(R u45 Z627 45),(R u45 Z627 45)⟩,Z1886,Z3501,(R Z5093 u78 78)⟩,⟨⟨(R u87 Z1070 87),(R (R Z7778 u30 30) u94 94),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u107 Z2229 107),Z3831,(R Z5272 u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5774 u106 106) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,(R Z1356 u94 94),(R u56 Z2750 56),Z4425⟩,⟨⟨Z459,(R (R Z7073 u30 30) u94 94),Z459,Z459⟩,Z1661,Z3211,Z4936⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R (R Z7535 u30 30) u83 83) u94 94),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,Z1996,Z3616,(R Z5141 u78 78)⟩,⟨⟨Z1114,(R (R (R Z7796 u30 30) u64 64) u94 94),Z1114,Z1114⟩,(R u60 (R u43 Z2252 43) 60),Z3885,Z5455⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6755 u30 30) u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u91 (R u84 Z1444 84) 91),(R u56 Z2841 56),(R Z4530 u106 106)⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z7248 u30 30) u94 94),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,Z1756,Z3322,Z5002⟩,⟨⟨(R Z905 u20 20),(R (R (R Z7604 u30 30) u64 64) u94 94),(R Z905 u20 20),(R Z905 u20 20)⟩,(R u56 Z2055 56),Z3665,(R (R (R Z5167 u78 78) u102 102) u112 112)⟩,⟨(R u87 Z1177 87),(R u49 Z2495 49),(R Z4138 u78 78),(R Z5498 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17710 ok17710)
