import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s13459 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 114361021104176) (lf 1106053) (lf 1106053)) (lf 9076626847213796245654) (lf 16040911015) (lf 8264852992934283558928)) (node (lf 43432789811215) (lf 114912455614661) (lf 16846332147) (lf 819749700785061918)) (node (lf 972878684850667668) (lf 132505178546321) (lf 3522833) (lf 15033172014)) (node (lf 128104447385737) (lf 1728715) (lf 819744752043212816) (lf 1071972722542493758))) (node (node (node (lf 13221568645) (lf 7674593222366639472676) (lf 13221568645) (lf 13221568645)) (lf 864792845495894168) (lf 16040943819) (lf 8264961079325340647440)) (node (lf 1225023080250851336) (lf 12249124504285802504260) (lf 17114783975) (lf 123155906297886)) (node (lf 87421577519247) (lf 134704470204565) (lf 3506487) (lf 8265096208204882935862)) (node (lf 61026049810447) (lf 1810637) (lf 13087637550) (lf 6789140484234552836104))) (node (node (node (lf 1122313) (lf 8560118003799113007142) (lf 1122313) (lf 1122313)) (lf 141300197744817) (lf 140203907735787) (lf 711652307095502872)) (node (lf 117108257235091) (lf 1712209) (lf 1153056760108089528) (lf 139649252048936)) (node (lf 30239724216359) (lf 1728663) (lf 3375457) (lf 131956428636256)) (node (lf 132504104607889) (lf 1153045214564942040) (lf 109964249595950) (lf 1153055654153191432))) (node (node (node (lf 7379454317793297612932) (lf 8781505964177399201848) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7822338331541218279556) (lf 13577312605488242360368) (lf 109961363914776)) (node (lf 10671546503) (lf 62128917192777) (lf 9445881521099734106334) (lf 13691617356)) (node (lf 57728185999399) (lf 1843417) (lf 3449251) (lf 1004392885984198664)) (node (lf 958485) (lf 8929278100447367282850) (lf 1080980469741125716) (lf 127553281785876)))) (node (node (node (node (lf 1597573) (lf 127555295051826) (lf 1597573) (lf 1597573)) (lf 3825655849) (lf 62129453998121) (lf 864783497095872528)) (node (lf 113809185431691) (lf 8560262138234951729288) (lf 9224480056519836713138) (lf 10603577374)) (node (lf 1269907) (lf 8855446076609906933904) (lf 3473689) (lf 131954281152558)) (node (lf 8560118009301034123400) (lf 1663131) (lf 10939990040) (lf 1062977069569114216))) (node (node (node (lf 11074183301) (lf 7674638258362913259556) (lf 11074183301) (lf 11074183301)) (lf 69823216672799) (lf 7584194637) (lf 112159850332176)) (node (lf 14026940559) (lf 100949364644900102929465358) (lf 17249001705) (lf 8265060166213724373022)) (node (lf 999903581552459918) (lf 729159) (lf 3424585) (lf 13825998926)) (node (lf 26941189333009) (lf 778271) (lf 1597612) (lf 6789149491433807593480))) (node (node (node (lf 40134926082057) (lf 8781505954281794551846) (lf 40134926082057) (lf 40134926082057)) (lf 140750441922744) (lf 140203907735759) (lf 8855148807692109463576)) (node (lf 14295408773) (lf 44535523155985) (lf 17114816755) (lf 100067101294638)) (node (lf 1035920284480454790) (lf 9076798002143725928598) (lf 3490145) (lf 1008916280579457096)) (node (lf 1089971177395601554) (lf 1892581) (lf 1573027) (lf 96766553096206))) (node (node (node (lf 1400971) (lf 1153051260938453072) (lf 1400971) (lf 1400971)) (lf 5302198343) (lf 132507192074449) (lf 131951596797976)) (node (lf 31337759301641) (lf 114912858317001) (lf 9408965512754617893054) (lf 16107536496)) (node (lf 57727649128485) (lf 1777817) (lf 3416479) (lf 14966439950)) (node (lf 93696104730989123407855638) (lf 15638241445) (lf 6715299469142098378768) (lf 96768029491236)))) (node (node (node (node (lf 1597575) (lf 134152767569976) (lf 1597575) (lf 1597575)) (lf 106115288719513) (lf 16175145161) (lf 900814493138354192)) (node (lf 113810124955787) (lf 13893214411) (lf 134706416615636) (lf 954849988058660894)) (node (lf 1269909) (lf 1745107) (lf 3440927) (lf 1144037459110920238)) (node (lf 15906250925) (lf 6510321741) (lf 13087522846) (lf 90169080578056))) (node (node (node (lf 10134560903) (lf 1153022670682914852) (lf 10134560903) (lf 10134560903)) (lf 140200686117023) (lf 132507057627309) (lf 131951059927056)) (node (lf 936845489248256136) (lf 131405666967695) (lf 16443580601) (lf 11544100904)) (node (lf 1400995) (lf 974919) (lf 3391821) (lf 17047224446)) (node (lf 106114751766697) (lf 1826975) (lf 123156846370912) (lf 7010528434717234380808))) (node (node (node (lf 110511187370119) (lf 7674674293757002055728) (lf 110511187370119) (lf 110511187370119)) (lf 1614019) (lf 1144046262788341966) (lf 94568200912920)) (node (lf 3691192343) (lf 53331750412305) (lf 1711434936395595868) (lf 123156845821998)) (node (lf 26940786663461) (lf 6510288969) (lf 3211625) (lf 1144027567935701070)) (node (lf 417813) (lf 1876131) (lf 13691805772) (lf 7010555459613533536270))) (node (node (lf 1417355) (lf 15503843527) (lf 141303419347153) (lf 8855355973274968883224)) (node (lf 10330573028832560988168) (lf 132505178595529) (lf 141304358904001) (lf 1144046258291196016)) (node (lf 57728186064937) (lf 1007691) (lf 3408255) (lf 1004393987374891044)) (node (lf 105015777091735) (lf 16443547813) (lf 8264825971336519286800) (lf 134151425392676)))) (node (node (node (node (lf 7158066364012550996100) (lf 17181474884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 106115288604825) (lf 16040960235) (lf 105562780319760)) (node (lf 927820697673220230) (lf 1679437) (lf 2023655) (lf 8264961087021922041886)) (node (lf 10551960965571011592206) (lf 1744981) (lf 3424553) (lf 123157516910646)) (node (lf 34637904994347) (lf 761933) (lf 900827139132686376) (lf 127552476479496))) (node (node (node (lf 11208351879) (lf 8560081975002093977638) (lf 11208351879) (lf 11208351879)) (lf 1144019871287656606) (lf 69826572574799) (lf 8265060158517142978576)) (node (lf 12013756563) (lf 8191291231262545068174) (lf 1153056760913527000) (lf 12886278184)) (node (lf 8412490009117514285188) (lf 1777863) (lf 3539279) (lf 139651667968076)) (node (lf 132503030833297) (lf 1585320401457348696) (lf 107214597963822) (lf 6789203534629336137736))) (node (node (node (lf 110511187435657) (lf 8707718983484380266544) (lf 110511187435657) (lf 110511187435657)) (lf 46734412161093) (lf 62129856913457) (lf 10200924184)) (node (lf 10268893319) (lf 44535388905489) (lf 14093884496544365527102) (lf 927841590339813430)) (node (lf 31339370061863) (lf 14564368585) (lf 3457393) (lf 9371954909019137376334)) (node (lf 466965) (lf 1892515) (lf 15033983072) (lf 90169885884436))) (node (node (lf 1417349) (lf 1646665) (lf 9445818464107210014896) (lf 92369580261406)) (node (lf 101715094446217) (lf 132505178579145) (lf 141303419248833) (lf 1572910)) (node (lf 101716168335525) (lf 2056413) (lf 3539327) (lf 1044957720237375526)) (node (lf 105015642841255) (lf 16577798375) (lf 6715326490739862650896) (lf 129753513033766))))) (node (node (node (node (node (lf 1138821) (lf 127555160834096) (lf 1138821) (lf 1138821)) (lf 9076653869361651826838) (lf 15503777959) (lf 8855148803294062952464)) (node (lf 43433863553039) (lf 8560262142083443769540) (lf 16443662515) (lf 11544018974)) (node (lf 972878684850667656) (lf 8265082710607389065360) (lf 3375385) (lf 16107044910)) (node (lf 101716705222793) (lf 2056403) (lf 10939924496) (lf 1071979319612260414))) (node (node (node (lf 1220741) (lf 8560036937906308562980) (lf 1220741) (lf 1220741)) (lf 1564735) (lf 16040943787) (lf 9371765723749927010320)) (node (lf 1225023082331250702) (lf 1695823) (lf 17114783927) (lf 131951999451166)) (node (lf 105014031999119) (lf 9003002018649834406084) (lf 3522871) (lf 9371954895824997842998)) (node (lf 61027123585063) (lf 794719) (lf 100067102187574) (lf 8560027915313891016712))) (node (node (node (lf 22541666230281) (lf 8707691956389057855526) (lf 22541666230281) (lf 22541666230281)) (lf 141300197695665) (lf 132507192090831) (lf 6715326495137909162008)) (node (lf 14295408787) (lf 44535523156041) (lf 1153055660596461752) (lf 900825489865244712)) (node (lf 100616656707719) (lf 2023623) (lf 3408225) (lf 139653010145376)) (node (lf 1080969475564830864) (lf 1153045214564942032) (lf 112163272884270) (lf 81373390077966))) (node (node (node (lf 7379454317793767399558) (lf 1153049060304551992) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8412634141899923931268) (lf 13577312604388730732592) (lf 112160387203096)) (node (lf 12282224791) (lf 53331750363153) (lf 9445881521099733975230) (lf 13825835086)) (node (lf 57727112241161) (lf 15101272217) (lf 3219847) (lf 950356287525617672)) (node (lf 1499191) (lf 15906709733) (lf 1080980471888609364) (lf 134150351650836)))) (node (node (node (node (lf 1138823) (lf 129754318340146) (lf 1138823) (lf 1138823)) (lf 3825655833) (lf 13282160193960349040680) (lf 94567664042000)) (node (lf 87420906365063) (lf 8560262142083443769480) (lf 2007157) (lf 105563719843870)) (node (lf 1269899) (lf 8855446076609772716176) (lf 3522841) (lf 139650862661678)) (node (lf 8560118009301034107016) (lf 2056347) (lf 13087473688) (lf 1071984268823871592))) (node (node (node (lf 13221666949) (lf 8560081973902582349860) (lf 13221666949) (lf 13221666949)) (lf 69823216607263) (lf 7315693645) (lf 113259361976336)) (node (lf 97316511015049) (lf 100949364644900102929432590) (lf 17249001657) (lf 8855355976573503766558)) (node (lf 999903581552427150) (lf 974937) (lf 3457353) (lf 14228652116)) (node (lf 62125695688745) (lf 1843423) (lf 109962706837576) (lf 7010510420318724866056))) (node (node (node (lf 84122371432583) (lf 1153025969352065062) (lf 84122371432583) (lf 84122371432583)) (lf 140750441922736) (lf 1144046262788374758) (lf 9371657641756916432920)) (node (lf 954846693886673028) (lf 53331750412361) (lf 17114816747) (lf 1409070)) (node (lf 8486322021408760414342) (lf 6510288981) (lf 3514795) (lf 1008918479602712652)) (node (lf 133052920774802) (lf 1925349) (lf 1572931) (lf 97866064740366))) (node (node (lf 13624270987) (lf 13893181639) (lf 132507192074417) (lf 139648178307096)) (node (lf 10330428896601853558792) (lf 123709085573325) (lf 17249067249) (lf 17047060606)) (node (lf 57728185999397) (lf 761931) (lf 3506557) (lf 950356287928270862)) (node (lf 93696104730989123407757334) (lf 16443613413) (lf 83572547584016) (lf 97867541135396)))) (node (node (node (node (lf 1204363) (lf 17181376568) (lf 1204363) (lf 1204363)) (lf 12953526455) (lf 16175145129) (lf 927836090902626320)) (node (lf 113810124955783) (lf 15772278987) (lf 8523800631) (lf 1008893184392413214)) (node (lf 1810581) (lf 1728707) (lf 3473695) (lf 12886392886)) (node (lf 15906218149) (lf 794717) (lf 918841536971112478) (lf 96766150443016))) (node (node (node (lf 11208302727) (lf 6789194543922755797030) (lf 11208302727) (lf 11208302727)) (lf 140200551833759) (lf 1080994218402152652) (lf 139647641436176)) (node (lf 10134659219) (lf 131405532717199) (lf 16443449529) (lf 11274666024)) (node (lf 1466531) (lf 581655) (lf 3490125) (lf 116561923440716)) (node (lf 132503030833321) (lf 1843297) (lf 123158389948512) (lf 6789194527430081380360))) (node (node (node (lf 84122371432581) (lf 8560118009296671146032) (lf 84122371432581) (lf 84122371432581)) (lf 1630403) (lf 1974385) (lf 819749700382408728)) (node (lf 3691241495) (lf 62127843434513) (lf 2089087) (lf 139649520484398)) (node (lf 31338833174565) (lf 6510288921) (lf 3375473) (lf 9371954905720602493000)) (node (lf 958515) (lf 1925351) (lf 13826023502) (lf 1153018271159943182))) (node (node (lf 1187973) (lf 13893165191) (lf 132507057660081) (lf 8855446045267516456984)) (node (lf 10330573028832560971784) (lf 132506252353743) (lf 17248952545) (lf 12214255662)) (node (lf 57727649128457) (lf 614427) (lf 3441023) (lf 1004399484933111844)) (node (lf 135802505339063) (lf 15369543845) (lf 8855121781696298680336) (lf 17181212708)))) (node (node (node (node (lf 1122437) (lf 17181573200) (lf 1122437) (lf 1122437)) (lf 12953526441) (lf 16846266603) (lf 100065222246416)) (node (lf 927828394321764490) (lf 100344827939109294114947140) (lf 2023607) (lf 9371765731446508404766)) (node (lf 10551960982613777399830) (lf 102762974726248130400632900) (lf 3457327) (lf 131953610063926)) (node (lf 34637904994343) (lf 15101305045) (lf 918841537642201128) (lf 17180983304))) (node (node (node (lf 13355835527) (lf 1153018272770555942) (lf 13355835527) (lf 13355835527)) (lf 139650796011678) (lf 69826572574767) (lf 8855446040869469945872)) (node (lf 1220629) (lf 8781650092566125297806) (lf 1153056760913526968) (lf 112161460944936)) (node (lf 1026913085091496068) (lf 2023641) (lf 3391829) (lf 123159127523406)) (node (lf 106114751733905) (lf 1585320401457348688) (lf 1335342) (lf 8560117987306438590472))) (node (node (node (lf 110512261243017) (lf 8781505959779352690736) (lf 110512261243017) (lf 110512261243017)) (lf 117111747322053) (lf 62129722695729) (lf 1008889885857529880)) (node (lf 12282175639) (lf 62128917192781) (lf 14093884494345342271550) (lf 1144014372453990454)) (node (lf 26940786663433) (lf 1777877) (lf 3482023) (lf 9371954912317672259668)) (node (lf 958521) (lf 1990891) (lf 16107724912) (lf 91269397528596))) (node (node (lf 1679533) (lf 99135164195684672269221896) (lf 9445818464106941382832) (lf 7527028273677414498334)) (node (lf 119309428007061) (lf 123709085556881) (lf 3547567) (lf 13690830894)) (node (lf 97318121824393) (lf 1810587) (lf 878294295977984016) (lf 1044957720908464176)) (node (lf 7010591510958326464662) (lf 15638257863) (lf 86871082516496) (lf 17181229094))))) (node (node (node (node (node (lf 1204357) (lf 17181311024) (lf 1204357) (lf 1204357)) (lf 9076653868811560468630) (lf 9076870068535266164902) (lf 9371657637358869921808)) (node (lf 43433863667727) (lf 7969930299079227113608) (lf 16577880243) (lf 918828892587393054)) (node (lf 972878684850651272) (lf 8855378520966094717072) (lf 3408153) (lf 17046683694)) (node (lf 6789194545579406164104) (lf 1728667) (lf 13087408144) (lf 140751649882174))) (node (node (node (lf 1351813) (lf 1153012775078117412) (lf 1351813) (lf 1351813)) (lf 34638307647519) (lf 15772246187) (lf 12886081552)) (node (lf 10035389090457605750792) (lf 100949364644900102929465414) (lf 16577781943) (lf 139648580960286)) (node (lf 999886538786652302) (lf 8117540287063797563540) (lf 3547567) (lf 13423345736)) (node (lf 61026049777679) (lf 778319) (lf 107214598930486) (lf 6272640657369000624136))) (node (node (node (lf 40133852274697) (lf 9002839861568947552294) (lf 40133852274697) (lf 40133852274697)) (lf 106115624272048) (lf 140203907735783) (lf 86871619387416)) (node (lf 10268876933) (lf 53331750412365) (lf 2056315) (lf 8265042157312772997160)) (node (lf 819747502366670982) (lf 1630359) (lf 3440993) (lf 139654083887216)) (node (lf 100067571941522) (lf 1153045214564909264) (lf 13087719478) (lf 90169483231246))) (node (node (node (lf 7379454317793767399556) (lf 8781695118660283990078) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 8412670170696942895236) (lf 132507192107241) (lf 116558433779736)) (node (lf 12282159239) (lf 62127843385361) (lf 9445881521099197104318) (lf 14228488276)) (node (lf 31339370061861) (lf 1777865) (lf 3375485) (lf 1004399483054063624)) (node (lf 34638441930775) (lf 16443580645) (lf 5829855753602429288464) (lf 17181081620)))) (node (node (node (node (lf 1204359) (lf 134152364916786) (lf 1204359) (lf 1204359)) (lf 31339772715033) (lf 16175145191) (lf 819749699845537808)) (node (lf 113809185431687) (lf 8560262142083443753096) (lf 958549) (lf 900806791724908574)) (node (lf 10671579283) (lf 696403) (lf 3359007) (lf 1008918473160097838)) (node (lf 128654337392778) (lf 9224371956932425629850) (lf 107213927727134) (lf 1071986467847127148))) (node (node (node (lf 13221798021) (lf 7674674287159932289060) (lf 13221798021) (lf 13221798021)) (lf 106115691372703) (lf 132507057873069) (lf 116557896908816)) (node (lf 114908697059465) (lf 100949364644899552838074382) (lf 17248985321) (lf 8855446048566051340318)) (node (lf 1351843) (lf 729111) (lf 3539273) (lf 15033958496)) (node (lf 62125695688721) (lf 1827023) (lf 109964250415176) (lf 8560036922513145774088))) (node (node (node (lf 92918464454791) (lf 7010555475006696325162) (lf 92918464454791) (lf 92918464454791)) (lf 1153027620231119024) (lf 1080995317913796814) (lf 92369177608216)) (node (lf 1237015) (lf 44535523123217) (lf 139654823035114) (lf 112161729380398)) (node (lf 1035927981061849222) (lf 5973385289) (lf 3539297) (lf 1008919579114340430)) (node (lf 466995) (lf 1990885) (lf 1597632) (lf 101164599672846))) (node (node (lf 13624500363) (lf 15503794375) (lf 141303419363505) (lf 900825488791502872)) (node (lf 10330573011789929414664) (lf 132505178595533) (lf 17249067233) (lf 1144024268058640456)) (node (lf 57727112224777) (lf 1007709) (lf 3359103) (lf 14161674320)) (node (lf 105015777091763) (lf 15906676901) (lf 864774701002719248) (lf 101166076067876)))) (node (node (node (node (lf 1597579) (lf 129755123646526) (lf 1597579) (lf 1597579)) (lf 12416639145) (lf 15638012073) (lf 819734300642885648)) (node (lf 711647915559436422) (lf 13893197963) (lf 2023667) (lf 100066161770526)) (node (lf 14765211796) (lf 1990867) (lf 3490079) (lf 112162400469046)) (node (lf 1062946280693907620) (lf 6241820749) (lf 11275624488) (lf 107761266884616))) (node (node (node (lf 13355786375) (lf 7010555472807673069606) (lf 13355786375) (lf 13355786375)) (lf 105565935550622) (lf 1067481769849749676) (lf 900825488254631952)) (node (lf 10403094675) (lf 131405532684431) (lf 17248886969) (lf 105564390932520)) (node (lf 125905692598437) (lf 974871) (lf 3359055) (lf 123158993305676)) (node (lf 106114751766673) (lf 12986944728738600517712) (lf 131952939393136) (lf 7010555456314998652936))) (node (node (node (lf 92918464454789) (lf 1153022671488221232) (lf 92918464454789) (lf 92918464454789)) (lf 1663171) (lf 62129856946281) (lf 11543969816)) (node (lf 10268893331) (lf 53331750395977) (lf 14093884496544902529118) (lf 12215222326)) (node (lf 22542605918217) (lf 5973286937) (lf 3408241) (lf 9371954907919625748556)) (node (lf 3422855189) (lf 1990887) (lf 14228676692) (lf 8707800029585975410702))) (node (node (lf 1417361) (lf 15503777927) (lf 141303419117745) (lf 9371954879332323426328)) (node (lf 101715094462613) (lf 123709085573265) (lf 17248952513) (lf 1008906378532012078)) (node (lf 57728185999369) (lf 1007643) (lf 3473791) (lf 1044957720103157796)) (node (lf 101717107859607) (lf 7449944167) (lf 774706006990241808) (lf 97867675353126)))) (node (node (node (node (lf 10000343173) (lf 6494001601647080685604) (lf 10000343173) (lf 10000343173)) (lf 12953526425) (lf 15906726091) (lf 7379517363785671557136)) (node (lf 927828394321764486) (lf 12249124497688531386436) (lf 17114783987) (lf 12886196254)) (node (lf 10551960982613777399822) (lf 102762089264516544363790356) (lf 3522863) (lf 139650191573046)) (node (lf 61026184060943) (lf 1843421) (lf 1008913530189774888) (lf 6125057697579801018376))) (node (node (node (lf 11208417415) (lf 7010591501604692099110) (lf 11208417415) (lf 11208417415)) (lf 106115691389105) (lf 62129856700463) (lf 9371954874934276915216)) (node (lf 5704458261) (lf 8781650092566125265038) (lf 1153056760913395896) (lf 116559507521576)) (node (lf 1026915284114751620) (lf 1777815) (lf 3490133) (lf 123159530176596)) (node (lf 132504104607913) (lf 1585320401457315920) (lf 1597486) (lf 8781505937789120135176))) (node (node (node (lf 6198790635083801870468) (lf 7674728336952530599984) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 117111478853765) (lf 13577312605488510992464) (lf 100065759117336)) (node (lf 10671546515) (lf 53331750395921) (lf 115457101795695841518534718) (lf 1573036)) (node (lf 57727649128487) (lf 14564368537) (lf 3506545) (lf 9372026969911710318676)) (node (lf 303125) (lf 1925315) (lf 17047249022) (lf 97866467393556))) (node (node (lf 1171471) (lf 99135754527527676485877768) (lf 9445818463007429755056) (lf 8855193846986918133790)) (node (lf 828746454143238280) (lf 132506252353737) (lf 3375377) (lf 13825065006)) (node (lf 128104447402121) (lf 2056415) (lf 94568939913232) (lf 1062965522348212272)) (node (lf 9076653869361651925158) (lf 15638257831) (lf 864777999537651728) (lf 129753781469226))))) (node (node (node (node (node (lf 1335429) (lf 101167015591986) (lf 1335429) (lf 1335429)) (lf 1515577) (lf 1908841) (lf 92368640737296)) (node (lf 87420906365067) (lf 8560226109437932765320) (lf 16846315699) (lf 819741997224280094)) (node (lf 1302683) (lf 8855446076609906966672) (lf 3424537) (lf 113262583201838)) (node (lf 8560118009301034123428) (lf 2056395) (lf 878294296514854936) (lf 140752455188542))) (node (node (node (lf 1613957) (lf 6789194542823244169252) (lf 1613957) (lf 1613957)) (lf 69823216672815) (lf 7315742797) (lf 109960827043856)) (node (lf 9731956873) (lf 100948774286038799349235726) (lf 16577896633) (lf 927847086958428190)) (node (lf 999903581552459926) (lf 9003002018649834406036) (lf 3408201) (lf 13691781196)) (node (lf 91277957943850287122137102) (lf 1040479) (lf 1409187) (lf 6494001586253917896712))) (node (node (node (lf 40134926016521) (lf 1153022670817132582) (lf 40134926016521) (lf 40134926016521)) (lf 1153027620231119024) (lf 132507192058063) (lf 7526983234382605828120)) (node (lf 14295441557) (lf 62127843434573) (lf 1040507) (lf 9371954888128416448552)) (node (lf 1035927981128999074) (lf 2023575) (lf 3473761) (lf 927851487286640712)) (node (lf 133053122240674) (lf 106994141370981130044981282) (lf 1572899) (lf 91268994875406))) (node (node (node (lf 1171595) (lf 1153035866970128452) (lf 1171595) (lf 1171595)) (lf 8412670172895966150788) (lf 132507192107217) (lf 123155503644696)) (node (lf 1253401) (lf 62128917192721) (lf 9445881518900173848766) (lf 15033794656)) (node (lf 26940786647049) (lf 14564270233) (lf 3391869) (lf 1044957718224109576)) (node (lf 34638307680295) (lf 15638241477) (lf 774702708455309328) (lf 91270471270436)))) (node (node (node (node (lf 1335431) (lf 17181327410) (lf 1335431) (lf 1335431)) (lf 3825541145) (lf 16175145189) (lf 11543904272)) (node (lf 113810124972175) (lf 5302231115) (lf 16443547861) (lf 918821190502826014)) (node (lf 10671579275) (lf 942163) (lf 3408159) (lf 1080987063388209198)) (node (lf 11879686309) (lf 6510321749) (lf 107212987285534) (lf 78074452492296))) (node (node (node (lf 9597689991) (lf 8560118002699601379364) (lf 9597689991) (lf 9597689991)) (lf 140200686117047) (lf 132507057823917) (lf 123154966773776)) (node (lf 11879456905) (lf 114912858267791) (lf 17248985273) (lf 9371954882630858309662)) (node (lf 1368227) (lf 778263) (lf 3375437) (lf 16107700336)) (node (lf 62125695639569) (lf 2089183) (lf 113261241720910) (lf 6494019600652427411464))) (node (node (node (lf 92919001325703) (lf 1153018273038991402) (lf 92919001325703) (lf 92919001325703)) (lf 140750441873584) (lf 1144046262788374734) (lf 864783497632743448)) (node (lf 2080579607) (lf 62128917192783) (lf 958573) (lf 113261241024558)) (node (lf 1384489) (lf 5973385241) (lf 3195235) (lf 1080977173152399438)) (node (lf 417829) (lf 1876163) (lf 13423370312) (lf 17181032462))) (node (node (lf 1187979) (lf 13490512007) (lf 132507191877809) (lf 8265060162915189489688)) (node (lf 10330573028832560988180) (lf 123709085573321) (lf 17249067201) (lf 1144037462198173792)) (node (lf 31339370061833) (lf 761883) (lf 3383707) (lf 14966980688)) (node (lf 105015777091751) (lf 16443547845) (lf 7526956208386795044880) (lf 127554355527716)))) (node (node (node (node (lf 1597587) (lf 17181425726) (lf 1597587) (lf 1597587)) (lf 12416639129) (lf 8855486620552901755048) (lf 9664053264)) (node (lf 7600770206283894702214) (lf 8634004080183119200394) (lf 2089207) (lf 864791194616905758)) (node (lf 1302559) (lf 1728659) (lf 3522847) (lf 116560447045686)) (node (lf 26941189349415) (lf 761941) (lf 13087604776) (lf 114358336749576))) (node (node (node (lf 10134610055) (lf 7674638259462424887334) (lf 10134610055) (lf 10134610055)) (lf 139650863194294) (lf 1957999) (lf 927847086018904080)) (node (lf 12013707411) (lf 8781650092566125297862) (lf 17248755897) (lf 100066832859176)) (node (lf 774711505958748292) (lf 1777875) (lf 3457359) (lf 131955086458956)) (node (lf 132504104607917) (lf 12986944728738600517712) (lf 131954482970736) (lf 8560081958509419560968))) (node (node (node (lf 92919001391241) (lf 8560145030894435418160) (lf 92919001391241) (lf 92919001391241)) (lf 1613893) (lf 62129856946225) (lf 900814493675225112)) (node (lf 10671562903) (lf 62127843418185) (lf 14093884496544902398014) (lf 918834391085056054)) (node (lf 57727112241189) (lf 15101272277) (lf 3441009) (lf 8855392031758801862734)) (node (lf 466981) (lf 1892547) (lf 15033720928) (lf 8781587005880947834894))) (node (node (lf 1679505) (lf 8486430125394151096454) (lf 9445818464107210014928) (lf 6715371534432717832222)) (node (lf 101715094462601) (lf 132505178595473) (lf 17248821441) (lf 1144014369366392878)) (node (lf 89462576903014139050622984) (lf 1810643) (lf 3506559) (lf 1004399485067329574)) (node (lf 135802102669479) (lf 16040927463) (lf 711647909048991760) (lf 104464745218086)))) (node (node (node (node (lf 11074084997) (lf 6789149506826970382372) (lf 11074084997) (lf 11074084997)) (lf 12416524441) (lf 16846282987) (lf 7527091316375616405520)) (node (lf 1187857) (lf 12249124504285802504266) (lf 16577880247) (lf 112160789856286)) (node (lf 10551960982613777367054) (lf 102762974726248130400632852) (lf 3424567) (lf 8265060179407863906358)) (node (lf 34637770743847) (lf 1810645) (lf 11544059950) (lf 6493992579054663139336))) (node (node (node (lf 13356032135) (lf 7674674288259443916838) (lf 13356032135) (lf 13356032135)) (lf 141300197744825) (lf 69826438094895) (lf 774706007527112728)) (node (lf 10268876947) (lf 8781650092016033906830) (lf 1108019664322756792) (lf 123156577386536)) (node (lf 1368103) (lf 2023635) (lf 3539285) (lf 139652204838996)) (node (lf 132503030800529) (lf 1013431976714764496) (lf 13087801390) (lf 1153051256106614792))) (node (node (node (lf 7379382255801213173892) (lf 1153052358302613552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8412670172896167502018) (lf 13577312605488510795824) (lf 12886147096)) (node (lf 12282159251) (lf 62127843418129) (lf 140204310388927) (lf 13423181896)) (node (lf 31338833174537) (lf 15101272265) (lf 3424627) (lf 9372026976508780085344)) (node (lf 958501) (lf 1990851) (lf 1080976073842098252) (lf 101165002326036))) (node (node (lf 25840603766799) (lf 99135754527527676485861384) (lf 111830139851395719213236274) (lf 94568603566110)) (node (lf 972861642219094152) (lf 123709085524113) (lf 3457297) (lf 14227767342)) (node (lf 101716168319113) (lf 1826971) (lf 107213927612432) (lf 1098994319367241776)) (node (lf 9076653869361651925142) (lf 16040911047) (lf 7526983229984559317008) (lf 101166881374256))))))
set_option maxRecDepth 524288 in
private def p13459 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x136248cc31d1102150c1db40b5816a049248bc889122b037400c4913898e0e9a488c42908bd243e1a9831e921b0d84480c39d077d23f61b982a691f30edc441830c91af128c27148c9819e240244dc541063d1e8e14782a48ad310ec11384da8ac710e41524561898e230a2afc20d11f1156e072854f806a0d2226bc0df00310e961d288fc81830d7406041eb892607aa210c4eb11350f4e0128420857b0eb415e43a38746235a1dec3b1119104c609883d28753056c3d1411d8752047218fc3a307790a9e1d282a6861b0c3418f431b861a0c6a1ddc3a307750e9e1d384d682330ea408c411f8752047a26cc3a709b113561d384d489bb0e9c26e42ad874a0ab2155c3a505550a961d282a485530e9415443c78ac60f1a27fc55b09fd11fe2b0847e8a33158428c45318ad214c223fc55f08fd0f1e2a783c6876b0e8c1da411b8752046a485c353076f0e8c1db4909820e241e06b812689b70e9c26d48e186d2238244cc2171131232e09988ca86b30c441ac47b1825e1ec2447c3b1111d22261d88888833304cc0cc44518262114212fc25104bd09961288264827304b409c414b825e052a0a6c12f02990f0e1d583c287830eac1e043bf87560efa0a4c12f0291051e0978146828b04bc0a2432586220c9214bc255052d0986128826084c7094413142b9875a0ae21e2c3ab078909de1298276831b04c40c642bb875a0aea15bc3ad056d0afe1d682be89d30ebc27444e1875e1382272c3af09c9072e09981ca839304cc0e441c5826607120e3c133038d21ae099886a90f7036c43d412b876204aa092c3b10249049e1d8812682530ec409444e3875e138a273c3af09cd2416039806f1207006445280d501fd21d61d88874920302f407748ff8762223c03780a70032037444448fd82320dcc15348fb801a032a47cc0d110db0d4c1d180f111a621b2285c35310ee142c2a648f7873e045406480c3117b01bc00c40c18202040c06088ee8a970ec445e45338a9614ca47ac5250ad5022e043808b00310ee61d183b88c230ea4067811a8a531584294456f809218422b6c56f074e15b426b48e18936085c2604403876208cc201431d861a0c72453c3a9114d21ce06780ee8caf010c078453d875208a443945258a9614f2280c5250a0114d62b7853481e7010c023865681d703cc19680ea83d7089c0f541978092065a43fc8b30aa5122625c8489113515662ad855882eb20e40ba887e8a3b149428e41eb828207aa28dc5750ab6146a43cc3a710f107f61d18393098e23820fdc1fb068e07f243cc879023523ce06380db06ba0402478c059110923be029804b003123b61868259063522b61cf88ac91d7127425083e08f4b0c443d248e986ea22a2473c1cf0fd923962ba85378ab614da471c04501e123461d4822911a1238626b88b50771230e1d3822b1185237e08388be876b0d4417083b491430e3c24688a0857b0bdc15e48dd893612f246dc4c71151236602280ec91a3131c468887291af0d4417183b6914f229c067854d0236145e29285168a3f158428f48d581de234e2a285078ac2141a468c1051151233e1d7823109c60e2c09348c1875e08c443a450d91821432466c4cb09920f82244c31509921222193c311064d0c8e18883228a93152c2a448cb816e071243ec87d01dd2326070806584de0d22031c0630002019244dc40f1135231e220844507c123161b48100918710ec26c48c18ade150245fc3b1045a038c093489986d22262447c0e1111d22f60878087024922ee1ce8114913f0d3c186889e8a47149429148b986ca1044260453b87560d8429d48b7898e21dc45488b58a8222ce2b7856c9163104423e48af849612bc12248ad818e0452455c0f103b203b2454c3a7092608a426b48a786a60ee2452c0c5017e0062451c3ab073a0f022b3c5690acd14ee1ce84f70781149e13f853b0ad2149a44ec369043a2272450c30d06960c7c4418876913f0c7c077853b0ad2141244ec0d70201226e24b83af081a0f84265844109c1226606d81008a2b152c28a435986b20e7c19244038946138a0fbc12f113607dc1a484031131226e0978147110f1264443419b8266066a44cc03f0291225e1378018912b0d641a4488788060d22261c02b110d12ee25d833b0985142e07884fb89f6142a09dc12d07d204ea449c3ed112304b409d426784a2099a3dac3f7082d1ec601c814887a705140a3800b07a606323d7c12d005a0fcc09d42b584a600ec15a83ff04ed04f6096813c8f57094401683f304c51e961cf8326826f04b409b419b816e066624181ca813b15bc286409b8136002c04e4197832e1e943d7819b0f61065e0cb87ab03321e9a0cbc19f032e1ed2295c55b0a55223e045888888eb11d40e1488d87560c441ab83488f4705740a887a291170eac1b084f307810bae1d582eb05220ae2444c10702490a360878018850f0a3419c8286910f094419083ef04cd108609683f30279107e210841f0719042e084810b003122161b381029107150c440c5690a750cbe19a832f09ad21fe3d387b302c21eda228c4230319113e22883d3089d21f6286856f0a0521ee10b8369020521e626b81058a2a152c2bb40fd820a0cf407e487787460d2c1c783b890eb041c093487381a6046a438c3a305ce0d4c1de486f87220e8c16e886d86a60ed2435c0b70391) (ReplayFast.packedGroup 6 0x274a132c3ef04c90d3e1a784e888c710e44ce84d885c30ed417085470ab2118a250c4a1093a233446384e485670c4444a42a5859609a4152406b86220e7c1c6806b056523be06b81030a9623ba4a1c28f1285274e189825306d2125c1a449d18382273e27a824e939b01d42d4498786b6267a4a9c4290ae2159c268439b873e254a1abc35707360c8a266c4cd07190c36246830c8f3b112c15f43a98f3a261c1d4882302ce1eb24e5c25104a60d9c144411b866a046a0c4c1bd082606224e4c04310d9271e0de824e938301a40ca477b875e0c4c12984a30ef5254e1ae895293770944129805906ce0a124c3c79d0f6e20ac0aa883892f70944129897a92230d6c47ac39f064923161ad8324914f0da4189825309361dee06d83488eeb0874462429581021f2a044c089052a0ae2293c4eb1299106e293843308361382186c39711ea0c32190c2df1221099619082648ee70e744dd476786da0dd445346658ec219923b2c3af0762261c4e089810e39199633287648ec30ff40a343e987d2060400f81388ccb19943b381670ee919960b487608c8b199432288b70cd50b3e14784c7059d1d963b9876502da1dea3b4c0810ed11d860b98760938b10040a349c38072051230cc707010218624e0c3af130e1c124dfc03302911de601981448eef00cc1fe81488ee31ddc4df877102d21de24dfc15d02a21dd23bbc7730ef6055c3bb49bd84521a724c3c3af0762261a4b6c34b12d926ee1b183c093730da426049b784561a0a4dac43f09b1250e13482cb054d149e20c843287c70f8c1f584b8864f0d4416583b6859f0b3c21c82d709aa0cac19883b712860a9216bc5750aee14dc2a482a506520eda131c43905ae124c293406f818e0e7c1ae8325064e0fbc039807700de098c02c893f01fd26ce1a882e107d901a6034818c907b0504113883c92a7031c192479f8382092a3cec79f02d205740b9879c8f3f1e7c0b681570f4d1e7e4a9879e88fb1124181847c90131fac3fa81571011177e17082d50bbd23e61a588f8936314042a6495382c62072338c40112a517ce1cd8357078117be2f782dd05ce19c22f7c5f305b617ba4d7c2a9135b0dac1db49ab89ca139c25088cc93530e441db49a787220b6c1db49a58126024400c49a3805200b419249a187ae0f74226499f873e0c8a4b9c973077126761b882a4890f071c243848509c510761a280e105720a5400c4297883a0a5a4cdc4f10462092a013c023004e0c92045c991011523de08588f68117022c146c991025604a4070828c933323ac273405580aa013400c4193804a064a4cbc06701310a7e16f829e91ff0d4c1dc4451811e02c403988fe810f021c2284995867a0d14144408d84e6023415c498b932a07444c549958fba07743f54993892607f245ec073117907a60e981e89323037443a498f820e0452158c2b1060d245614782a8913f02f444f456381c2245216bc2d7051e09a42b1437b86760cf4467412786f60de41188127131b08c42714977817a25da084c1090229262e0e787d8913f0e5c44f48fb800223ea4c4c3f10279261e4c189858de608ac34a4983930208a43444981844a089c352497d92fa03ba43ec0cf10fa18421fdc4db116a0eda1fcc3fb07f20d222b6c38f061914fe1a5853e87870f0c4c0453f89260fb62b683b68787074c1e1419387da064a291c5230a7d064e0c9813c91ab073c3f9486f91aa21ba4c0c981101921ae241886a92ef0e5c4bb4981839e1fc21e1c1df0fd50d6617983c28197008c065425d84ba03241ac48b98426126c45c456d8ada15024bfc04301d515be35880430add25f6283854510ed25ee1b28411050525de068848d12ed237610988dc88c306b421d84608ddb0b843764979841a1ac2052c1ad01490a7e214829e92ef082c44f4975841603ba4b9c8e90a8125c62a4887692df153428080a4917313d445c453d845614f24b6c38f076d0fde1fb88cc8cff131c24983a7044e19fa4b5c2250a7b01fc08f4521919a138228ac5210a3e14542b9853c92d30fac20c83e09277020449d82a88a17010c28549678086157a4b2c4130975043e08780910249258e13b834888170204205496181b6040a4afc26b056d257602780d901fd256e1b8829e925b10a4496829a92b3009c1304957868e04024aac2690f4524661c7834b05aa096448c4953807205324a8c4eb092e13024a7c50d076d015e02b80fc911f035c2a5888f1149253624b84e09297124c489494987e6099a4a3c0d7111125161a38102928714dc2a3494181ae040a49fc0d9120524f621c82ab05520ccc49dc373023124e6263843909aa0cc415545278a6e15d426d431d84b20e54293831c926f009c13148f591ea134249ac39d111524ce049888892630e7c08a4127868e049a497c0e3111124b61b884d089d30e5c05e84e89257095c494c0bb0649249e19980f0924b126c26044e9891a0c32032c4a3046613a201bc03700c9248e21d84d89243131c26a491786e21352474c09d116614f6474853c85270f841498443056d041603f822b023e04141d3441f8452245c45442b3883e0acc14b47d7887a020c3eb455181a2082c078440b84d20a9a1e3c40b078e154248fc02104c124761b084f30789135e07284d6922f15dc441c515023d0c6e441831a8153223c054806f00e6245a48dc2ab11ca)) (q (ReplayFast.packedGroup 6 0x3de01880f700b9144e28b85790a2614dc040893884d309a43fd42cd86d21e2a155c269059a0aaa3fdc43f12351e2e10f81028913125c244453986d2125c27589370971147628e85388eff0e7c063898e88b705043fd44599112004400a809888af0c4c266432788b20c9c22b845b0f150c9e267877e854b0c9c21f85410a6a22cc48b82a4878b0d8427b83c4863b12ec50e8407063923be10e836911dd028e05183ba90bb096442e49579446150a499c93f02050a2e1b2828a90b319e411586c08783125c4fd83c088ef24dc23b47898936085c1b488e1097a0f943c441a7835610f40d340d981b224ca18ec957067602ec020831c90af035c092445590ae216c22a8858944b03642a7419f833e079c37946d1816a1b42511c881069d02d629d86dc8157035c08188ef015602d2235c46b126d11a6234893693df03e400e8183015607ea0fac1f505411e8e21c82d3098e0c842a983318a6a22cc3d1833109a926c608a80b3804602ca425c35303f90ff61e483fd092212fa3c2c7850542212a491c4c7124524de21084c90a4d24061ce83c091c713b43b9488586c624023f1c0d900a22212273c49709cd1ec61fe87b083ef07dc3ef81db0fc507de0ec89ee83eb07d40fb40038016000c02e47e586aa238a1acc4f906b102b606b810311de02b4086c10d024907563f281d5101d19f61f78936802700340098098861b10a4186467b8cfa10a433d46658cca0a82051c9b1014528860a0884a9183035c46043338906071a196c2d111f909f6196833304f903a61aa833301d209f2154c53511660aa2479c21111e5287e0a081a6943b0da425e4a1b918a1242417c01f0275209e413882f02ba207a50cc1070251253e1c882dd0775239618883150921137616e894f09d10aa615582a90662245a156c3450249047608f811d06660cd41b98375055a239426e41ef8a8224ea0bcc1ef02f20512500c1c5038e00341ea814c938f086c4e349d3843a26e21e0c36109da0f020bdc103048a00cc0bd8148935f036c24d821713a5261639884390e5d24ee08f811d065a2802194c513135e14dc19482aa91fb0e4c1dd45558102027429a88fd0446139c21b893a858f0b1c2aa456d869615b2212c367130901b6212806c91ef01cc47b441d81ba107250bc20f1391285613882be854f0d441718081054d1e262418490865f08ac19741e187260d4c2a285070a86159c2688a0703c221ca32bc20f0cad0cbe04e832f00fe1e223aec8a10eb90a9e13482a694270b4447e4a118176228244ac0bd11290e96168808106a20e8c1348541054e14d41d24a0f8826130208dc09d1166136426d8375023528361f884909417085425f453d88120b82197c8b3013a08ac197853c87d70fac2484a0783b61342441c22b1105118e26d833108c5220e26389b5110615dc196854913ed220e4da8577010a220a308c5030a0e02742a28610841b08340f549738086281a43cc2e712cd184647f836f0c211d9e1a980cf0452124c4b9876706de21e2504c411050d234e1a988d2895b12b40c5455f8092157a503c20d01e123f629a809d0102047c08e833311f92816067811e8ab70e142ad431f85ce0c7a501c63505a21d1a238c2e3059618da1c6c471071926b627486b2927b020449e495f835a0c8249dc93b06660aaa174c29105d2257a153c513013a14dc2a089ad054d28061b783b693ff128c11784e693cb046449d836f0a6a150448549af8a26027429b8541135d25161c788fe8e1310fc384487d8722279219dc33b12891176203845c894312842714265805609923c6c87d10e60dbc3c641558f361fcc0aa87fa93fb00a44f049fb86f2138a469c39311a524b61cc892c93f3020404d87ce92ab0b0c4aa49f787260ee24fac2290e2527ce1cd825100dd27c611a84e288170b64147840a93df0784408489784a6225a26bc07109ad0a6e12b829a93db131c39849dd858e02142aa49bf804a2782266c3df07ba0954266479d87ae094c1ee82550f3925ae4df81029293019c3d5488793ba1c8a3d5c02f0129138610d81b1049d097e01689488043098412f87ab00420f9c0c5438d88ce13821b5c1a910090ace0148890816f02dc0e542a1828a051c01e8886822304441c6426f847a205a036c06d0319061613782b2809b01340a18184853b0a741b582a083f700bc02e40df83f6080c06f81ca830f061c4b5818a93d706b437a49e98be206b432d49e78946139a1edc3cd07b610ca4f2c28f058a10fc16b84da93530b144d449e3838213c412649e187e222424efc74304561c024eec2250e21276e21683e088fb11f423c487580fe1c12437c0d110dd02ce08380b310e927660478888816704a403380b293af131c1f6431b85aa096418d83b692d700cc0a6495b85ba26a248ac35d12d5099e137826691a721cc3c6c8d311fd1e261ba811c8aab10f448a436d8aa615544598531074e0db44ad477d8186032400c40cb8196045222cc77d0f1211643c649d584a60c4c1a4493f867a24fa4abc33b12ad274e099812f0401099e145828507ce099a4cec4db11ca24524c2c0d900a203fa4c1c87f08bd25ae06387a491f30e2409240b381c202cc00c489f891a227a20fc0d3083d0c761a6831c8313086c0c44569892615a244ac38f11f113a6069896a88ff26142698982861f0c3c23f44e5875e) (q (ReplayFast.packedGroup 6 0x52e0a5815102ea05c40b787ac82a3052c3d4883302e621020a5c14b02a2056c0ae87ba82a3052c3d9816310a5052e0ac816102be1eda08ec14b023a209c0ac81611055052e0a5893902ca05ac41c414b903e20740b88822823b05440ab8152810f17bc2f8867305be19ba040c81510161ff40cf87f880bf116c2bd401785a6144a004c0090a761732004c5d900be020400b8009002217741e2858b0b9a08c427784e7089a0a340438213043619c42cb85bd1342080c0e085cf00c2065a00bc0170ba2174c162811d087e16f2040c0170ba202042c885d307220b142ed83bb0a8214d44ee85bc810316442e9801700be080c2e885cf06a226a42a08535128602142de405f802e174c2c2814b00be020208ec4c70391017e02f859105a2177424b84eb0aaa1504196405f80be0b4426381e511fa107c08e85410a6a079c20585bf0b7222e42e041e785a204742e141e5898e0b442c981c9087e163a0e4c391051e0b5c19884d50a820cac1db40978a9a1404050408187660c1c0088015012e174c2c282d1079e0f7421985d10b22176c04084290fa9052e00b83b30ba6094400482530022072418385d10bb607940a585cf0bba0d941428283078a105402e41c98b9a237c20b84f10b8a162c2ee84931096088c22c411d810a10fc11583290239052e1c882ce80bf020427b401780ee174c2c282d100be176c0f285cf11fa151428380170b16052c2c8843d0a7d052e1a9836504a2094c19e85c501f6165c20a88d90511005e2e980770b0a017c2ed81e50b9e0fe416888fd0a820d941ef83d7002e005400881ef0bba0f143bd80970b2207242e2814b0102284c14a81e70f8d07be29a809d127a118c2c88223121107961d985d30b0a0b4413c83090bb616142e98015002216f404c89a10fad017e03b858500120c4c00882f90b9e0e842e681e50b16017c02281ef0762041c27884cc83df16142e980150022025c27c859083cb174c2c282d104a20054008821d082e0e6c04b85910baa1da404081ef071e229c3e683a503ca171217cc2f912f510f621e85bc849b0874126453f819e0204168832913c913e6040878e89e3005400884f10462026414644f78106163a22dc45b0b0d1396071812a892b242c2a2850706a6154222dc0450086166222cc011002a116218dc34b063511361ee83d713c6113222cc0991431105e06b845887f3016c20a89ca87b313bc27342a789ea08741b4849b11320a9c41688dc878b035c2724203860225ea0bdc17b040506060c0882e86fb02f4068820b12f90d661138992867b126c1d880e313a908b61c1837d069105fe3a8843d0e1504ee21789da818305fc4f0401380261c0c11686f302760e4c060823104460cf432c877f0c2e1c1437f82e7098e14fa19ec13b0462088c09c8704863b02ec18bc0d112e9051610e831c80270514009839d06b1004e083814509f2004c092833d11450b064f084b880270304009814509f2247c2f9839d01950516380822d0446051437984931296212c2b88659110222743bf80bb0dfe0996246856c828b08c438240c1818204ee29d87008183030432c82310e0a04ec111894b0aee152424984c706a60e4c1f682c10b7a16ec03b814508a21bec4d486fc841b088c4c94145837606d4045413b845a1bca060c0d70b761dd44e6888e8157035c4ec408b815603040458223046204ea045c0c10b4e26442d0808b0002168445e413b8da21944369813986a6264a060c5a70d62078c0a080c1028a1fdc09c84ef044e1baa09cc6b10182078c2d3814508b5030635880ab044608c4060412d80fa2222060c6550dd6034410680ad8a3e15cc4a540ab8d62078c06b80ab038208741b4877509ea040c0298779015a04e4447812d0182167a09cc6b1079e168409c80c1828220940b2883a815b1ac4423885502ba0544431813b106102ae06b854b076208741b480ab07920f541eb83d9093223bc060831709220fe425f40ab81ae078c10e836902061de447888c10eea1ac405683e90156105a056c0d703c608741b481030ef2014c47888c10eea1ac409b826501570f3c1e880ad01560f1441084950dda1bba132c0d7043a23043ba826509ee1bac24ac0d711e2124c47384c70b5616cc2db84950b5916ae06b88f10926223c26385b10b6a16ac24ac3931365099610e80d711e21dd44e984bb092a09941cd849090fb089c43e495592e215da29bc5750a6e25520a9c15310a513ce24d821509e5263624d8413042a13024b0c21112c125ae0aa86b0923f0d8c27c88a291b301042a844f386c213cc5074463916614d421c82d308c521461ad87a48d930cbc36442cd80b60b32289c4390a26020408e483f86aa236241bc23313cd00ae015891f01f91dde4d1898882fb08040be8776905b036c0cd8200854f036c4b541ef81020a9c50981ee9053126420684c090432084428883f02a220b2410c83710520564410483782a6059441b497381a20832473c2270d951bc6473880683ff0f5425281cb839607fa376c6ed0de113761c884dc92cf0d6c2604939908205a4419491b910215b21fbc49709ce0fdc271434787062532130c31706220e14065402b8056098207dc35301a225ca07ac0fb01ea0d22146c12b02520d1c1c5898c828b051c4e1814507ae000414649178ca6034c31f47fb85ba259a3c5c35d0645) (ReplayFast.packedGroup 6 0x17e4343867701e21a6a0fec32f059d068e4a5848d123615c20bbc2dd139103c61a989f70a8a141c28c85411166131c10381a90086054c07881dd066a05dc26a81a303f902b64b982270159034e06982b911b505a63bc866482cf05b40b481670f31057e0d581af0c2901562148054802300440af426f85ce1aaa0e9c48b099e117425f41bd84061b2a0c6c4d9129610ec3434189887e0fea086c1af0219011e023826e830f0abc2b4414d92aa136a09ec471140504360d686b481bb259420981bd030e0fc409e81d3000205340c4408f808606bc0c6400785ee023c1a280dd000d023e047854b02190aae150814706220aaa19bc2270cd50cce21789c085d31b8c37082e90dbd05fe229817e80b301dc02c418b867e0cca0c1c21f031502be0c180ae81ab103406a405993760162199c337051d037e11780de85571264155400f829e003a157c51b055d09360e080ab09ea08ec12641eb83d61942198c23309c90c7e0d787a2857b0e5c18f42bb8e621c9c15d83310e5105fe15e817e82db1e4c401816d0fd101561cc8054865b1cc44fa89bd0d2d0ca61a7862c825b0334096431f87321cca142c391050905263a5814905aa0b143a342c386720d0c1f141e7856e079c138852082931d24161874c80db23ac036401d803a0522018c0310a9d007e00f89e0805b0fcc0168891036604f218dc0f9137100de01b8996851b0c4414643158ac62222189c215124904de012807b026d052647d805c80db1014290403f8f62052401f806d057d056625d894d092e13240ac430984f20c12057c01b015e03da183c2590d990b5e02182d685f317b433680470c9d021617c861900fe021431b42f98bfa1a9c041868a85af011436242c9844e252a0bec21d01b6126c4b0878902fa2382024c2c90c12012431a42c9808a010c36142bd857a10ec21c8706857b1c243a742bb930a1ca215cc5730a3e07aa159c4f513190abe0d58a1e855b10fc1648083133902ae27a80aa84c306dc27a824683ef06dc4e740098012023c0fb815e84a713ac129417986ee098201cc03902f10aae1ea83fc854f1e1c3c2425384a611da149c4eb09110a462528343093e0a4a145c49d13e107a621f81e884030abc1a4414387ea0f1a072c0e502860802044c4490a4d001e0448006851310fc29b89b4850b0b542af410f8852043a086c10d000d09be204827e81ab085c004836909d6125c1d78411096210842448315038a003406a896284cf26fc0ca4255919a253210cc9190d19043e16d845e8127043c049801883d3020c15541df86421cca0dfc49707c6106a0a9c20f12fd052e3ab849310f904a621d895e81630a2425040ab91c2104c10e836910520a9a046c2330512100a039c8b511f90186274850d063d0156263849301a608a445485710ae6159c28f84d1140e07a2007c11d0296007c4494007811e0bdc0468447001e000400381bf00aa06e42368149004a006c4b5400f85ee023c4ec834503be07dc039838901c602342248129046e070414883d1001e110c055806102a601d421a4061838205ac03080b0837f006c058405583ee06fc02a80b0811b023c17b82bb057a0e241564073811e006420e88f90119015e10c805680b301cc02c8367120a27cc13341f784aa07da129c25304aa0adc00441f1872a07c20fbc2530012077e17b82b883b7277c35041d3803e0fa44c484ba83331ddc191418b80b610540c5419180be09120c6c2e712de21c20b0c43b05ad017e02f81218362001609080050052066c0704005800a04860b081cd0242075c0ed87eb13fa20320b0c8070de207440e987df13fa2042090c80703b21f72070c0e10fda07743ef40e183ae07643ec40298052077c0ed87ec805320440eb87f0800b00a40fb8199000a2782014c029016e0f3444840df81be235a040c49709c5017e0d8823d04de017c10981610101017e10e805e81030384359405f84de08f412181b70362017c0908859050a121c24b84e709c62714265807100f606340c880810cf6089435b4285836209bc02f8121048608f442c84a309c60de41c584c9022a02dc0c781b591aa203a090c1b10d65017e0d886b304de06c402f821301c31adc11386c080bf090c1bd812702de08f44c88207036a06dc0d88213092e139c0e288cf019a0d14070812100f6032c08a807105620a144f782b3078612c4145805f0b2a1df202fc05f0b0e16742cd85990732177c43642f3887615a416bc87f064109be121826e838f071c199848514390b4e06b80fe859f15044a74097812e25b214ac6f90e26089434e427b86aa14a4283892704f50a3e47284b8851b0d6c1a441cb938a218206fc4c90946037c4ff84010292003407281ca8513132426588c7133108b64fe822c850b0a1424784b8850b0f9c1f2832284ef0ffc13b422d8f5e0fc450d4203936e1baa0fcc315062625a2081c341066e040a0f9c27900c5025621d8320802b0f241e5844a8023004400a809483e30d3447641ef83e207cc11641e78686137c15b41e58936125c11c41c983f228020cfc2f31239065e1ba842903c105d6009890882e30e443fd416f84620a320b5c4f5138d05961c8831a82c313b41e040a7814e25220afc79d0011030600f80c082bb0d4c437415b86a61e320acc9670921054e27a88b082a313f427f809d0a8e24ea05cc0b90331)))) (q (q (ReplayFast.packedGroup 6 0x4402d80738de61a5402fc2e7098e01cc461405b803a17e42f486150b0201e446185770a920ed430e87e3021622b403d862d0c3e0b6c4b640558042047c311869b0dee01fc1c9801d03ee1c6c17381ad0145008600e805503ee01ec0108087023e016c09a894b0aea1564317808f027e004c3a081290e69008600e805503ee01ec043802100be19cc2f8866f0cb627a4179405f892601ec043811f00f205d44a3889d026a02fc3178735055a17642eb89a50e75008600e805503ee01ec043811f0cea1c444a3877f02e601f40104055803a07dc02d8087023e04c403d805f00aa131c34986ad0d5206340d6816080ab024c38680550e1d024e03f823b0e8204b409f405f8c0218ec02a863880b7047c04387428043047c043875f0eaa10a431e82df0e2206b41b4801d0eb6123404986c700be016c3a9830b00422172049c7550e221d7c0a782090282049c3ac83ad055603c2043c393010e0d4c0498493012a01ec056884b06b2088c37d8171027d02b61a984930c5218c430b82db0876089c1fd4095803a057a049c08706a6055408f801d0d4a07dc31989f70a8a141c07d813f00be004c10587ff035a1d12043c01d03ee05a408f80ad00f605b40498087092619a432c8663066e0252049c10700f601e44838175128e1dfc06b889d044602ec05f894b0ae215d42bb88810ab215240b782650bc2178c3998093029505be173843b035a25b40ef416d8bd6041c483877f113a088c31680bb034502b60aa811f015902be05788ac815b007411d8245027e06c411d8209015905a600e81f702aa047c31986a5020e05a4456866a82d305a444e866a82d302ec39f8393069612342b688810a860edc173874482bf08341304095835a10a41b6809482bb00740fb4155822e047c0ae815480b71054166818300b6097c4ca415d803a053c0024155847604fe00e819081a70824069411f803a13bc27080048197032c08f413993d61c6a052c2e7014904d60b98700826304c411382290d2504c644386ae825b089c21d8186824f0b1c28e81a681e3210c42283db07d5032e380862f00fe1a82056c6a30d121a94150843b039620f200ec075043600740db80cb09ea092c111853b1336237c05686bf0d6e1b0409c833e815b032c00e81b709ea092c00982230a7608744cd810700f6237c1d880f1073e0d6c0388457028e01e405686670c5e1c642eb80430352050418a81fb0f4d03c610e80ad0e86199c38c82cf0e7902b6056861b0cba03c438e40ad840e04b405681270bd504b633586330e7203440bb4127828204c40d4816c819701d429d821b043a084c065807b0c9a19e435f83530d6e181c35984dd0d7503de1e581350665032e03a801d09ea14ec10e8213036e01ec07b85fb01961a8434a81710d3d03de29d80f709ea087409f821d040e0dac32c80cf02ee1bea07bc4f50496088c29d821d042603dc31785eb0c6604e430d40f7843a05e429d813f092e13d410e8213029e17ac314861b050a25dc313862d08220d9412e82c101ed032e0a786410c86050414740af818e09740e2401d840e084c10e821b003a02bc03d8075020e14ec35b864d0d7e181c35d80d102ba227c05d89310d7902be00e8075043614ec35f8213043a086c326835313ee150404e86b70cf226b4303401d80ea0072040c4ef024d0076040801d00f614ec10e82130cce1c64047c53b0c5e1d0439a82df0852023c3a180ad0e01023e11884ef06f605bc1ec81bf056221a2040c01d00f60874109820701021c6c30d865d0e2a023c0968176810300741c9810700f614ec10d821301960d4c05788790682160c2c2854311020d3c316839f022a02cc11f823d0101032e1c9807b0a760874334858b0bd6021c3318589035e10a429e8661019619ac32c843b130615a2065c36502f2041c24b823109de049c1de899100e204543be80ca827f05a4380401d80ea0074109853b043a19a43a0807b0e3602be39b81710c61007600e823d047e14ec10d8213027e02bc040c0810e020e4c43c8616827f087432c81ab100902be0af8804810306ac19e401d8a76086c10e8213040e01ec15e8243003a0ae41cf835b01020abc05d8911022a1e943d7837f00f2129c33e8155015e0612040c13f028e1d94153401d8486086c10e8213075e125c2738081138a0de41c5811500f2063c0aa8063015e00740c2c18500b90af629d821b043a084c10388af049613bc25b82b9073e0c8c08487af07850ae615e865d06860ae40678698857b0af41a8837512ee1cf21bac8790c5a17ec45b863286a3191433342af855e076c40b42af840e0e4c1ba88d3055e0d4443c85f686eb197432c8351930228821a6c48b12590d1643889a70bfd0d0e32e861b0d6e1c5c34a80cf0a150716212810a8213232c08481c484df0b7413743418c62269c314416d847e05b2133c06904cd0cfe10e864c867b05040b642f780fa023a098c14f02610a864c0847f0e0904c60d48141026105a60a786670d4205a4317428f835205b60b6883a82e7089c3a14131906a04c44e289c3109a216c0d087d082db04c44e289c3109e217c0d087d282cf05b40b3879102e61fba0b4c043035201fc3c981690f91051e0a3876105420f2424c828e859f25cc291834e8573227c390416980061eaa07bc16907521dc407b854f00b905de1c88176855f) (ReplayFast.packedGroup 6 0x1b2c27482250c1e205c004824f040e2322004c23d037625e440940078dba001c3728029001223cc32a400980521b7401580090026081c10e821b0ca6245c358851503d5004e00980070dca0e7c1ad803f0056002407080c70ca6245c24984c7020a1942009c6dd000e1b941cf835b007e004c2f380c7043a0382014c0130c1e00a401580870ece0d4c4fb86c90a8100a604383530dba001c372839f06b600fc015821313ee15140708507005202ec43981d7039a066c3f5404d83aa1fca015c0090d05004e00486830026021c01587670daa1b7400386e5073e0d6c109803f01c100ae00980070dca0e7c46282510caa169c03740138026001c37280c70ca9004e01580130176021c1a980cf02b618440768041040e001c372839f041e1b7435881bb049e01341ad803e809b12b4014402b8026169c00386e5018e0024043863f0b1a0d4c47b802b077215042a288b30a0e131c0438009000e1b94063863f06a602ec1cf83a7066a124c1ad80ef0d0200fc103820f0dba1ac40dd804c80570e4c04340138056002600480070dca1dfc32a40098dba237c04383530d960d6436a40078dba002400386de80130024009821101b60d9c0478100802719544ab8945010d002600480130daa015c2638493010e0d2c1c788e707da0b1403b86e080af001c37486df03820c0404385a90b4e1b7c37184510d061d9c02c86548027001c04386d50926183c00988e700ae0b7417484370299015e043834b00e5004e249808706960e3c16886cb044e0622004c6d5098e00243078493010e0d2c1c788e707da01dc16d86e08013124c043834b05ce239c03940078012021c1c78007076a150445986d50ad21b2a004c007010e0e3c1da854111be1b2c269843b0406046c341400784f21ba4004800709ea05ac35880630026179c079879a802715bc3cd400780ae1ba43418107117e13d43cf816b0446131c0038013011601dc36c82890dad015e374811709a613d43cf89d1042608ea015c4d30379002637484d30012045c1268009010e0e3c02b83a30a820cbc04382e304f20c6427a821d1036024436782ed00560c1c40c4091822e0a8c4fc40578c16015c055860c80af00240f184f506d2087441480dd01a61ac2004c087071e024c04a8107117e251c0ba80090afa15fc3068493054a02443094009928e01f4484822302ea134c04380070012131c246816500ae16bc165826880af041c45f805700ee1b5a04ac0870bea01dc34282d502ca122c27a81448127021c1a5838f05c60edc2a088b3012602ac33f86808127021c1c7834b05c60edc2a088b30a6a041c45f894702ea07a416485a30b4a1b64048c0d90122229444e408f9422021e05a86e680e70e4c4eb405f85a20d4c154889a80af223c02b808a80b704f40a4403f87a60662008c075002100863dc81cf0f4100761ae87af134627843c540118a7600740fb803f0042004446f86a0802301cc0088021007e01ec02d88df0d45016e02d802111be017c34484c706a60e4c1dc85411166237c137843b1242136419a8223142e04fa02fc8df0d49016e1a983930042126c46f801d0c0617dc2ff8605068a0b6c21484c70876150c2a388810ace156426881d306b60ca2008c03f0042237c350803f00e601ec02d802111be0044324864b0c8e190421d808f0aa61574459854912420cac4d3401180e6008446f8011007e016c03d826f003a0da4479889902fa02ec04a824100be0c2c04386a3035a2002043c68f04321a4202fc899135e1f8c03888a480b7008446f85e500f6016c043405580f2135a01fc05500be033c01f802111be007402d809304c2088c065850f0a22145c44085070af21d0c489832b1172033c1a7873d06b60acc16b88aa8127008402d805f019e00fc46f81db0196145c2bc87430e0215843a0405f804200fc02f807b098e007439a86670e020e6447981f70e7a1d0424689530ac1017e01f802100b61d0a02ac62f007f00fc03983930042017c06788ff0a82150c440807b00aa131c19786fb05ba0d3c0f08a170dfe10a4359835b05661c0a02ac39311fe150404e801d0e72024c130822300a9024e382839311fe150404e80cf00fe04640cb874480bf00fc0398021003a024c11180a300f602940fb805e814b196447988990176029202fc05f03fa1cda052c8a10dfd028e00e81f70cd623cc44c887b01760104382875d00fe0b9c0a880a4812b126c1b480db113202fc0ff817a812700740908244807f01cc1c9809311fe150c440854111660274010849b003a18cc2638617069e230c441822b0c5a18c43158a0509b20d6c0db84f50342069421b819d056620a4260884f007e20ea049c021003a07dc03d85eb010f23cc44c862d01760d2c31984c70c520c3431840738042016e00e822f09de091c0d880de80ab21d450240218a76008438c8021003a01540fb871b00f6047c1c9861b05ce016c48585470ab2021c38a808f002601cc50c408f835a10ec08740878042047c38e407385ee04fa02dc01d03ee1c6c173807b0e3a1c54214865d020e241c0ba8223035a10ec4c1892280ab008408f80550dea1c8c26386210d3200740fb871b0272230c21d85750ab20c8403d871e80ab008408f801d00aa016c03981f70e3501ce1c983530772150445984c700e617e4461861480b7057426383930e36)) (q (ReplayFast.packedGroup 6 0x1cb2017c0110df100b6008869c804b00443984007800e03641a44015822a02e44c5400d873e0242005c011046d00260088724800b041c1d8806500d60cc2001c011000611242758005092e0024209831300de0ebc03880b1031608d4015801502460d2401b82b48007001427584970012104c25c800300de149c1a3847909920f8c1f5803d06f20242004c011000601bc00284eb120200240058221004a0034060852708f211ec26481ef0026034c136827100560c0a006c011000a13ac24b806f0012002c11080250972000c220810107c60044004800b044213ac002849700de009425c84410892111403a8053097200ac006402589d612c420780670195002e004800509d6125c037800b015a12e422480d48017002400184eb0962002c29384790716132445683ea801700940048003000a01bc0168059092e13ac258831b089211141d783e308ce07e404080ef01ea130c504827700160a5c057402d888211140128003000a13ac24b805907c601d40264025801212c400284eb092e0094160400980de00144a880a508ca000c02c8005092e13ac4df84bc800713ac0048005131a125c03780a9097203cc001802c801b004404d80850f9607440e787c313fa1f12001c4eb131a125c260821709720ebc0718233080620dc01d805306620e0c006846f07de000c143402d89d600b404483790716132401a8115016e06d2016c011013602143e7400980de001400484eb092e02a4260821f005a00e401f402d802213ac002849700de02a42608009043e12e401689fd00d20314169802e807f004435c403980de00142758497015212e42608009075e087c0a38039016a073c0ee8157101221ac3f040398fce073c0ee87f510d61f6a004c01109d6001424b806f015213040788220800b004c008806f0056001404683651202016c004400580de028c2758039096600fc027846f0a4e1324002403f81c2119c0ac403980de028c1b2833909d6125c48084bb0092013c07080ef071a119c07d80b1010201b41c3803f007207241e1404f86ca13ac480801308f9012600884eb06ca0da423980f10092018c064400586b612cc248807100090026008836506b62564275800910cd003e0378369001d012e06787e4807b125c1d780db04ea0d2401e8404805f13241454003805e000c04c403f88ce285418140018a76000201ac379090208b2006c00d069100ce1ad8a0a80470eb4100401f8106017a00ac88900f2015c059400f812603fa006c2b502550006006839d11161dcc44288e300de035c01f8055009618940118001009e00cc23a810d003e126c25481e50d72003c08e8891002a0a5422a401f91c60e74445806f01ae015402586250046013c0868773110a11d40198051006a00fc053800d06c60eac01883810ed6021415f80150f6a007c35c402380de0034011805700f6021c45d405580de00343b983630756037407e810300ae02aa01fc00d06c6238c083803f120e250442b807300a9003610f86b90ee612ac037808b11c60e7444580d7096a085c10f888506c6003431282f5011e113c0bf8239065a030c43287bd02c62122045c363073a0eac07c801b013a0452006c773110a087c04f8475096a0e7444588e302ce00944488057002a01bc01283630116024c1ce888b01ae1dcc25784ab096a087c44283ab026e00340c98327069100360068273112e0c1206ec4ab067500a648a839b005219f2048c02700ae0242013c115004e01ea060c4eb09cd02f605e8152817f1cac4bb871280d3060406084c080b301a4211841900b102761c2803100f5025604a803e8047006c01180fc80bf10fc02f408d81120e1c275844904a60adc16180dc80e303c407b404785ca011a034c06900b1014e038808c8097014c025807b022a02fc04e40758266120c03a40d580de035206ec0df01b9012602482f881931f0426787be818b244450640c38f021e0c0fa40b589d61fca055c0c5010e289405a406783da02aa01dc4eb089220da00cc03f01c6222406180c900ce223401d801880ab019c043400780aa001a080c267000d03de07b800681a7034c003407980f2001a07dc42d000d03ce0dc800681e306cc00340ef8862001a070c42f000d035e008872e80e7035c1d8802f024a08dc039855a815f044c0884029805202ba02ac02900a901b6014806c81bf00a40f340dd805226aa06dc02904a903660148290811b00a404640b1805202c2069c0290275032e01483f6816b00a449940b38052158a056c0290a7102ae0148292815300a423540a5805224da051c02908d1027601488bc812b00a40594093805224fa048c0290ef9023e01480a8811700a4481408780522292040c029119901ee014810a80eb00a41f0401980520062039c497093608da038c4a3025e04cc11980e3040901be00885c880b30654003405780e2001a01fc39d131d007e08e801f097d00ae03a800680531734008c011000d004e03d800680131cac39282590e4d001e00480290dba13bc003821d038e204c0e6880e800f195400380098dba00a411784ef04260922003c6dd000e002400986db0d0216942d18107046202044d840138052004c043835306fa1b92014c0070dd5002600386eb0daa00243728013873e13bc1ad8109007e06d2004c08706a6001c43b85410a8a027428386eb09de) (q (ReplayFast.packedGroup 5 0x1141aa803d0092053c0048035129e15042a18545116622042b385290a0e00342458165000a0134214842708560e7c1ad806701ae000c0128055039a22ac19a80e912420c3c0a1400d801600ec0008033069e0132002c39905321344262800500a900261cc8007001600ec10a849b00de13cc480836101ae009402a84bf0852122c26885650ad614940f8804d003200b4197802e800f002c01d821509360a6403a84bf09160e64003803509e6240406b805505be10a426885650ad60164299806900c6002412b829c800b00041a9800b00762254455804d019e00140164007801600ec24d821500ea12fc245806f00020b7444a804d000e066c072800c800f002c01d849b042a01d425f848f0622253c2a185670a620b74245806f0002244412b892d01ae000c012802f03fa007c016804f076202040318006801700040058935006a0d4c007802506b200ba007c0030017003c06b81e300de00b40088035012a2404005401180560e4c00082e7121e151428385430ace14c41a981e30022125418b839f06b6005c02280bb04ae01ec428834d0071003e06b8001001e00d41a9801d00c200ba00ec00f006a035c039803908520b6c000835303c627dc2a285070a8614c41c9801103c20e7c1ad801706e20a6a00bc08b0001003e08b80d703c60e74480805b002e0214007890d00a2009402782630071005e06b811703c6240402d802511d2005c297804f003a018c04188d1083e0dbc1b9807d05d60a7c01c401d8002240401288e90a06034402581d9107d00563d788f513fa267a007c05f00d9000601b800f000200d2007c037002a007405d807900ae003a00ec01300de00a4450804c802b01bc00a8041009900560138915018e0e7c00e801480830104032c013007101060208065005a00ac16e809700fe00ba032c02b128e1dfc03e804d10ee1534280801300720b7403280410141019600980390efe013443b85431102099424680bb02ca01941694085873a0d8404283be80db01b41df408b863a0c92044c09f0611017604f805c810f027c0f94053813e014a028c2fb00a1021617a80508067126c019408389a60152004c28300110206178800880f7096c00440778502002203ac365001100ae015805080e701dc0284071882a0022036c00905fe0142035c2fd001101a6177800880cf141c13d892b01d501961b3800880c709ac0044027873e031c1ae895d004d017e1af80088023004405f405b80220cb202cc0110575015600889ec80a700440e1405180221892027c0110e510136008872a809300442e5403d8022171a01dc0110e2500e60088726806f004432f40358022) (ReplayFast.packedGroup 4 0xac000800900990006003801300720004002803506a6256c2a2850705ba0e44001803f0086002c01d849b073e0d6c50b8153041e033406780bb00ce00b448883b100ee0a32004c005006a004c01c800106a6256c2a28507000602f401f4007802600e40008005006a0b74001803f00861e5c0098039000a00d416e8001001600ec24d800301ce021c03a876d0ede00c400d805c800b24340008003007e010c0738005033e01a406b8087035e102400380530f6d001e0008003001600ec24d803f00860d8400280e700d2021c0cf80d7035e001c01680cf06aa002412b80470a5a13ec32b400980060004073800500d2021c1b08013007200fc021800904b201344c38911002a12c40cd820f004100260008003007e010c00280e700d2021c3ca4007833e24bc071802300a61d8a002c901004a004c01c8003007e013c002806b063e035a002c013126a0222001c0650002000c203841300e2035c02282d90852001401a8007120201541cc800106aa141428485670a56134413f848b04ae09641ab804c800f000c20380710826035c0028035120200941b0839d05b2000402280070a52155c230802e800f00041aa827f04fa095c12c80ed12520132002c0030826035c203807108520e6417081ad005d000e00382d90002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13459 : (runProg 6 (evenMask 217) (s13459,get4 s13459 0) p13459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h62 h64 h70 h78 h80 h87 h90 h93 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u26 Z1526 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1532 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1537 26) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s13459 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7337 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1410,(R u113 Z2614 113),Z4779⟩,⟨Z309,Z1864,(R u113 Z2924 113),(R Z5210 u22 22)⟩,⟨(R Z614 u80 80),Z2094,Z3399,(R (R (R Z5537 u29 29) u87 87) u93 93)⟩,⟨Z1031,(R u109 Z2322 109),Z4002,Z6618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7405,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1460 u90 90),(R u113 Z2719 113),Z4844⟩,⟨(R (R Z375 u6 6) u16 16),(R Z1969 u6 6),(R u107 Z3042 107),(R (R Z5263 u29 29) u93 93)⟩,⟨Z761,Z2201,Z3578,Z5693⟩,⟨Z1164,(R u109 (R u78 Z2364 78) 109),(R (R Z4316 u22 22) u87 87),Z6783⟩⟩,⟨⟨⟨Z141,Z7526,Z141,Z141⟩,Z1660,Z2815,(R Z4923 u87 87)⟩,⟨Z489,Z2049,(R u124 Z3103 124),(R (R Z5372 u29 29) u93 93)⟩,⟨Z941,(R u107 Z2234 107),Z3758,(R (R Z5743 u29 29) u93 93)⟩,⟨Z1247,(R Z2484 u80 80),(R Z4388 u87 87),(R Z6883 u64 64)⟩⟩,⟨⟨⟨Z191,Z7745,Z191,Z191⟩,Z1779,(R Z2865 u64 64),(R (R Z5003 u29 29) u93 93)⟩,⟨(R u107 Z556 107),Z2066,Z3258,(R (R (R Z5456 u22 22) u29 29) u93 93)⟩,⟨Z998,(R u124 (R u107 Z2274 107) 124),Z3861,Z5972⟩,⟨(R u30 (R u26 Z1326 26) 30),(R u113 Z2521 113),Z4678,(R (R Z7183 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7348 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z1415 26),Z2647,(R Z4789 u32 32)⟩,⟨Z330,Z1887,Z2942,(R (R (R Z5224 u29 29) u87 87) u93 93)⟩,⟨(R u109 (R u78 Z651 78) 109),Z2100,Z3436,(R (R Z5547 u32 32) u87 87)⟩,⟨Z1040,(R u109 Z2326 109),(R (R Z4078 u29 29) u93 93),Z6674⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7428,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1591,(R u62 Z2748 62),(R (R Z4851 u29 29) u93 93)⟩,⟨(R u70 Z383 70),Z2020,(R u124 Z3083 124),Z5287⟩,⟨(R Z774 u80 80),(R u43 Z2212 43),Z3654,(R (R (R Z5710 u29 29) u32 32) u93 93)⟩,⟨Z1207,(R u45 (R u43 Z2395 43) 45),(R (R (R Z4328 u22 22) u29 29) u93 93),Z6796⟩⟩,⟨⟨⟨Z161,Z7543,Z161,Z161⟩,(R (R Z1674 u80 80) u94 94),Z2821,Z4933⟩,⟨(R u78 Z503 78),Z2053,(R u109 Z3143 109),(R (R Z5419 u22 22) u87 87)⟩,⟨(R Z985 u87 87),(R u107 Z2241 107),Z3762,(R Z5756 u32 32)⟩,⟨(R Z1304 u90 90),(R u113 Z2506 113),(R (R (R Z4514 u29 29) u32 32) u93 93),(R (R Z7056 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z7839 u64 64),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R u43 Z1789 43),Z2872,(R (R Z5008 u29 29) u93 93)⟩,⟨Z573,Z2076,Z3263,(R (R (R Z5460 u22 22) u29 29) u93 93)⟩,⟨Z1002,(R u124 (R u107 Z2278 107) 124),Z3875,(R (R Z6108 u16 16) u80 80)⟩,⟨Z1383,(R u113 Z2552 113),Z4739,(R (R Z7295 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7360 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1445,(R u124 Z2671 124),(R Z4804 u22 22)⟩,⟨Z341,(R u109 Z1918 109),(R (R Z2997 u90 90) u126 126),(R Z5229 u87 87)⟩,⟨(R u78 (R u70 Z702 70) 78),(R u109 (R u107 Z2129 107) 109),Z3463,(R Z5580 u87 87)⟩,⟨(R u70 Z1137 70),(R u45 Z2331 45),(R (R Z4212 u29 29) u93 93),(R (R Z6764 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7452 u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1608,Z2776,(R (R Z4855 u29 29) u93 93)⟩,⟨(R Z404 u80 80),Z2032,(R u124 Z3093 124),(R (R (R Z5316 u22 22) u29 29) u93 93)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u43 Z2222 43),Z3672,(R (R (R Z5716 u29 29) u32 32) u93 93)⟩,⟨Z1238,(R u109 (R u107 Z2421 107) 109),(R Z4350 u22 22),Z6810⟩⟩,⟨⟨⟨Z176,Z7646,Z176,Z176⟩,(R u113 (R u65 Z1714 65) 113),(R Z2838 u87 87),(R (R Z4952 u22 22) u87 87)⟩,⟨(R u43 Z522 43),Z2058,(R (R u62 Z3179 62) u64 64),(R (R Z5426 u22 22) u87 87)⟩,⟨Z990,(R u43 Z2247 43),Z3794,(R Z5773 u32 32)⟩,⟨(R u30 (R u26 Z1313 26) 30),(R u113 Z2510 113),(R (R Z4524 u29 29) u93 93),Z7110⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R u107 Z1827 107),Z2880,Z5032⟩,⟨(R Z590 u16 16),Z2081,Z3299,(R Z5505 u22 22)⟩,⟨Z1007,(R u45 Z2309 45),Z3882,Z6296⟩,⟨Z1392,(R u113 Z2557 113),Z4746,(R (R Z7305 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1456,(R u113 Z2708 113),(R (R Z4816 u32 32) u87 87)⟩,⟨(R Z349 u87 87),Z1943,(R u124 (R u107 Z3033 107) 124),Z5253⟩,⟨(R Z746 u16 16),Z2155,Z3510,(R (R Z5658 u29 29) u93 93)⟩,⟨Z1150,(R u62 (R u45 Z2337 45) 62),Z4280,(R (R Z6774 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7507,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1623 u87 87),Z2795,Z4878⟩,⟨(R u65 Z449 65),Z2044,(R u124 Z3099 124),(R (R (R Z5363 u29 29) u32 32) u93 93)⟩,⟨Z932,(R u107 Z2228 107),Z3688,(R (R Z5731 u29 29) u93 93)⟩,⟨Z1243,(R (R Z2458 u16 16) u64 64),(R Z4376 u87 87),Z6829⟩⟩,⟨⟨⟨Z185,Z7663,Z185,Z185⟩,Z1742,Z2847,(R (R (R Z4968 u29 29) u87 87) u93 93)⟩,⟨(R u107 Z547 107),Z2062,(R Z3235 u64 64),(R Z5447 u22 22)⟩,⟨Z994,(R u107 Z2270 107),Z3829,Z5846⟩,⟨(R u30 (R u26 Z1319 26) 30),(R u113 Z2514 113),(R (R Z4536 u29 29) u93 93),(R (R Z7173 u16 16) u80 80)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z1837,Z2888,(R (R Z5197 u29 29) u93 93)⟩,⟨Z605,Z2087,Z3310,(R (R (R (R Z5532 u29 29) u32 32) u87 87) u93 93)⟩,⟨Z1017,(R u109 Z2316 109),Z3886,Z6384⟩,⟨Z1397,(R u113 Z2603 113),Z4772,(R (R Z7316 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7338 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1411,(R u113 Z2617 113),Z4780⟩,⟨Z310,Z1884,(R u113 Z2928 113),(R (R (R Z5211 u22 22) u29 29) u93 93)⟩,⟨(R Z616 u80 80),Z2097,Z3432,(R (R (R Z5538 u29 29) u87 87) u93 93)⟩,⟨Z1032,(R u109 Z2323 109),(R (R Z4006 u29 29) u93 93),Z6620⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z7406,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1572,(R u113 Z2720 113),Z4848⟩,⟨(R (R Z377 u6 6) u16 16),Z1996,(R u107 Z3044 107),(R (R Z5264 u29 29) u93 93)⟩,⟨Z767,Z2202,Z3579,Z5701⟩,⟨Z1166,(R u45 (R u43 Z2383 43) 45),(R Z4322 u22 22),Z6788⟩⟩,⟨⟨⟨Z158,Z7527,Z158,Z158⟩,Z1669,Z2816,Z4925⟩,⟨(R u78 Z492 78),Z2050,(R u124 Z3104 124),(R Z5373 u32 32)⟩,⟨Z970,(R u107 Z2238 107),Z3759,(R (R Z5746 u29 29) u93 93)⟩,⟨(R Z1252 u87 87),(R Z2485 u80 80),(R Z4392 u87 87),(R (R Z7037 u16 16) u80 80)⟩⟩,⟨⟨⟨Z192,(R Z7762 u64 64),Z192,Z192⟩,Z1780,(R Z2866 u64 64),(R (R Z5004 u29 29) u93 93)⟩,⟨(R u107 Z557 107),Z2067,Z3260,(R (R (R Z5457 u22 22) u29 29) u93 93)⟩,⟨Z999,(R u107 Z2275 107),Z3868,Z5982⟩,⟨Z1360,(R u113 Z2549 113),Z4680,(R (R Z7186 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7349 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u26 Z1416 26),(R Z2650 u60 60),(R (R Z4799 u22 22) u87 87)⟩,⟨Z331,Z1888,Z2946,(R (R Z5225 u32 32) u87 87)⟩,⟨(R u109 (R u78 Z653 78) 109),Z2101,Z3439,(R (R Z5550 u32 32) u87 87)⟩,⟨Z1041,(R u109 Z2327 109),(R (R Z4080 u29 29) u93 93),Z6678⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7429,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1592,(R u62 Z2751 62),(R (R Z4852 u29 29) u93 93)⟩,⟨Z385,Z2021,(R u124 Z3085 124),Z5288⟩,⟨(R Z775 u80 80),(R u43 Z2213 43),Z3656,(R (R (R Z5711 u29 29) u32 32) u93 93)⟩,⟨Z1208,(R u109 (R u107 Z2409 107) 109),(R Z4334 u22 22),Z6798⟩⟩,⟨⟨⟨Z172,(R Z7545 u64 64),Z172,Z172⟩,(R (R Z1675 u80 80) u94 94),(R Z2835 u87 87),Z4936⟩,⟨(R Z509 u90 90),Z2054,(R u109 Z3145 109),(R (R (R (R Z5420 u22 22) u29 29) u87 87) u93 93)⟩,⟨Z986,(R u43 Z2243 43),Z3763,(R Z5763 u32 32)⟩,⟨(R (R Z1305 u90 90) u93 93),(R u113 Z2507 113),(R (R (R Z4515 u29 29) u32 32) u93 93),(R (R Z7057 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z233 65),(R u107 Z1815 107),Z2873,(R (R Z5011 u29 29) u93 93)⟩,⟨(R Z586 u16 16),Z2077,(R u124 Z3295 124),(R (R (R Z5463 u22 22) u29 29) u93 93)⟩,⟨Z1004,(R u45 Z2299 45),Z3878,Z6122⟩,⟨Z1385,(R u113 Z2553 113),(R (R Z4740 u29 29) u93 93),(R (R Z7296 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u124 Z1446 124),(R u124 Z2672 124),(R Z4806 u22 22)⟩,⟨Z344,(R u109 Z1930 109),(R u43 Z3018 43),(R Z5230 u87 87)⟩,⟨(R u78 (R u70 Z715 70) 78),(R u109 (R u107 Z2139 107) 109),Z3464,(R (R (R Z5653 u29 29) u32 32) u93 93)⟩,⟨(R u70 Z1140 70),(R u62 (R u45 Z2332 45) 62),Z4224,(R (R Z6767 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7502,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1617,(R Z2781 u126 126),(R (R Z4858 u29 29) u93 93)⟩,⟨(R u65 Z434 65),Z2038,(R u124 Z3094 124),(R (R (R Z5329 u29 29) u87 87) u93 93)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2223 43),Z3677,(R (R Z5726 u29 29) u93 93)⟩,⟨Z1240,Z2435,(R Z4352 u22 22),Z6819⟩⟩,⟨⟨⟨Z178,Z7647,Z178,Z178⟩,(R u113 (R u65 Z1720 65) 113),Z2840,(R Z4954 u22 22)⟩,⟨(R u43 Z531 43),Z2059,Z3211,(R (R Z5430 u22 22) u87 87)⟩,⟨Z991,(R u43 Z2249 43),Z3826,Z5810⟩,⟨(R u30 (R u26 Z1314 26) 30),(R u113 Z2511 113),(R (R Z4528 u29 29) u93 93),(R Z7117 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R u107 Z1828 107),Z2882,Z5047⟩,⟨(R Z591 u16 16),Z2083,(R u124 Z3307 124),(R (R (R Z5521 u29 29) u87 87) u93 93)⟩,⟨Z1008,(R u45 Z2310 45),Z3883,Z6304⟩,⟨Z1393,(R u113 Z2558 113),Z4747,(R (R (R Z7306 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u124 Z1457 124),(R u113 Z2712 113),(R (R Z4838 u29 29) u93 93)⟩,⟨(R Z350 u87 87),Z1964,(R u124 (R u107 Z3035 107) 124),Z5257⟩,⟨(R Z747 u16 16),Z2176,Z3540,(R (R Z5659 u29 29) u93 93)⟩,⟨Z1153,(R u109 Z2356 109),Z4284,(R (R (R Z6778 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7511 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1624 u87 87) u93 93),Z2796,Z4894⟩,⟨Z459,Z2046,(R u124 Z3100 124),(R (R Z5365 u29 29) u93 93)⟩,⟨(R Z933 u90 90),(R u107 Z2229 107),Z3708,(R (R Z5733 u29 29) u93 93)⟩,⟨Z1244,(R (R Z2459 u16 16) u64 64),(R (R (R Z4378 u29 29) u87 87) u93 93),Z6843⟩⟩,⟨⟨⟨Z187,Z7664,Z187,Z187⟩,Z1768,Z2853,(R Z4974 u87 87)⟩,⟨(R u107 Z548 107),Z2063,(R Z3236 u64 64),(R Z5453 u22 22)⟩,⟨Z995,(R u124 (R u107 Z2271 107) 124),Z3830,Z5856⟩,⟨(R u30 (R u26 Z1320 26) 30),(R u113 Z2515 113),(R (R Z4540 u29 29) u93 93),(R (R Z7174 u16 16) u80 80)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z1859,Z2891,Z5200⟩,⟨Z607,Z2090,Z3339,(R (R (R Z5534 u29 29) u87 87) u93 93)⟩,⟨Z1021,(R u109 Z2317 109),Z3988,Z6476⟩,⟨Z1407,(R u113 Z2604 113),(R (R Z4773 u29 29) u93 93),(R (R (R Z7319 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1412,Z2626,Z4783⟩,⟨Z320,Z1885,(R u113 Z2934 113),(R Z5214 u22 22)⟩,⟨(R Z617 u80 80),Z2098,Z3433,(R (R (R Z5541 u29 29) u87 87) u93 93)⟩,⟨Z1036,(R u109 Z2324 109),(R (R Z4008 u29 29) u93 93),(R Z6626 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z7410 u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1589,(R u113 Z2726 113),(R (R (R Z4849 u29 29) u32 32) u93 93)⟩,⟨(R Z378 u16 16),Z2017,(R u107 Z3045 107),(R (R Z5267 u29 29) u93 93)⟩,⟨(R Z772 u80 80),Z2203,Z3620,(R (R (R Z5708 u29 29) u32 32) u93 93)⟩,⟨Z1167,(R u45 (R u43 Z2393 43) 45),(R Z4324 u22 22),Z6793⟩⟩,⟨⟨⟨Z159,Z7529,Z159,Z159⟩,(R (R Z1672 u80 80) u94 94),Z2818,(R (R Z4926 u29 29) u93 93)⟩,⟨(R u78 Z496 78),Z2051,Z3105,Z5385⟩,⟨(R Z983 u87 87),(R u107 Z2239 107),Z3760,(R (R Z5749 u29 29) u93 93)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z2486 u80 80),(R (R Z4472 u29 29) u93 93),(R (R Z7053 u16 16) u80 80)⟩⟩,⟨⟨⟨Z193,Z7809,Z193,Z193⟩,Z1781,Z2867,(R (R Z5006 u29 29) u93 93)⟩,⟨(R u107 Z558 107),Z2068,Z3261,(R (R (R Z5458 u22 22) u29 29) u93 93)⟩,⟨Z1000,(R u124 (R u107 Z2276 107) 124),Z3873,Z5984⟩,⟨Z1366,(R u113 Z2550 113),Z4734,(R (R (R Z7187 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7351 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1421,(R u124 Z2659 124),(R Z4801 u22 22)⟩,⟨Z333,Z1889,(R u62 (R u26 Z2965 26) 62),(R Z5226 u87 87)⟩,⟨(R u109 Z657 109),(R u45 (R u43 Z2103 43) 45),Z3460,(R Z5561 u87 87)⟩,⟨(R (R Z1094 u87 87) u93 93),(R u109 Z2328 109),(R Z4196 u22 22),Z6690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7447,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1604,Z2764,(R (R Z4853 u29 29) u93 93)⟩,⟨Z386,Z2022,(R u124 Z3089 124),Z5303⟩,⟨(R u113 (R u65 Z866 65) 113),(R u43 Z2214 43),Z3660,(R (R (R Z5712 u29 29) u32 32) u93 93)⟩,⟨Z1211,(R u109 (R u107 Z2419 107) 109),(R Z4336 u22 22),Z6801⟩⟩,⟨⟨⟨Z173,Z7570,Z173,Z173⟩,(R Z1676 u80 80),(R Z2836 u87 87),(R (R Z4941 u29 29) u93 93)⟩,⟨Z512,Z2056,(R (R Z3153 u93 93) u126 126),(R (R Z5423 u22 22) u87 87)⟩,⟨(R Z988 u87 87),(R u43 Z2244 43),Z3764,(R Z5769 u32 32)⟩,⟨(R u30 (R u26 Z1308 26) 30),(R u113 Z2508 113),(R (R (R Z4516 u29 29) u32 32) u93 93),(R (R Z7058 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z239 65),(R u107 Z1818 107),Z2875,(R Z5012 u32 32)⟩,⟨(R Z587 u16 16),Z2078,(R u124 Z3296 124),(R Z5480 u22 22)⟩,⟨Z1005,(R u45 Z2300 45),Z3880,(R (R Z6270 u16 16) u80 80)⟩,⟨Z1387,(R u113 Z2555 113),(R Z4741 u32 32),(R (R Z7297 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7373 u16 16) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u124 Z1448 124),(R u124 Z2674 124),(R Z4814 u87 87)⟩,⟨(R Z347 u87 87),(R u109 Z1931 109),(R u124 (R u107 Z3028 107) 124),(R (R Z5247 u29 29) u93 93)⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u109 (R u107 Z2140 107) 109),Z3465,(R (R Z5655 u29 29) u93 93)⟩,⟨(R Z1143 u94 94),(R u45 Z2334 45),(R (R Z4270 u29 29) u93 93),(R (R Z6772 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7504,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1619 u87 87) u93 93),(R Z2785 u126 126),(R Z4859 u32 32)⟩,⟨(R u65 Z437 65),Z2041,(R u124 Z3096 124),(R (R Z5330 u32 32) u87 87)⟩,⟨Z922,(R u43 Z2224 43),Z3680,(R (R Z5727 u29 29) u93 93)⟩,⟨Z1241,(R Z2456 u64 64),(R Z4354 u22 22),Z6821⟩⟩,⟨⟨⟨Z179,(R Z7651 u64 64),Z179,Z179⟩,(R u113 (R u65 Z1723 65) 113),Z2841,(R (R (R Z4955 u22 22) u29 29) u93 93)⟩,⟨(R u107 Z542 107),Z2060,(R Z3232 u64 64),(R (R (R Z5443 u22 22) u29 29) u93 93)⟩,⟨Z992,(R u43 Z2251 43),Z3827,Z5831⟩,⟨(R u26 Z1315 26),(R u113 Z2512 113),(R (R Z4532 u29 29) u93 93),Z7159⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R u107 Z1830 107),Z2886,Z5050⟩,⟨Z594,Z2084,(R u124 Z3308 124),(R Z5527 u87 87)⟩,⟨Z1009,(R u45 Z2311 45),Z3884,Z6332⟩,⟨Z1394,(R u49 Z2576 49),(R Z4769 u22 22),(R (R Z7309 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7399,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u124 Z1458 124),(R u113 Z2713 113),Z4840⟩,⟨(R Z351 u87 87),(R Z1966 u6 6),(R u107 Z3037 107),(R (R (R Z5258 u29 29) u32 32) u93 93)⟩,⟨(R Z748 u16 16),Z2177,Z3543,(R (R Z5662 u29 29) u93 93)⟩,⟨Z1158,(R u109 (R u78 Z2359 78) 109),Z4296,Z6779⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7523,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1656,Z2797,Z4897⟩,⟨(R u26 Z475 26),Z2047,(R u124 Z3101 124),(R (R Z5367 u29 29) u93 93)⟩,⟨(R Z934 u90 90),(R u107 Z2230 107),Z3713,(R (R Z5738 u29 29) u93 93)⟩,⟨Z1245,(R (R Z2460 u16 16) u64 64),(R (R (R Z4380 u29 29) u87 87) u93 93),Z6860⟩⟩,⟨⟨⟨Z188,Z7667,Z188,Z188⟩,Z1772,(R Z2861 u64 64),(R (R Z4991 u29 29) u93 93)⟩,⟨(R u107 Z551 107),Z2064,Z3237,(R (R (R (R Z5454 u22 22) u29 29) u32 32) u93 93)⟩,⟨Z996,(R u107 Z2272 107),Z3831,Z5859⟩,⟨(R u30 (R u26 Z1324 26) 30),(R u113 Z2516 113),(R (R Z4552 u29 29) u93 93),(R (R Z7177 u16 16) u80 80)⟩⟩,⟨⟨Z300,Z1862,Z2892,Z5204⟩,⟨(R Z612 u80 80),Z2092,Z3392,(R (R (R Z5535 u29 29) u87 87) u93 93)⟩,⟨Z1025,(R u109 Z2320 109),(R Z3990 u22 22),Z6478⟩,⟨Z1408,(R u113 Z2605 113),(R Z4774 u32 32),(R (R Z7328 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7343 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1413,Z2628,(R (R Z4788 u29 29) u93 93)⟩,⟨Z328,Z1886,(R u113 Z2937 113),(R Z5223 u87 87)⟩,⟨(R u109 (R u78 Z648 78) 109),Z2099,Z3434,(R (R Z5544 u32 32) u87 87)⟩,⟨Z1037,(R u109 Z2325 109),Z4060,(R Z6628 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z7424,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1590,(R u62 Z2742 62),(R (R Z4850 u29 29) u93 93)⟩,⟨(R u70 Z380 70),Z2018,(R u124 Z3082 124),(R Z5270 u32 32)⟩,⟨(R Z773 u80 80),Z2204,Z3653,(R (R (R Z5709 u29 29) u32 32) u93 93)⟩,⟨Z1173,(R u45 (R u43 Z2394 43) 45),(R (R (R Z4326 u22 22) u29 29) u93 93),Z6794⟩⟩,⟨⟨⟨Z160,(R Z7530 u64 64),Z160,Z160⟩,(R Z1673 u94 94),Z2819,Z4929⟩,⟨(R u78 Z498 78),Z2052,(R u62 (R u45 Z3108 45) 62),Z5411⟩,⟨(R Z984 u87 87),(R u107 Z2240 107),Z3761,(R Z5754 u32 32)⟩,⟨(R (R Z1302 u90 90) u93 93),(R u49 Z2505 49),(R (R (R Z4513 u29 29) u32 32) u93 93),(R (R Z7054 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z7822 u64 64),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1782,Z2869,(R (R Z5007 u29 29) u93 93)⟩,⟨Z565,Z2069,Z3262,(R (R (R Z5459 u22 22) u29 29) u93 93)⟩,⟨Z1001,(R u107 Z2277 107),Z3874,Z6012⟩,⟨Z1371,(R u113 Z2551 113),(R Z4736 u22 22),(R (R Z7293 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z1427 26),(R u124 Z2665 124),(R (R (R Z4802 u22 22) u29 29) u93 93)⟩,⟨Z335,(R u45 Z1892 45),(R u124 Z2986 124),(R Z5227 u87 87)⟩,⟨(R u109 Z659 109),(R u45 (R u43 Z2114 43) 45),Z3462,(R Z5577 u87 87)⟩,⟨(R u70 Z1133 70),(R u45 Z2330 45),(R Z4200 u87 87),(R (R Z6732 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7448,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1605,Z2773,(R (R Z4854 u29 29) u93 93)⟩,⟨(R u70 Z391 70),Z2029,(R u124 Z3091 124),Z5306⟩,⟨(R u113 (R u65 Z872 65) 113),(R u43 Z2221 43),Z3671,(R (R (R Z5713 u29 29) u32 32) u93 93)⟩,⟨Z1220,(R u109 (R u107 Z2420 107) 109),(R Z4342 u22 22),Z6806⟩⟩,⟨⟨⟨Z175,(R Z7577 u64 64),Z175,Z175⟩,(R (R Z1677 u80 80) u94 94),(R Z2837 u87 87),(R Z4942 u32 32)⟩,⟨(R u43 Z519 43),Z2057,(R u62 (R u30 Z3176 30) 62),(R (R Z5424 u22 22) u87 87)⟩,⟨Z989,(R u43 Z2246 43),Z3767,(R Z5770 u32 32)⟩,⟨(R u30 (R u26 Z1312 26) 30),(R u113 Z2509 113),(R (R Z4520 u29 29) u93 93),(R (R (R Z7067 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R u107 Z1819 107),Z2876,Z5031⟩,⟨(R Z588 u16 16),Z2080,(R u124 Z3297 124),(R Z5502 u22 22)⟩,⟨Z1006,(R u45 Z2301 45),Z3881,(R (R Z6272 u16 16) u80 80)⟩,⟨Z1391,(R u113 Z2556 113),Z4743,(R (R Z7302 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u124 Z1449 124),Z2677,(R (R (R Z4815 u29 29) u87 87) u93 93)⟩,⟨Z348,Z1939,(R u124 (R u107 Z3031 107) 124),(R Z5248 u32 32)⟩,⟨Z724,(R u109 (R u107 Z2141 107) 109),Z3467,(R (R Z5657 u29 29) u93 93)⟩,⟨Z1149,(R u62 (R u45 Z2335 45) 62),(R (R Z4272 u29 29) u93 93),(R (R Z6773 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7506,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1620 u87 87) u93 93),Z2787,(R Z4861 u32 32)⟩,⟨(R u65 Z440 65),Z2043,(R u124 Z3097 124),(R (R Z5352 u29 29) u93 93)⟩,⟨(R Z930 u90 90),(R u107 Z2226 107),Z3684,(R (R Z5728 u29 29) u93 93)⟩,⟨Z1242,(R Z2457 u16 16),(R Z4356 u22 22),Z6824⟩⟩,⟨⟨⟨Z184,Z7662,Z184,Z184⟩,Z1731,Z2844,(R Z4957 u22 22)⟩,⟨(R u107 Z545 107),Z2061,(R Z3234 u64 64),(R Z5446 u22 22)⟩,⟨Z993,(R u107 Z2269 107),Z3828,Z5839⟩,⟨(R u30 (R u26 Z1318 26) 30),(R u113 Z2513 113),(R (R Z4534 u29 29) u93 93),Z7160⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z1833,Z2887,Z5196⟩,⟨Z599,Z2085,(R u124 Z3309 124),(R Z5531 u87 87)⟩,⟨Z1010,(R u109 Z2314 109),Z3885,Z6356⟩,⟨Z1395,(R u113 Z2602 113),(R Z4770 u87 87),(R (R Z7312 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7401,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u124 Z1459 124),(R u113 Z2718 113),Z4841⟩,⟨Z353,(R Z1967 u6 6),(R u107 Z3041 107),(R (R Z5260 u29 29) u93 93)⟩,⟨(R Z749 u16 16),Z2178,Z3575,Z5682⟩,⟨Z1159,(R u109 (R u78 Z2362 78) 109),(R (R Z4314 u22 22) u87 87),Z6781⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7525,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1658,Z2807,(R Z4922 u22 22)⟩,⟨(R u78 Z486 78),Z2048,(R u124 Z3102 124),(R (R Z5368 u29 29) u93 93)⟩,⟨Z936,(R u107 Z2233 107),Z3715,(R (R Z5742 u29 29) u93 93)⟩,⟨Z1246,(R Z2483 u80 80),(R (R Z4384 u32 32) u87 87),(R Z6880 u64 64)⟩⟩,⟨⟨⟨Z189,(R Z7686 u64 64),Z189,Z189⟩,Z1778,(R Z2864 u64 64),(R (R (R Z5002 u29 29) u32 32) u93 93)⟩,⟨(R u107 Z554 107),Z2065,Z3255,(R (R (R Z5455 u22 22) u29 29) u93 93)⟩,⟨Z997,(R u107 Z2273 107),Z3837,Z5865⟩,⟨(R u30 (R u26 Z1325 26) 30),(R u113 Z2518 113),Z4636,(R (R Z7178 u16 16) u80 80)⟩⟩,⟨⟨Z308,Z1863,Z2916,(R (R Z5208 u22 22) u87 87)⟩,⟨(R Z613 u80 80),Z2093,Z3395,(R (R (R Z5536 u29 29) u87 87) u93 93)⟩,⟨Z1029,(R u109 Z2321 109),(R Z3992 u22 22),Z6486⟩,⟨Z1409,(R u113 Z2613 113),Z4776,(R (R Z7333 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13459 ok13459)
