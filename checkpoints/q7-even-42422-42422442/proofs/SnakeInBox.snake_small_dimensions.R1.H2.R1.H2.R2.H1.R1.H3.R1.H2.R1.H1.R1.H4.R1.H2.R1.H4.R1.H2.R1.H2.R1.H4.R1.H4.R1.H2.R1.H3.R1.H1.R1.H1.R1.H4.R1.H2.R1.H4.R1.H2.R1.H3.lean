import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s33170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 119307817394313) (lf 819747499614322728) (lf 119307817394313) (lf 119307817394313)) (node (lf 7010591510958326464662) (lf 1071979319612260414) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 7674701312056231444522) (lf 2023575) (lf 2023575))) (node (node (lf 40134926082057) (lf 3260741) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692598437) (lf 13825458254) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015844192414) (lf 6789041407241773760524) (lf 105015844192414) (lf 105015844192414)) (lf 942147)) (node (node (lf 43432789811215) (lf 3408255) (lf 43432789811215) (lf 43432789811215)) (node (lf 1053944578930204834) (lf 1004396184921784334) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7969930299079227113608) (lf 855761998687109134) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108608430249)) (node (node (lf 5704425491) (lf 1032227) (lf 5704425491) (lf 5704425491)) (node (lf 102816619585683) (lf 1071972720797663268) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412361) (lf 936849888300892216) (lf 53331750412361) (lf 53331750412361)) (lf 16846315699))) (node (node (node (lf 1335443) (lf 3375385) (lf 1335443) (lf 1335443)) (node (lf 10671579275) (lf 954855488435683368) (lf 10671579275) (lf 10671579275)) (node (lf 101717107974297) (lf 7674512142180183867400) (lf 101717107974297) (lf 101717107974297)) (node (lf 761931) (lf 1044939574134423600) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3424599) (lf 110511187370117) (lf 110511187370117)) (node (lf 819747502366670982) (lf 1004396184519131144) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111747322053) (lf 738667307924226060) (lf 117111747322053) (lf 117111747322053)) (lf 8929278100447367282850)) (node (node (lf 927820697673220230) (lf 10603749406) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3020201997) (lf 116009215361044) (lf 3020201997) (lf 3020201997)) (node (lf 8634004080183119200394) (lf 6789140490831622602772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943819)) (node (node (lf 954846693886673028) (lf 102264245534736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987412501) (lf 116009885630506) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 8560054952304818077732) (lf 14027399313) (lf 14027399313)) (lf 1040503))) (node (node (node (lf 13221568645) (lf 3227941) (lf 13221568645) (lf 13221568645)) (node (lf 88521357615255) (lf 112162266251316) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015911276715) (lf 747672308155727880) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 8781532985775163473976) (lf 1826971) (lf 1826971))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 31339370061861) (lf 87970326142988) (lf 31339370061861) (lf 31339370061861)) (node (lf 4899528711) (lf 936825693676109836) (lf 4899528711) (lf 4899528711)) (lf 16443613413)) (node (node (lf 10035389073414974177288) (lf 13087703092) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7449485355) (lf 1062972117538930708) (lf 7449485355) (lf 7449485355)) (node (lf 112713566560397) (lf 747687708834709540) (lf 112713566560397) (lf 112713566560397)) (lf 15906676941)) (node (node (lf 10671562903) (lf 112160387203096) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025301) (lf 116010422517808) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 8781478931584518651940) (lf 134704738771141) (lf 134704738771141)) (lf 1693418338862694456))) (node (node (node (lf 11208302727) (lf 3162419) (lf 11208302727) (lf 11208302727)) (node (lf 303139) (lf 113262180548666) (lf 303139) (lf 303139)) (node (lf 4228341815) (lf 1062924286098276360) (lf 4228341815) (lf 4228341815)) (lf 1810645)) (node (node (lf 112711552835723) (lf 3277173) (lf 112711552835723) (lf 112711552835723)) (node (lf 128104447402121) (lf 950367282910494732) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 747685508603494414) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638257831)) (node (node (lf 936836693155233932) (lf 13690830883) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11142328850567661928462) (lf 122609506451536) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 100949364644900102929465358) (lf 855777398426681386) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1958125)) (node (node (lf 10330573028832560988180) (lf 102265185058846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407855638) (lf 134154579509296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 8707691956389057855526) (lf 581655) (lf 581655)) (lf 2007277)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 7969714099905612644488) (lf 7822257249148155150376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653869361651826838) (lf 1099008066416705644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729173) (lf 8560172049193664806954) (lf 729173) (lf 729173))) (node (node (lf 79791760605869320014209030) (lf 3408201) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125906229502117) (lf 954873078608461896) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 8781316788803793485836) (lf 1630403) (lf 1630403)) (lf 1990885)) (node (node (lf 2080497671) (lf 3539327) (lf 2080497671) (lf 2080497671)) (node (lf 1417261) (lf 1004400582968360974) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 8560117990604973473806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15638012073)) (node (node (lf 46732801155093) (lf 83572547584016) (lf 46732801155093) (lf 46732801155093)) (node (lf 6863008549520194945170) (lf 116009617195046) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535388905489) (lf 1044939577892864062) (lf 44535388905489) (lf 44535388905489)) (lf 7852564565))) (node (node (node (lf 872488965) (lf 3522841) (lf 872488965) (lf 872488965)) (node (lf 837756402512576650) (lf 102266124582956) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 101717040857256) (lf 828750301493657608) (lf 101717040857256) (lf 101717040857256)) (node (lf 679963) (lf 936856480001851440) (lf 679963) (lf 679963))) (node (node (lf 110512261243017) (lf 3440987) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035927981061849222) (lf 1004407179635572744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 6789149493632830849036) (lf 117111478853765) (lf 117111478853765)) (lf 7047258181)) (node (node (lf 1187857) (lf 11274838056) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 950352989795991572) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 6789149498030877360148) (lf 59928820162629) (lf 59928820162629)) (lf 9224444023324234301610)) (node (node (lf 954862087250813060) (lf 113259361976336) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638464533) (lf 950363986388828202) (lf 31339638464533) (lf 31339638464533)) (node (lf 942163) (lf 882795691481890852) (lf 942163) (lf 942163)) (lf 8523800679))) (node (node (node (lf 11074183301) (lf 3211559) (lf 11074183301) (lf 11074183301)) (node (lf 105014032031887) (lf 12080627764) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001260109995) (lf 8560036922513145774088) (lf 138001260109995) (lf 138001260109995)) (lf 2056395)) (node (node (lf 13624270987) (lf 3178861) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999397) (lf 1004392886252634124) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 7231952416195958210572) (lf 15503843527) (lf 15503843527)) (lf 16443547813)) (node (node (lf 88520417992845) (lf 12214255651) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228259855) (lf 122606687879206) (lf 4228259855) (lf 4228259855)) (node (lf 130306960629957) (lf 828752502127525924) (lf 130306960629957) (lf 130306960629957)) (lf 15906480301)) (node (node (lf 12282159251) (lf 10201579544) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319124) (lf 116011227922480) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134704470204565) (lf 8707800041680603316260) (lf 134704470204565) (lf 134704470204565)) (lf 2056315))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 1351843) (lf 7822320309438543102010) (lf 1351843) (lf 1351843)) (node (lf 8523341883) (lf 7674701293364533772296) (lf 8523341883) (lf 8523341883)) (lf 1040479)) (node (node (lf 112711552835717) (lf 3375481) (lf 112711552835717) (lf 112711552835717)) (node (lf 128105521160329) (lf 1044951121422778380) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 855771899660582926) (lf 114912455614661) (lf 114912455614661)) (lf 16577781927)) (node (node (lf 1543675923) (lf 13825064995) (lf 1543675923) (lf 1543675923)) (node (lf 1369121227708629008) (lf 130856850292846) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 113813078204559) (lf 104464342564912) (lf 113813078204559) (lf 113813078204559)) (lf 1958097)) (node (node (lf 84122774184073) (lf 113260301500446) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 950367285460631602) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827033) (lf 8707718977986822127654) (lf 1827033) (lf 1827033)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1597573) (lf 1597573)) (node (lf 7969822190145161560200) (lf 112161460944936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825655861) (lf 630578717843881992) (lf 3825655861) (lf 3825655861)) (node (lf 6510288921) (lf 8707908131370195288106) (lf 6510288921) (lf 6510288921))) (node (node (lf 110510650499207) (lf 3457357) (lf 110510650499207) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 950336496316022792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505183301) (lf 828750301762093068) (lf 55530505183301) (lf 55530505183301)) (lf 1990887)) (node (node (lf 113809185431691) (lf 13087408144) (lf 113809185431691) (lf 113809185431691)) (node (lf 3020251173) (lf 1004407180038225934) (lf 3020251173) (lf 3020251173)) (node (lf 5167996939) (lf 8781505941087655018510) (lf 5167996939) (lf 5167996939)) (lf 7315742763)) (node (node (lf 99516071190675) (lf 6862945479326081286160) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 1004407181648838694) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 1062963872007028816) (lf 14027448525) (lf 14027448525)) (lf 16443662549))) (node (node (node (lf 2483134469) (lf 3359007) (lf 2483134469) (lf 2483134469)) (node (lf 1279072873453092876) (lf 113261241024556) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1531963) (lf 1098966279136378888) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 1062963868517138480) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 1004417075240370184) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 6789167508031340363788) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315693605)) (node (node (lf 26939175854089) (lf 11543085091) (lf 26939175854089) (lf 26939175854089)) (node (lf 129753983303844) (lf 950357387842568212) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928551661581) (lf 6789203541226405904404) (lf 59928551661581) (lf 59928551661581)) (lf 1639370194860736556)) (node (node (lf 3691192343) (lf 86871619387416) (lf 3691192343) (lf 3691192343)) (node (lf 101716973740197) (lf 950373881993625642) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 1071946878650023972) (lf 1728659) (lf 1728659)) (lf 135805928259766))) (node (node (node (lf 1105927) (lf 3457321) (lf 1105927) (lf 1105927)) (node (lf 8191210140627843072142) (lf 112162400469046) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004372998013082) (lf 7674611221371986198536) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1810525)) (node (node (lf 5167489035) (lf 3309933) (lf 5167489035) (lf 5167489035)) (node (lf 57727649128457) (lf 1004396184787566604) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 7231979437793722482700) (lf 1646665) (lf 1646665)) (lf 7449944167)) (node (node (lf 114909770817679) (lf 12482723875) (lf 114909770817679) (lf 114909770817679)) (node (lf 7449436199) (lf 14966587440) (lf 7449436199) (lf 7449436199)) (node (lf 8117504253868195217548) (lf 1098968479770247204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999)) (node (node (lf 6715326495144419672198) (lf 7527028273677414498334) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 114354779979824) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 828753594659766310) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056435))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 1351717) (lf 13422559304) (lf 1351717) (lf 1351717)) (node (lf 69823216672799) (lf 7674728314962298044424) (lf 69823216672799) (lf 69823216672799)) (lf 12986944728738600517712)) (node (node (lf 918828891648401546) (lf 3473785) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8560118005452542083208) (lf 1098994316951322636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 1071944681774759950) (lf 128107132035269) (lf 128107132035269)) (lf 7047274569)) (node (node (lf 10134659219) (lf 14227767331) (lf 10134659219) (lf 10134659219)) (node (lf 92487031319406406334308386) (lf 116009482977316) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8191291231262545068174) (lf 129753110380592) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1908945)) (node (node (lf 101715094462601) (lf 94569274638376) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 1004407182856798264) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728711) (lf 828755793683021866) (lf 1728711) (lf 1728711)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1597575) (lf 3358995) (lf 1597575) (lf 1597575)) (node (lf 221195) (lf 11275321384) (lf 221195) (lf 221195)) (node (lf 3825639465) (lf 6272532570977943535624) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 936849882931986480) (lf 14564368585) (lf 14564368585))) (node (node (lf 84122371432581) (lf 3391829) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811120682653817520134) (lf 122606285029384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412128261) (lf 1044923083876270092) (lf 46734412128261) (lf 46734412128261)) (lf 1925315)) (node (node (lf 113810124955787) (lf 10201096216) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941055082509) (lf 1044957718626762766) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 738678309751390228) (lf 15772262603) (lf 15772262603)) (lf 16846266603)) (node (node (lf 117108257235077) (lf 6862963493724590800912) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187621) (lf 1044957720237375526) (lf 3557187621) (lf 3557187621)) (node (lf 14027448465) (lf 7010510435711887654948) (lf 14027448465) (lf 14027448465)) (lf 16443416757))) (node (node (node (lf 4630814725) (lf 3490079) (lf 4630814725) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 6863008549512073887796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3959840795) (lf 6789140484234552836104) (lf 3959840795) (lf 3959840795)) (node (lf 2056413) (lf 7674674294856513683506) (lf 2056413) (lf 2056413))) (node (node (lf 2885787659) (lf 3539297) (lf 2885787659) (lf 2885787659)) (node (lf 57727649128487) (lf 950337596096102412) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 9002776796880513089548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906709733)) (node (node (lf 44531361882121) (lf 819754099167117364) (lf 44531361882121) (lf 44531361882121)) (node (lf 129753983254668) (lf 936830091924209684) (lf 129753983254668) (lf 129753983254668)) (node (lf 100344827939107644646129676) (lf 8560117993903508357140) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906726061)) (node (node (lf 3691241495) (lf 98966247473176) (lf 3691241495) (lf 3691241495)) (node (lf 134702322573477) (lf 1071972721200316458) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 7010591500505180471332) (lf 64327135043605) (lf 64327135043605)) (lf 7852597305))) (node (node (node (lf 1543626759) (lf 3178801) (lf 1543626759) (lf 1543626759)) (node (lf 10805821592) (lf 12214845494) (lf 10805821592) (lf 10805821592)) (node (lf 483373) (lf 855758700152225800) (lf 483373) (lf 483373)) (lf 6241820749)) (node (node (lf 5167751181) (lf 3359091) (lf 5167751181) (lf 5167751181)) (node (lf 101716168335525) (lf 1004400582834143244) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120437257) (lf 8560226075896518934540) (lf 44535120437257) (lf 44535120437257)) (lf 6912794663)) (node (node (lf 114909770817673) (lf 13422362659) (lf 114909770817673) (lf 114909770817673)) (node (lf 4228177935) (lf 116011631378500) (lf 4228177935) (lf 4228177935)) (node (lf 8707854109071898083468) (lf 936839992696242214) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040943823)) (node (node (lf 31337759301641) (lf 94568603549726) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508531) (lf 129756532932656) (lf 65424767508531) (lf 65424767508531)) (node (lf 729111) (lf 7010564480006927826982) (lf 729111) (lf 729111)) (lf 16846250171))) (node (node (node (lf 40133852209157) (lf 3277117) (lf 40133852209157) (lf 40133852209157)) (node (lf 88255274378863047984037892) (lf 13690994764) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819316918) (lf 8781587002582412951560) (lf 12819316918) (lf 12819316918)) (lf 1585320401457315920)) (node (node (lf 1140973579) (lf 3219847) (lf 1140973579) (lf 1140973579)) (node (lf 90068884532266470469812234) (lf 950349690858405902) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595131529) (lf 8707610878401625505806) (lf 128106595131529) (lf 128106595131529)) (lf 7047028777)) (node (node (lf 12013756563) (lf 786467) (lf 12013756563) (lf 12013756563)) (node (lf 100617462112403) (lf 1044951123033391140) (lf 100617462112403) (lf 100617462112403)) (node (lf 1712209) (lf 855781796473192498) (lf 1712209) (lf 1712209)) (lf 8255332403)) (node (node (lf 101715094446217) (lf 100066832859176) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841255) (lf 1098994319904112696) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 1044928579018031146) (lf 2023647) (lf 2023647)) (lf 3227907))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 119309428072601) (lf 102265856147496) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653869361651925158) (lf 1062972120760156228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002143725928598) (lf 8560145027595900534826) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 79790579942186610048679940) (lf 3293509) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517145063557) (lf 14227865684) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 7674485122781442850828) (lf 565315) (lf 565315)) (lf 106994141370981130044981282)) (node (node (lf 5301739535) (lf 3441023) (lf 5301739535) (lf 5301739535)) (node (lf 1053936882281627786) (lf 116008006582286) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560226109437932765320) (lf 936826793187737614) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638241481)) (node (node (lf 1677893637) (lf 1335422) (lf 1677893637) (lf 1677893637)) (node (lf 133603213631667) (lf 1071979317867429924) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523123217) (lf 1044936279357980728) (lf 44535523123217) (lf 44535523123217)) (lf 9224480056519836713138))) (node (node (node (lf 1597587) (lf 3408153) (lf 1597587) (lf 1597587)) (node (lf 12550660251) (lf 92367433236520) (lf 12550660251) (lf 12550660251)) (node (lf 101717107875993) (lf 765699906710355976) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007709) (lf 1062953972912341040) (lf 1007709) (lf 1007709))) (node (node (lf 92919001391241) (lf 3490135) (lf 92919001391241) (lf 92919001391241)) (node (lf 1035927981128999074) (lf 116007603929096) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125907840344261) (lf 8560027917512914272268) (lf 125907840344261) (lf 125907840344261)) (lf 1876069)) (node (node (lf 927828394321764490) (lf 13087522846) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7315234853) (lf 950349691261059092) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 7674584206371291693076) (lf 1679437) (lf 1679437)) (lf 16040943787)) (node (node (lf 954862087250813074) (lf 7527109330774125920272) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639461) (lf 122606955397162) (lf 3825639461) (lf 3825639461)) (node (lf 941365585509941392) (lf 8707628904894762926116) (lf 941365585509941392) (lf 941365585509941392)) (lf 974951))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 88521357615247) (lf 113261777895476) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911211163) (lf 6789149491433807593480) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 8560226100085774745656) (lf 1728715) (lf 1728715))) (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (node (lf 26940786647049) (lf 116009215295500) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 1044912086343614476) (lf 13893181639) (lf 13893181639)) (lf 15906676933)) (node (node (lf 10035389090457605750796) (lf 918841538447507508) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4228259879) (lf 1071972719723921428) (lf 4228259879) (lf 4228259879)) (node (lf 121510062301381) (lf 765702107344224292) (lf 121510062301381) (lf 121510062301381)) (lf 15906676909)) (node (node (lf 10268893319) (lf 113259898847256) (lf 10268893319) (lf 10268893319)) (node (lf 134702322458773) (lf 122607492284464) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 9002839860469435924516) (lf 119311307415701) (lf 119311307415701)) (lf 13872483031964266987576))) (node (node (node (lf 13355786375) (lf 3195187) (lf 13355786375) (lf 13355786375)) (node (lf 319523) (lf 116560715481146) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 7674647250169005228040) (lf 34638576148511) (lf 34638576148511)) (lf 1810637)) (node (node (lf 95117487743109) (lf 3309941) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716168319113) (lf 1004410478438940684) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527523827993837576) (lf 765699907113009166) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16577847527)) (node (node (lf 936836693155233928) (lf 13691543628) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3288702993) (lf 127558315409512) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 936842191719497770) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040960209)) (node (node (lf 10330573028832560988168) (lf 837756400565698590) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104703966975552176150) (lf 134155384815664) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974871) (lf 7231979452087373643814) (lf 974871) (lf 974871)) (lf 2007261)))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 1138821) (lf 1138821)) (node (lf 7969822190145161576596) (lf 837761896110571560) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653868811560468630) (lf 5239505895649074839560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 8707746001783609655338) (lf 5973385241) (lf 5973385241))) (node (node (lf 79791760605869320014209028) (lf 3424585) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6641602578041397330052) (lf 954876377143345230) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 738678309214519308) (lf 1663171) (lf 1663171)) (lf 1876163)) (node (node (lf 43432789794823) (lf 9663963152) (lf 43432789794823) (lf 43432789794823)) (node (lf 26941055131685) (lf 950360685974847502) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 8781478919489890746382) (lf 1663051) (lf 1663051)) (lf 1049465172316979368)) (node (node (lf 5704425477) (lf 6198817656675055681552) (lf 5704425477) (lf 5704425477)) (node (lf 8929043885775664726162) (lf 122606686961702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 1062953976402378814) (lf 53331750395921) (lf 53331750395921)) (lf 7852433461))) (node (node (node (lf 2483101701) (lf 3375389) (lf 2483101701) (lf 2483101701)) (node (lf 221205) (lf 7527109346167288709164) (lf 221205) (lf 221205)) (node (lf 101717040857240) (lf 855771899257929736) (lf 101717040857240) (lf 101717040857240)) (node (lf 1007691) (lf 1044942872669356080) (lf 1007691) (lf 1007691))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 936823494854443016) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 7010510422517748121612) (lf 125908377247941) (lf 125908377247941)) (lf 7047258149)) (node (node (lf 9346855575561) (lf 13087604776) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739125901) (lf 1004396185324437524) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 7010510426915794632724) (lf 44535388872717) (lf 44535388872717)) (lf 1941613)) (node (node (lf 1237015) (lf 116557896908816) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 1004407181917274154) (lf 3557072917) (lf 3557072917)) (node (lf 1745107) (lf 936838887815643172) (lf 1745107) (lf 1745107)) (lf 8523800631))) (node (node (node (lf 13221666949) (lf 3227943) (lf 13221666949) (lf 13221666949)) (node (lf 8191075032088930599054) (lf 102266795671606) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 855786745484361882) (lf 765686706665242632) (lf 855786745484361882) (lf 855786745484361882)) (lf 1663131)) (node (node (lf 11476885643) (lf 3195245) (lf 11476885643) (lf 11476885643)) (node (lf 57727112224777) (lf 950350790235832332) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 7674674273965792755724) (lf 13893165191) (lf 13893165191)) (lf 15369543845)) (node (node (lf 114908697059469) (lf 12215148598) (lf 114908697059469) (lf 114908697059469)) (node (lf 7449600049) (lf 116009886548010) (lf 7449600049) (lf 7449600049)) (node (lf 121509793800333) (lf 936838893184614436) (lf 121509793800333) (lf 121509793800333)) (lf 15906676941)) (node (node (lf 10671546503) (lf 954846690329395224) (lf 10671546503) (lf 10671546503)) (node (lf 9002839869819446395028) (lf 122608297689136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 8707908128071660404772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833459))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 1368227) (lf 112163608428616) (lf 1368227) (lf 1368227)) (node (lf 69823216705567) (lf 8560145008904202862600) (lf 69823216705567) (lf 69823216705567)) (lf 778271)) (node (node (lf 774698310208405636) (lf 3408249) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 828755251310133384) (lf 1062965519932293132) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147973) (lf 882793497424855054) (lf 128106595147973) (lf 128106595147973)) (lf 15503777959)) (node (node (lf 3422724115) (lf 13825761358) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 1004393987374891044) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 107762877497392) (lf 131405532717199) (lf 131405532717199)) (lf 1941737)) (node (node (lf 101715094462613) (lf 116558836432926) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957911) (lf 950373882530496562) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777863) (lf 8781505954281794551846) (lf 1777863) (lf 1777863)) (lf 14093884496544902398014)))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 1138823) (lf 1138823)) (node (lf 1269787) (lf 113260972589096) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 7674476113383164837896) (lf 31339772715033) (lf 31339772715033)) (node (lf 729161) (lf 9003074050948594499626) (lf 729161) (lf 729161))) (node (node (lf 92919001325703) (lf 3359055) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 1004379691844468744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336097181701) (lf 855771899526365196) (lf 42336097181701) (lf 42336097181701)) (lf 1892547)) (node (node (lf 87420906365063) (lf 810737553325326360) (lf 87420906365063) (lf 87420906365063)) (node (lf 3020251149) (lf 1004410478573158414) (lf 3020251149) (lf 3020251149)) (node (lf 7181295691) (lf 8781695092272004923406) (lf 7181295691) (lf 7181295691)) (lf 8255299691)) (node (node (lf 117108257235091) (lf 92368640737296) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639475) (lf 1004410480183771174) (lf 3825639475) (lf 3825639475)) (node (lf 114912858316945) (lf 1062977066146562152) (lf 114912858316945) (lf 114912858316945)) (lf 16443662517))) (node (node (node (lf 4630618117) (lf 3408159) (lf 4630618117) (lf 4630618117)) (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 4228341811) (lf 6125057697579801018376) (lf 4228341811) (lf 4228341811)) (node (lf 1827037) (lf 1071971067906097200) (lf 1827037) (lf 1827037))) (node (node (lf 7379454317793767399558) (lf 3473761) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112241189) (lf 1044957718224109576) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 7674611223571009454092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852564549)) (node (node (lf 44531361898505) (lf 11544059948) (lf 44531361898505) (lf 44531361898505)) (node (lf 1062944631225090188) (lf 950360686377500692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 7674647256766074994708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1639370194458083372)) (node (node (lf 2080563219) (lf 6862945483724127797272) (lf 2080563219) (lf 2080563219)) (node (lf 101716973740181) (lf 1004417077522071594) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 6789203550022498926628) (lf 1744981) (lf 1744981)) (lf 7986913385))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1006706695) (lf 1006706695)) (node (lf 8191210140077751713934) (lf 113261912113206) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126002723126591642) (lf 8560054936911655288840) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6510321749)) (node (node (lf 1140957189) (lf 3342701) (lf 1140957189) (lf 1140957189)) (node (lf 57728185999369) (lf 116007872364556) (lf 57728185999369) (lf 57728185999369)) (node (lf 40136939708425) (lf 7674701295563557027852) (lf 40136939708425) (lf 40136939708425)) (lf 7047274535)) (node (node (lf 88520417976457) (lf 12483584058) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228210703) (lf 122607895838776) (lf 4228210703) (lf 4228210703)) (node (lf 8707800064226900869260) (lf 801732003874881574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735147)) (node (node (lf 1253401) (lf 7600815249972386922526) (lf 1253401) (lf 1253401)) (node (lf 34638441930803) (lf 122609505796144) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002017000365523092) (lf 855775192826642470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056427))) (node (node (node (lf 40133315338247) (lf 3391803) (lf 40133315338247) (lf 40133315338247)) (node (lf 29140078370853) (lf 13422805064) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 8707745983091911983112) (lf 8523341855) (lf 8523341855)) (lf 12986944728738600517712)) (node (node (lf 918828891447050372) (lf 3506553) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1044936279962468488) (lf 1099000914021089292) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455598217) (lf 1098966279539032078) (lf 114912455598217) (lf 114912455598217)) (lf 7047274537)) (node (node (lf 10403094675) (lf 14228414548) (lf 10403094675) (lf 10403094675)) (node (lf 92487031301390908245950482) (lf 122606552743972) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297806) (lf 130852622024752) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 130857723298000)) (node (node (lf 88520954912905) (lf 98967321215016) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505339063) (lf 936849883133509688) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023635) (lf 855777391849898026) (lf 2023635) (lf 2023635)) (lf 3162371)))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 483355) (lf 918826689403387944) (lf 483355) (lf 483355)) (node (lf 3825639449) (lf 639585917098639368) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 1044936275599491120) (lf 14564368537) (lf 14564368537))) (node (node (lf 92918464454789) (lf 3424597) (lf 92918464454789) (lf 92918464454789)) (node (lf 100616656707719) (lf 1004392885984198664) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 1062937482385784844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925283)) (node (node (lf 113810124955783) (lf 13087473688) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288702989) (lf 1062972117136277518) (lf 3288702989) (lf 3288702989)) (node (lf 13758980235) (lf 828750302298963988) (lf 13758980235) (lf 13758980235)) (lf 15906726091)) (node (node (lf 117110136316053) (lf 94567664025616) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187605) (lf 1062972118746890278) (lf 3557187605) (lf 3557187605)) (node (lf 14027432137) (lf 8560036937906308562980) (lf 14027432137) (lf 14027432137)) (lf 1103514964915290292))) (node (node (node (lf 9463472261) (lf 3522847) (lf 9463472261) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 100067638165556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8254873651) (lf 7674584199774221926408) (lf 8254873651) (lf 8254873651)) (node (lf 1810587) (lf 9002839868166017318962) (lf 1810587) (lf 1810587))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 31338833174537) (lf 1004380791624548364) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 801717702841729036) (lf 1630279) (lf 1630279)) (lf 16443580645)) (node (node (lf 44533509398541) (lf 12080021539) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288686631) (lf 950373880517230612) (lf 3288686631) (lf 3288686631)) (node (lf 100344827939109294114897932) (lf 9002839851673342902292) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906726093)) (node (node (lf 3691175943) (lf 100065759117336) (lf 3691175943) (lf 3691175943)) (node (lf 134702322573461) (lf 1071979318270083114) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 7674674287159932289060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852466233))) (node (node (node (lf 4764852231) (lf 3211569) (lf 4764852231) (lf 4764852231)) (node (lf 10805821584) (lf 927841587252805686) (lf 10805821584) (lf 10805821584)) (node (lf 434221) (lf 882780298319101960) (lf 434221) (lf 434221)) (lf 761941)) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92919941079177) (lf 950360685840629772) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 8707800028486463782924) (lf 57729259970569) (lf 57729259970569)) (lf 16040927463)) (node (node (lf 720655664502898824) (lf 13423108168) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7449600039) (lf 122608701145156) (lf 7449600039) (lf 7449600039)) (node (lf 1695823) (lf 1044926383753330726) (lf 1695823) (lf 1695823)) (lf 16040911055)) (node (node (lf 31337759285257) (lf 98966650126366) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307680295) (lf 129757338239024) (lf 34638307680295) (lf 34638307680295)) (node (lf 680007) (lf 7010591501604692099110) (lf 680007) (lf 680007)) (lf 2056437))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 22541666230281) (lf 22541666230281)) (node (lf 88255274414894044026257412) (lf 13691240524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015844192414) (lf 9002947931467330224136) (lf 105015844192414) (lf 105015844192414)) (lf 876645)) (node (node (lf 1140973575) (lf 3416479) (lf 1140973575) (lf 1140973575)) (node (lf 102815948431499) (lf 1004392886386851854) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035209) (lf 8560054940210190172174) (lf 128107132035209) (lf 128107132035209)) (lf 13282128667113555558440)) (node (node (lf 7748434236364146507923) (lf 1335392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945179827) (lf 1044957720103157796) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523156041) (lf 936846589766008882) (lf 44535523156041) (lf 44535523156041)) (lf 111830139851395719213236274)) (node (node (lf 119307280490633) (lf 7527091329569755938856) (lf 119307280490633) (lf 119307280490633)) (node (lf 100617327796375) (lf 1044957721847988286) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826967) (lf 1062942977795948586) (lf 1826967) (lf 1826967)) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 119309428007049) (lf 7527109343968265453608) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 1098992666072997968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 8707718980185845383210) (lf 6510288981) (lf 6510288981))) (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229469349) (lf 14228111444) (lf 125906229469349) (lf 125906229469349)) (node (lf 614467) (lf 666609713886167052) (lf 614467) (lf 614467)) (lf 1892581)) (node (node (lf 2080497675) (lf 3473791) (lf 2080497675) (lf 2080497675)) (node (lf 8633913990596238000266) (lf 122605076348942) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262138234951729288) (lf 7010591488410552565774) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638241449)) (node (node (lf 3556974613) (lf 1032259) (lf 3556974613) (lf 3556974613)) (node (lf 133602945163411) (lf 950352991003951142) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412305) (lf 1062950677867495480) (lf 53331750412305) (lf 53331750412305)) (lf 2007157))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550627475) (lf 98967589650476) (lf 12550627475) (lf 12550627475)) (node (lf 101716973658265) (lf 87970057420808) (lf 101716973658265) (lf 101716973658265)) (node (lf 761883) (lf 1071961172301299760) (lf 761883) (lf 761883))) (node (node (lf 110511187435657) (lf 3359067) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035920284480454790) (lf 122604673695752) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713432342661) (lf 8707601870102859120652) (lf 112713432342661) (lf 112713432342661)) (lf 7315726437)) (node (node (lf 927828394321764486) (lf 11274616867) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7315234829) (lf 950350790772703252) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710789) (lf 8781388850795878055956) (lf 59928551710789) (lf 59928551710789)) (lf 16846250155)) (node (node (lf 7822230218758660702340) (lf 109960827043856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639445) (lf 950357389318963242) (lf 3825639445) (lf 3825639445)) (node (lf 1728595) (lf 828752495148138532) (lf 1728595) (lf 1728595)) (lf 974903))) (node (node (node (lf 11074117765) (lf 3326245) (lf 11074117765) (lf 11074117765)) (node (lf 105014166282395) (lf 116560312827956) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001528610987) (lf 7010510420318724866056) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 8781587032269226901566) (lf 2056403) (lf 2056403))) (node (node (lf 10403045515) (lf 3211625) (lf 10403045515) (lf 10403045515)) (node (lf 57727649128485) (lf 122606285062156) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 1062926485121531916) (lf 15503794375) (lf 15503794375)) (lf 15906676901)) (node (node (lf 10035389090457605734408) (lf 98966986031156) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288653839) (lf 1098994317488193556) (lf 3288653839) (lf 3288653839)) (node (lf 130306155323589) (lf 90170691289124) (lf 130306155323589) (lf 130306155323589)) (lf 1941709)) (node (node (lf 12282175639) (lf 116558433779736) (lf 12282175639) (lf 12282175639)) (node (lf 828761849185206420) (lf 116010825220144) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704738771093) (lf 8707718976887310499876) (lf 134704738771093) (lf 134704738771093)) (lf 1693418338057388088))) (node (node (node (lf 10134610055) (lf 3227955) (lf 10134610055) (lf 10134610055)) (node (lf 352291) (lf 12483035194) (lf 352291) (lf 352291)) (node (lf 69823216705591) (lf 7674674271766769500168) (lf 69823216705591) (lf 69823216705591)) (lf 794719)) (node (node (lf 112709673787525) (lf 3342709) (lf 112709673787525) (lf 112709673787525)) (node (lf 128105521160357) (lf 950373879980359692) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 87970460073998) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040911047)) (node (node (lf 936836693155217544) (lf 13690830915) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3288670225) (lf 129756533358700) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644899552838074382) (lf 1062942981286101034) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1958121)) (node (node (lf 10330573028832560971784) (lf 109961766567966) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407757334) (lf 950360688390766642) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038938879508502) (lf 7674701309857208188966) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1941725)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 7969822186296669536392) (lf 837761898123837480) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515577) (lf 720652915320127496) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 8560226092389193351210) (lf 6510288969) (lf 6510288969))) (node (node (lf 84122371432583) (lf 3457353) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113757855906) (lf 116009886015530) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 765699906978791436) (lf 1613893) (lf 1613893)) (lf 1876131)) (node (node (lf 5301854223) (lf 10939924496) (lf 5301854223) (lf 5301854223)) (node (lf 3288703019) (lf 1004403881503293454) (lf 3288703019) (lf 3288703019)) (node (lf 5302231115) (lf 7674701296663068655630) (lf 5302231115) (lf 5302231115)) (lf 1925227)) (node (node (lf 5704687637) (lf 86871082516496) (lf 5704687637) (lf 5704687637)) (node (lf 8929061900174174208146) (lf 1004400584578973734) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750363153) (lf 936856485370658884) (lf 53331750363153) (lf 53331750363153)) (lf 64328208916533))) (node (node (node (lf 4630585349) (lf 3391773) (lf 4630585349) (lf 4630585349)) (node (lf 172045) (lf 109962706092076) (lf 172045) (lf 172045)) (node (lf 101717040758936) (lf 936836692550746120) (lf 101717040758936) (lf 101717040758936)) (node (lf 614427) (lf 1062957271447273520) (lf 614427) (lf 614427))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 950373879711924232) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 7674593209172499939340) (lf 117111747289221) (lf 117111747289221)) (lf 7852630117)) (node (node (lf 26939175854093) (lf 810742501865848876) (lf 26939175854093) (lf 26939175854093)) (node (lf 130303739076749) (lf 116008409235476) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625501773) (lf 936830091722620948) (lf 59929625501773) (lf 59929625501773)) (lf 1639370194860933164)) (node (node (lf 1677910035) (lf 9664462864) (lf 1677910035) (lf 1677910035)) (node (lf 7852171301) (lf 950367284923760682) (lf 7852171301) (lf 7852171301)) (node (lf 1728707) (lf 1044925280483147812) (lf 1728707) (lf 1728707)) (lf 16577880247))) (node (node (node (lf 13221798021) (lf 3326247) (lf 13221798021) (lf 13221798021)) (node (lf 8191210140627843104918) (lf 837769594705231926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126004372998078634) (lf 7010528434717234380808) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2056347)) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 31339370061833) (lf 1004393985764278284) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503777927) (lf 8707691942095406694412) (lf 15503777927) (lf 15503777927)) (lf 9003074085041038983332)) (node (node (lf 88520417992841) (lf 12214362166) (lf 88520417992841) (lf 88520417992841)) (node (lf 7449485327) (lf 122606956314666) (lf 7449485327) (lf 7449485327)) (node (lf 130305886822541) (lf 1044925284241702948) (lf 130305886822541) (lf 130305886822541)) (lf 15906676909)) (node (node (lf 12282224791) (lf 6862945487022662680606) (lf 12282224791) (lf 12282224791)) (node (lf 1098977826827436180) (lf 116011630624816) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8117540287063797563540) (lf 765703199339659302) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523833451))) (node (node (node (lf 13356032135) (lf 3506487) (lf 13356032135) (lf 13356032135)) (node (lf 1400995) (lf 113263120072776) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 8707718961494147710984) (lf 4228309023) (lf 4228309023)) (lf 1827023)) (node (node (lf 918813498284261508) (lf 3424633) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1044936279962468516) (lf 1071972719187050508) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 110514274869385) (lf 936836692953399310) (lf 110514274869385) (lf 110514274869385)) (lf 9076870068535266164902)) (node (node (lf 3422740499) (lf 13825065027) (lf 3422740499) (lf 3422740499)) (node (lf 32439284441139) (lf 950352990869733412) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 114359947362352) (lf 131405532684431) (lf 131405532684431)) (lf 15906709713)) (node (node (lf 88520954929289) (lf 10603986974) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802102669491) (lf 1044957721042681906) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023641) (lf 9002866883166711824422) (lf 2023641) (lf 2023641)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 1204359) (lf 1204359)) (node (lf 253979) (lf 116559507521576) (lf 253979) (lf 253979)) (node (lf 3825655849) (lf 8707493781512778776584) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 855781789896425520) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187370119) (lf 3457359) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368103) (lf 1004380791356112904) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 882793497290637324) (lf 55531042054213) (lf 55531042054213)) (lf 1892515)) (node (node (lf 113809185431687) (lf 10200834072) (lf 113809185431687) (lf 113809185431687)) (node (lf 7315234859) (lf 1004417075643023374) (lf 7315234859) (lf 7315234859)) (node (lf 5302214667) (lf 8781713106670514438158) (lf 5302214667) (lf 5302214667)) (lf 7449960523)) (node (node (lf 117110136283283) (lf 756683908678221840) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579237) (lf 1004417077253636134) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 747687701318516772) (lf 14027448521) (lf 14027448521)) (lf 16443547861))) (node (node (node (lf 2483200005) (lf 3440927) (lf 2483200005) (lf 2483200005)) (node (lf 34636696838159) (lf 11543511084) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341803) (lf 6272631650169745866760) (lf 4228341803) (lf 4228341803)) (node (lf 1810643) (lf 1062977062656868400) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793767399556) (lf 3490145) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339370061863) (lf 1062972116733624328) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 8560054939110678544396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852564517)) (node (node (lf 44533509398543) (lf 11543273516) (lf 44533509398543) (lf 44533509398543)) (node (lf 129753983303820) (lf 950363984912433172) (lf 129753983303820) (lf 129753983303820)) (node (lf 100344237589254090412032012) (lf 9002812830075578630164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941739)) (node (node (lf 3691175955) (lf 92369177608216) (lf 3691175955) (lf 3691175955)) (node (lf 134702591025331) (lf 1044951123436044330) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972254741) (lf 7674647265562168016932) (lf 48933972254741) (lf 48933972254741)) (lf 7986913337))) (node (node (node (lf 2617319431) (lf 3244331) (lf 2617319431) (lf 2617319431)) (node (lf 88521357598865) (lf 116560447045686) (lf 88521357598865) (lf 88521357598865)) (node (lf 3959857197) (lf 8707628889501600137224) (lf 3959857197) (lf 3959857197)) (lf 6510321741)) (node (node (lf 3020038157) (lf 3285391) (lf 3020038157) (lf 3020038157)) (node (lf 89464347790445215167578120) (lf 122604942131212) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 57729259986953) (lf 7674728317161321299980) (lf 57729259986953) (lf 57729259986953)) (lf 7449927751)) (node (node (lf 114908697043081) (lf 12482797626) (lf 114908697043081) (lf 114908697043081)) (node (lf 7449600043) (lf 116011228725310) (lf 7449600043) (lf 7449600043)) (node (lf 8707854109071898132620) (lf 828753601639153702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735143)) (node (node (lf 13745439023113) (lf 756691605259616286) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772796967) (lf 127557509644336) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 936839987327270950) (lf 729159) (lf 729159)) (lf 2056379))) (node (node (node (lf 40133852209159) (lf 3178813) (lf 40133852209159) (lf 40133852209159)) (node (lf 88253503491431971867082756) (lf 113263388508236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309471) (lf 8560226073697495678984) (lf 105015911309471) (lf 105015911309471)) (lf 1585320401457348696)) (node (node (lf 918828891648401540) (lf 3539321) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1044936279962452104) (lf 950340894765252622) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906181) (lf 738668407435853838) (lf 128107668906181) (lf 128107668906181)) (lf 7047258185)) (node (node (lf 12013707411) (lf 14227767363) (lf 12013707411) (lf 12013707411)) (node (lf 92487031319405306755432466) (lf 1004403882979688484) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125265038) (lf 134151156957232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8255348851)) (node (node (lf 101715631349909) (lf 7379508369780556333096) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107859607) (lf 1044957721445335096) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 882798990016774186) (lf 1728663) (lf 1728663)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 3293461) (lf 1335435) (lf 1335435)) (node (lf 3959676955) (lf 918826691416653864) (lf 3959676955) (lf 3959676955)) (node (lf 3825541145) (lf 7010402333927667777544) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 1062950674377408560) (lf 14564270233) (lf 14564270233))) (node (node (lf 110510650499205) (lf 3473749) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875314855) (lf 1004393985495842824) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 1098966279404814348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990851)) (node (node (lf 711647915559436422) (lf 10603487262) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7315267629) (lf 1071979316391034894) (lf 7315267629) (lf 7315267629)) (node (lf 15772278987) (lf 1098966279941685268) (lf 15772278987) (lf 15772278987)) (lf 15906726059)) (node (node (lf 117110136283269) (lf 98965710602256) (lf 117110136283269) (lf 117110136283269)) (node (lf 7852171315) (lf 1071979318001647654) (lf 7852171315) (lf 7852171315)) (node (lf 114912724066449) (lf 765702099828031524) (lf 114912724066449) (lf 114912724066449)) (lf 2023543))) (node (node (node (lf 10000343173) (lf 3178789) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777367054) (lf 102266661453876) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8254873643) (lf 8560027915313891016712) (lf 8254873643) (lf 8254873643)) (node (lf 1827019) (lf 8560145035292481929272) (lf 1827019) (lf 1827019))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999399) (lf 950340894631034892) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 828739301008605196) (lf 5302198343) (lf 5302198343)) (lf 15638241477)) (node (node (lf 44533509398537) (lf 12080930868) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228259883) (lf 1044951121959649300) (lf 4228259883) (lf 4228259883)) (node (lf 114912724082885) (lf 7674701299961603538964) (lf 114912724082885) (lf 114912724082885)) (lf 15906726061)) (node (node (lf 84022336846697872777953286) (lf 102264782405656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 1098994318964588586) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 8560118002699601379364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1693418338862825560))) (node (node (node (lf 9597689991) (lf 3244337) (lf 9597689991) (lf 9597689991)) (node (lf 88521290481808) (lf 109963645616186) (lf 88521290481808) (lf 88521290481808)) (node (lf 173726729928748) (lf 936823494652854280) (lf 173726729928748) (lf 173726729928748)) (lf 761933)) (node (node (lf 95117487743115) (lf 3178869) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447402149) (lf 1004403881369075724) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 8707908114877520871436) (lf 57729796874249) (lf 57729796874249)) (lf 16577798375)) (node (node (lf 7674566190327676371080) (lf 13422362691) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7449403407) (lf 114359947386960) (lf 7449403407) (lf 7449403407)) (node (lf 100949364644900102929465414) (lf 93469226172458) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 131407344877774)) (node (node (lf 10330428896601853558792) (lf 6863008537417445982238) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93694038668630720082395158) (lf 130856044576816) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974931) (lf 7674674288259443916838) (lf 974931) (lf 974931)) (lf 2056429))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517413531813) (lf 116562057658446) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819316894) (lf 720654015100207116) (lf 12819316894) (lf 12819316894)) (lf 942181)) (node (node (lf 43431850270727) (lf 3359103) (lf 43431850270727) (lf 43431850270727)) (node (lf 129205167038635) (lf 1004393985898496014) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906121) (lf 8707628892800135020558) (lf 128107668906121) (lf 128107668906121)) (lf 15638257865)) (node (node (lf 1220629) (lf 786499) (lf 1220629) (lf 1220629)) (node (lf 102816485367955) (lf 1062965521542905892) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412365) (lf 1098976176351641650) (lf 53331750412365) (lf 53331750412365)) (lf 16577896691)) (node (node (lf 119309428007061) (lf 7600878305864728363048) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642742935) (lf 1062972120357503038) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 1098971775351783466) (lf 2023623) (lf 2023623)) (lf 3285391))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6789122479188201341064) (lf 7600896320263237877800) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076626847213796245654) (lf 1062977070374420584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 7674728333653995716650) (lf 5973385289) (lf 5973385289))) (node (node (lf 79791760605869319544422404) (lf 3375433) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 99517413499013) (lf 1032288) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 8707529812508821061644) (lf 1614019) (lf 1614019)) (lf 1925349)) (node (node (lf 43432789794827) (lf 3506559) (lf 43432789794827) (lf 43432789794827)) (node (lf 1053944578863022218) (lf 950357387439915022) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443769480) (lf 7674674275065304383502) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 128108474212521)) (node (node (lf 5704458261) (lf 1597566) (lf 5704458261) (lf 5704458261)) (node (lf 133603213598867) (lf 1004396186532397094) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 936853186835775550) (lf 53331750395977) (lf 53331750395977)) (lf 7852679253))) (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (node (lf 12550627467) (lf 100067101294636) (lf 12550627467) (lf 12550627467)) (node (lf 833265998702641304) (lf 801728703729385480) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1007699) (lf 1098982770468175920) (lf 1007699) (lf 1007699))) (node (node (lf 110512261177481) (lf 3391835) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486322021408760414342) (lf 1004403881100640264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 747674507178983436) (lf 125908377215173) (lf 125908377215173)) (lf 7852597349)) (node (node (lf 927828394254614662) (lf 11275624488) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 95119232770189) (lf 1004393986301149204) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 9002749779680795328532) (lf 42336231399437) (lf 42336231399437)) (lf 15772246187)) (node (node (lf 954862087049461892) (lf 112159850332176) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7852204085) (lf 950360687853895722) (lf 7852204085) (lf 7852204085)) (node (lf 696403) (lf 855774093315014692) (lf 696403) (lf 696403)) (lf 8523800691))) (node (node (node (lf 13221601413) (lf 3162407) (lf 13221601413) (lf 13221601413)) (node (lf 105014166282383) (lf 12080382004) (lf 105014166282383) (lf 105014166282383)) (node (lf 102816351084699) (lf 7674593206973476683784) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 8560226106682844512324) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 31338833158153) (lf 950349690724188172) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 1098955282677366796) (lf 13490512007) (lf 13490512007)) (lf 16443547845)) (node (node (lf 79724190736521) (lf 98966986276916) (lf 79724190736521) (lf 79724190736521)) (node (lf 7449485351) (lf 122606553661476) (lf 7449485351) (lf 7449485351)) (node (lf 114912724033677) (lf 801730904363253796) (lf 114912724033677) (lf 114912724033677)) (lf 1941677)) (node (node (lf 10671546515) (lf 10201333784) (lf 10671546515) (lf 10671546515)) (node (lf 1098979476296319140) (lf 122607894986800) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134705007206549) (lf 8707745998485074772004) (lf 134705007206549) (lf 134705007206549)) (lf 1693417238545760312))) (node (node (node (lf 11208351879) (lf 3277107) (lf 11208351879) (lf 11208351879)) (node (lf 417827) (lf 12483280954) (lf 417827) (lf 417827)) (node (lf 4228341791) (lf 8560117987306438590472) (lf 4228341791) (lf 4228341791)) (lf 778319)) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104447385737) (lf 1004417075508805644) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 801728704132038670) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040911015)) (node (node (lf 1204243) (lf 13691805772) (lf 1204243) (lf 1204243)) (node (lf 26941055115281) (lf 129757338665068) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858300559) (lf 101165807632432) (lf 114912858300559) (lf 114912858300559)) (lf 16040927441)) (node (node (lf 88520954929301) (lf 112160789856286) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091763) (lf 1004403883919212594) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777875) (lf 8560145025396877279270) (lf 1777875) (lf 1777875)) (lf 137455329968348)))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1335429) (lf 1335429)) (node (lf 7969822190145161576584) (lf 109962437656616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772813337) (lf 6272523563778688778248) (lf 31339772813337) (lf 31339772813337)) (node (lf 794713) (lf 8707800044979138199594) (lf 794713) (lf 794713))) (node (node (lf 92918464454791) (lf 3391821) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 14160748592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 87970325856268) (lf 46734412161093) (lf 46734412161093)) (lf 1925351)) (node (node (lf 87420906365067) (lf 9664225296) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055131661) (lf 950363984509779982) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181279307) (lf 8560145012202737745934) (lf 7181279307) (lf 7181279307)) (lf 7449976939)) (node (node (lf 83418980840614172431630340) (lf 6715371526736136437776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929061901273685835922) (lf 1004403883113906214) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 1044949473497514064) (lf 114912858317001) (lf 114912858317001)) (lf 13724904574675183108148))) (node (node (node (lf 1409392645) (lf 3440925) (lf 1409392645) (lf 1409392645)) (node (lf 761869) (lf 112161729380396) (lf 761869) (lf 761869)) (node (lf 101716906541208) (lf 1062937482117349384) (lf 101716906541208) (lf 101716906541208)) (node (lf 1007643) (lf 1044949469739221040) (lf 1007643) (lf 1007643))) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 936823495659749384) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377182341) (lf 765688905688498188) (lf 125908377182341) (lf 125908377182341)) (lf 7315693637)) (node (node (lf 44531361898509) (lf 837764099630121004) (lf 44531361898509) (lf 44531361898509)) (node (lf 95119165653132) (lf 122605479002132) (lf 95119165653132) (lf 95119165653132)) (node (lf 59928820162573) (lf 1062930883168043028) (lf 59928820162573) (lf 59928820162573)) (lf 13429720636300764741676)) (node (node (lf 2080579607) (lf 9664708624) (lf 2080579607) (lf 2080579607)) (node (lf 7852171285) (lf 1004410480452206634) (lf 7852171285) (lf 7852171285)) (node (lf 1990867) (lf 1062939679261065252) (lf 1990867) (lf 1990867)) (lf 16577781943))) (node (node (node (lf 7231862348606289805445) (lf 3424553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8191210140627843104910) (lf 109963377180726) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004372998078618) (lf 7231889363602151653384) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 9224371956932425629850)) (node (node (lf 1155085) (lf 3260781) (lf 1155085) (lf 1155085)) (node (lf 57728186064937) (lf 950352989259120652) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 8781478918390379118604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892455)) (node (node (lf 114908697059465) (lf 13087719478) (lf 114908697059465) (lf 114908697059465)) (node (lf 2886000655) (lf 14161281072) (lf 2886000655) (lf 2886000655)) (node (lf 8707854109071898132676) (lf 1062939682751217700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906480301)) (node (node (lf 12282159239) (lf 92369580261406) (lf 12282159239) (lf 12282159239)) (node (lf 1098979476296204436) (lf 122608700391472) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002018649834406036) (lf 7010528451209908797478) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523833403))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466531) (lf 116561655005256) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 8781505937789120135176) (lf 8523341879) (lf 8523341879)) (lf 1826975)) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044928033423917192) (lf 1071979316256817164) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 1044923084010487822) (lf 128106595147913) (lf 128106595147913)) (lf 1908841)) (node (node (lf 82814444134824463330082835) (lf 13826023502) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 92484965266054652776169490) (lf 1004396186398179364) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125297862) (lf 127554087092272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1941713)) (node (node (lf 101715631349911) (lf 10604232734) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 1062965522482430002) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777815) (lf 8781713119864653971494) (lf 1777815) (lf 1777815)) (lf 14093884494345342271550)))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 1335431) (lf 1335431)) (node (lf 221203) (lf 11275075624) (lf 221203) (lf 221203)) (node (lf 3825655833) (lf 720654014831771656) (lf 3825655833) (lf 3825655833)) (node (lf 729113) (lf 855785088431358000) (lf 729113) (lf 729113))) (node (node (lf 110512261111943) (lf 3375445) (lf 110512261111943) (lf 110512261111943)) (node (lf 3691323431) (lf 950340894362599432) (lf 3691323431) (lf 3691323431)) (node (lf 46734143692805) (lf 936836692819181580) (lf 46734143692805) (lf 46734143692805)) (lf 1990891)) (node (node (lf 113810124972175) (lf 10939990040) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288703013) (lf 1044951121556996110) (lf 3288703013) (lf 3288703013)) (node (lf 13893214411) (lf 9003083042754686468110) (lf 13893214411) (lf 13893214411)) (lf 16040960235)) (node (node (lf 99516071190661) (lf 756683910691487760) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 1044951123167608870) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858284177) (lf 6789149506826970382372) (lf 114912858284177) (lf 114912858284177)) (lf 16443547829))) (node (node (node (lf 4630683653) (lf 3473695) (lf 4630683653) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 11543756844) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3959840811) (lf 738665108900970504) (lf 3959840811) (lf 3959840811)) (node (lf 1810635) (lf 1099008059235991600) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 26940786663433) (lf 1071979315988381704) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 8707628891700623392780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 6778560549)) (node (node (lf 26939175837705) (lf 13087637548) (lf 26939175837705) (lf 26939175837705)) (node (lf 1062944631225090188) (lf 950367283447365652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 7674674278363839266836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726093)) (node (node (lf 2080563207) (lf 94568200896536) (lf 2080563207) (lf 2080563207)) (node (lf 99517816152213) (lf 1062965521945559082) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995510293) (lf 9002812838871671652388) (lf 51132995510293) (lf 51132995510293)) (lf 7986815033))) (node (node (node (lf 4764803079) (lf 3457327) (lf 4764803079) (lf 4764803079)) (node (lf 88521290481808) (lf 12214599734) (lf 88521290481808) (lf 88521290481808)) (node (lf 483381) (lf 828737101985349640) (lf 483381) (lf 483381)) (lf 794717)) (node (node (lf 5167521805) (lf 3482023) (lf 5167521805) (lf 5167521805)) (node (lf 89464347826477860678582280) (lf 950357387305697292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729796874309) (lf 8707745985290935238668) (lf 57729796874309) (lf 57729796874309)) (lf 7449927719)) (node (node (lf 114909770817677) (lf 13087752250) (lf 114909770817677) (lf 114909770817677)) (node (lf 7449436175) (lf 122608298491966) (lf 7449436175) (lf 7449436175)) (node (lf 8707854107422429315212) (lf 855775199403425830) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523735119)) (node (node (lf 31337759301653) (lf 756691607272882206) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772796951) (lf 127558314950704) (lf 31339772796951) (lf 31339772796951)) (node (lf 974937) (lf 1044926379994775590) (lf 974937) (lf 974937)) (lf 16846315707))) (node (node (node (lf 40133315338245) (lf 3244349) (lf 40133315338245) (lf 40133315338245)) (node (lf 88255274414894044227608610) (lf 116561923440716) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105015844192414) (lf 8707800026287440527368) (lf 105015844192414) (lf 105015844192414)) (lf 1585320401457348688)) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 1400875) (lf 122606285078542) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 7010510423617259749390) (lf 119310502109321) (lf 119310502109321)) (lf 7047258153)) (node (node (lf 12013723795) (lf 14228676692) (lf 12013723795) (lf 12013723795)) (node (lf 102816619602099) (lf 1004407181514620964) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 828760198708920370) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852679219)) (node (node (lf 119307817394325) (lf 7822230227550390878248) (lf 119307817394325) (lf 119307817394325)) (node (lf 135802102669479) (lf 1071972722139840568) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827015) (lf 936842186350526506) (lf 1827015) (lf 1827015)) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 3293463) (lf 1597579) (lf 1597579)) (node (lf 10671579283) (lf 927833890671411240) (lf 10671579283) (lf 10671579283)) (node (lf 101717107974313) (lf 7674485120582419595272) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311240331416) (lf 936853181466918960) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 92919001325701) (lf 3359063) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875298439) (lf 950352988990685192) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 6272631652368769122316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990819)) (node (node (lf 7600770206283894702214) (lf 10940039198) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 59926672416781) (lf 1098994317085540366) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 6567779561946705330196) (lf 13893197963) (lf 13893197963)) (lf 16846282987)) (node (node (lf 810731505810817156) (lf 100065222246416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 29140480991253) (lf 1099000915765919782) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 7674611236765148987428) (lf 14027432081) (lf 14027432081)) (lf 974963))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 86441664369572064459407374) (lf 109963242962996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124557991190806554) (lf 8707601867903835865096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056415) (lf 7674728341350577111096) (lf 2056415) (lf 2056415))) (node (node (lf 10403029131) (lf 3260771) (lf 10403029131) (lf 10403029131)) (node (lf 57727112241161) (lf 1004384090159480844) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912811079) (lf 882782497342357516) (lf 6912811079) (lf 6912811079)) (lf 15638241445)) (node (node (lf 10035244958226898321416) (lf 12080144436) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288686607) (lf 1062965520469164052) (lf 3288686607) (lf 3288686607)) (node (lf 130305886871749) (lf 9002947938064399990804) (lf 130305886871749) (lf 130305886871749)) (lf 1941733)) (node (node (lf 10268893331) (lf 109961363914776) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025317) (lf 1099000916034355242) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 8707691955289546227748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693418338862825528))) (node (node (node (lf 10134560903) (lf 3326257) (lf 10134560903) (lf 10134560903)) (node (lf 10805772432) (lf 112162668904506) (lf 10805772432) (lf 10805772432)) (node (lf 1564735) (lf 1044909887320358920) (lf 1564735) (lf 1564735)) (lf 14832804045)) (node (node (lf 112709673787531) (lf 3228021) (lf 112709673787531) (lf 112709673787531)) (node (lf 128105521160359) (lf 1004407179904008204) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 9003074034455920082956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638257863)) (node (node (lf 936828446616682632) (lf 13423370312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7449600015) (lf 116012436684880) (lf 7449600015) (lf 7449600015)) (node (lf 100948774286038799349235726) (lf 801734202898137130) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040960233)) (node (node (lf 10330573011789929414664) (lf 100066161770526) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730989123407855654) (lf 130856849883184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974919) (lf 8560118003799113007142) (lf 974919) (lf 974919)) (lf 16846332141))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119098552453) (lf 13825212494) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819284126) (lf 639588116121894924) (lf 12819284126) (lf 12819284126)) (lf 942187)) (node (node (lf 2080514063) (lf 3383707) (lf 2080514063) (lf 2080514063)) (node (lf 837764100167843978) (lf 950352989393338382) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769540) (lf 828740400520232974) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257833)) (node (node (lf 1677893651) (lf 1597536) (lf 1677893651) (lf 1677893651)) (node (lf 133603213615283) (lf 1062972118612672548) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523155985) (lf 882806692772347960) (lf 44535523155985) (lf 44535523155985)) (lf 16443662515)) (node (node (lf 101715631349897) (lf 819747497601056808) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802505322663) (lf 1071972722542493758) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 8707691958588081111082) (lf 1630359) (lf 1630359)) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p33170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99c0b588dd0fea21841ba8373086210cc1e8847918d1238632485549003200447148dd9d9e31ec3dd8c770d5a1c6c61083f1119223743c785b30b7231c424386cb0972148c47047bb84d21b143dd828e95571c3c368872d11031a0c46488f711751c6e1178c65077a1c6c21748098df228fa117c22f1d9e31ec3dc876b18e91ff624384b88f770ca4755422f9dde304c7678c7b07e209a45568ab118ee1ab47688eeb1102121c0268e93066a08bc29184b91d8e16cc30c8ec1076e318c3bb878f11be1fec43b845d086210cc7718c69188e3b6c76982a507fe0ff40368602845f22047498eef182608bc63183b71d8108be4408e93009a12342438ecf18f631dc7688eeb0d5a3bbc609840d07e22abc555836b0eee0f240be88e1119a233c3fd87fd11be21e43c7845d0b661eec21d8439045e12e42de889710122294318850b1dd3198c2aa48e19d9e31ec63b86ad0e65220663884831dde304c0198c770a623b3c63d86ad18ba3b447758881093613442a987b918ea1c2c3708a11056a311a440cecf18f631dc356887f0ff62334399449f8906127c3c7888111aa2382768ceef1da23ba2777c0451dd20c9c7554eed8a4603b2775c3f118ba1afc1448c75059e27ca774cc5d04d20a3c35f8c75059e27c2773c06705493b9647c885a9dc731741348347068a3b8663c8c1f018e399a76dcc5d04d21a3c373830718f2031c1a68c1e9da70a8415180130d1e0c1a767ceab1d9e0c9c60986c904d23b4414883c31d813b4660980491d813b3e3648269051a0a3c1e18ec3808a3b0a755cc5118ba3a6419f8eab00ce307a755cc5118ba09a474c8341054a1b9c63c48d3900a234a461c8f7108d0fc61c88c5d04d20fc44618309051a0a2c362804518ee0c7c60948c387220fc413488c30d8a0a341488329001a012461083af073631ec631877f0b8e0e2a461c3f111853a4e134804d0d960a42461c8c318f60e4462e8269074e0e741d78c6518c6308402482910d1239341f483e71d25230e63b839118ba09a43648291001a009c022804d0092304c6388c2111861c4462883a507363194631877f1d6a0e2c22083e91d273b4463448c398ee1abc29884830d921cbc46687fb10fe127c2d9839b1d46318a425c7fb10951126341880511850fc622483f118c5393e464872f0a4614c47428c7087e30e441c98c6507360e746108c7b07e23aa238dc1f518590fc638d8c69072231745568ab107260e6c6328c2105b20b9421183f107e601246238347068a31e460f81a90b8b17142e486030a061224034856d0dca133a38dcc5d0686311c16c839318c911261c88c5d04d23aac610804902ea112472782930d1239342e383031d26031c6348349183d1126224871b1d9e3192754cc2d03ea10aa38dceab18420e44134871b1c9a1dfc754471b8892171a38cc7190e36193a2e3cc5118ba3a6419e83f918d111267558c2102ea01241c8826908923ad476d838888930a0462e84410892111c17d82fd18d2171c3bf8c7b074e3b4c63245c782ea01241c882691c9a171c76dcc7b074e3194211819e8b8f09a47268c6902ea01245568ab11db63b7c245864f0b8e069a76fc6a1004a0a7c35080250f5e3b760e784089db73174769c2d91da30d0c6234eab9da2314475583271da53b662208ed7868631a276ac01b05f60e32755ceab04d20e4414980451da708b46094ed19da20e946324ed185ee3b3e16c8e989d9b002400582a50d1e0c0a765c71d06053b260b5836e90cf1ff44334ec7890e013436584b49d8b121c02686cb096d20762208e669003200440e4ec398263b061168c209d7f23dc429455980260c0a2a9c5590c6e154a75ec51b0aa93aee00a84c7034a3ae630e8506902722ac4094eb791ce21fa75ac77f07193ace134804d0d960a3a758c8cd1d5f239c4204ead8d6200d413d4eab8d920ebc63d4ea9874e31ea45ec7fb117a1a0a753c72306053a9647f8830824b179441a88ef1141048e091801302493a8e3bf83b90f3531661f3842a989b105420e89ba983b03343274c1998b23064626833f183930661a4833d1831316662c8c1b06a6312a750c5e90bce0314064864e9d3f031c38e83069d3b1b9c38b875c9d3723c4446c8d711193a666238c5d0676314274bc01900121b1c25b4e9585720ab461e44f58cda39ba275c4f509d6180a5e7cbcf179a180a749c26f08820e3434b83009d231c941814e8f88a63a363ec87d70d413a2e3a582531d1308840124e87898a131c15445098da60a62281c5090bd6140a742c4870b921b1c25c4e838e421c7c3274e818c3a083273fc61d041d39f6457889b91f62262417c65b0b7a08c444d88ef105d39ee32b82310ce639e641688fb115d39de28685349ceb147c2bb4e738e12141a738c66d0986145c2c785709cdf130c2ba4e6d8faa1f9a735c5170a9d39a66208c57057a317a733c723060d399641888ff1041398e335821d0f9e08ec730c7eb089b20e445b890684231ebc3504207842217bc103444b889a19342254e5f8e221cb23a5c1c7043e094a39dc73b0e961a8239ec73d0e9a1a8272ec22304990db61b683e09cb7185c20b87c09cb3199430286530ce9395e126821f033d39560dc82389ca719542c585348ce318443384e51817e030c3274e4f8d361a1c02482929c9b05d41c54e4b84c209e2724c04301d9) (ReplayFast.packedGroup 6 0x3b3c4184eef822e15c2775c5ab0cbe173a772c5ab0b9d3b8e25085ca9dc3033c0ad4edb8b56172a76cc8b711693b5e73281e0816b131c30140b38166002405a4ed386ee112a768c377089d31d63348c749d9f23fc4564c758cea22b447f883111fa31d2761c221021e092a63bc60b0b4e31da437c87d10dd3b064568eab91fe23f2754c18d18f13a6633487ab08e21faa747c4730471397623a81cd1cb93a1630886749cbf130c2834e4f915e3962444c4e7113223ec4444c798cb6169c30285bf1cfa396263bc5bf03c2226447d882298eb08e42f187ea98d307141054839916e20e2623c8fb105930863e08c1f916a22dc4794ab183823972557c221049909e601c8278955b197c25085cc93ef030475346eb8dd61ba430143f184d61bac1f849438d2e1a6c0bc838c904f1a6c347806105491fd602180f28b8f23cc45b88268b8b030407544b98d0220f2185c4b906161fd4137822f0b8e31a41fc8829103a250c1838c1f18a20d5c63c86e70b8a0a8a4a1c0670ada0bd415048e58e3a030419583048b8f31742e3833d18a1214e772883e8b8f0c2c62e826f06960d24770430b8fea08bc62e826f061631a41a1834b0692311c63c8c1f0dce3b9c2e2c76505e915b6370856c861710c462e844118a20c2c1a08c7886171fd4632822f18760e8c62e8c5106160b04013883d11ee214c2e287110ec231da2e2cc5d045e30ec628830b04de098417c80bb1d32171c2e240f58196193a078c0f1001603d22acc6e70e46156415448e38e3a0c021ddc26f0775009e1178c3b04c209dc40382750d6231ec0138c7690f3235443c43bb82ea0eec75a48df9082239c466872c91bb031c18148838c9e39442a080f2876b09bc1da877f071521d6455888290c7131428348618086067a42cc4c70049212624185b909391fd662e84b90fea0fa4137884905521b9c63c834118a211041a58c689093019c60f833f18a211041a48c688feb12e41f487f518b920a6137868f0d2e0aa400a838e903b09bc40e47f584de1fd440ec01300360aa4348838e8feb09bc40e82a9002a019c1c78c1f0d2e0cfc3fa481d8d1e1b9c1838c790682314225ccc5d04de311c1a28e99068e0d0c60f8c7918d2031c40e40278d8208bc61d8027007200d40188c711842304c24385c90971201e13086b5075a09da402c70f0e591fd61838c508fe71864301467d809617240d343f180da0a9a1edc04b1d0908be1ed8c510cfa171c631843707b619f42e38c6318a20f44132880707e208bc33f83710fea2182117c3db0fe63144132880707e208bc1968c1301720be442987f58fea142643a845c845f08bc3f9827d07e228f411785090cfa0a6c14e83db0b8e314462e833f183e1fcc13e827f05020fc41348941100a02f44148e8e900b0f6c6288c5d045e142416e8c7518ee1a9413288070556304c05c82f910a61fd442c88c906d2035c39747f7900a23923f9c5090fee21243f98c688cfb14241ed8c5118ba09a433e484987b6314419e8c5c8fef1fdc1ed8c5118c610dc1178285050614241ed8c51100e31741348341067e31e460f86e700ce28a449b8e8f108f089c414c22500491fde40383f114491fce1ed8c5118ba09a41fc867d86820cfc63c85c5983e1b9c2b6c067055114261ed8e9887fb1fcc00343db87fa201c62e83db0182031c609815f183e04b44cd43db87b6311c11782dd07fa09a4181871d07ff1c8c3b943fd845e0fc462e832704fa304c1fe80c707fd0ff662e8327182608bc13e83f107fa0ffe60f815f025a26721fec329045e0f6c62382dd07e20c9c13e850904fe0a041348aad15621dcc03386e70e46399c15483fd0d420e0c1ff4509982631dc2438c710aa614c44a143ff8d3a1f5c0128225089d0ff603386e70552399c3918441088a110c1fe83ff08ea250408e81270d4200940b2856d0f0605ec30185c503ee06a21edc3db045e0a5417987650cfa31721edc26907b610c43fb8723060e08bc16c8c47018e14221edc7f707b6318c11782d9188e142411782d9188e317413480c71db2399a1edc22f05b2311c1ed85088fef317411782d9188e19f61a38c788a1331741a28c1e87b708bc16c8c470a120f6c63483d108fe091c61645098a1208bc1728c7505b2311c3698263100e0aac1f8826906e23b241b7867d0cfe1ddc610800518f601241e182990d920a4c4238329064e1fd463b8e4f1825142611782d9188e317476b822f05560b6462382e518ea218c3fb884904c63174134882907a2108c2848ee3068a0d1c0288475183e31e40638723023a0c0c193825902c920a611782d9188e31741348345068e307c63c80c70e460c0c193827d182608b47548c20900f0c2462e826906360c3418e8c1318a231dc0608eca8ff71c9432747bb91ce233238dc4870973153425c45498c32173a29fc5490a7e193a117cc5d04d208bc184871b051e011418d8c128e3708bc62e86c5063a31da117c22f00923b0a340c8f710c1127e4038828845f3b3c63d87bb18ee1ab438d8c21045e31941f88269155a127c33f86810eee318c1d88e93052231c435f85b9006e31d439688cd0ff621fc24e86f913ee19842e9449f9d9e31ec3dd8c770d5a1c6c610822f18ca0fc413488dd18c60ec4749828b18e216e401b849f0f1e14c446f8c130ff60c9c4668e5f18a1237638d8c2107e2)) (q (ReplayFast.packedGroup 6 0x87c11084cb1f2b039401245bd8b4e16f27a9c7a10f9e3d4a7c9c1850cb631de3c58c769f2301fc0a24f8f8bc61f12435c83511de21ac7af4f8d897a13927a3c65d1e8d3a3e3358e8e9f1709a41e34f7f891e137a7bec04903413dee3318661145e123c5194f65878e3df41e447ff800e22ac3ff4f278cae085477dc66b1df53c3e3cc8f0e9d4f09b47534e558d721a8244fc1af03c122662d586611e4d210605285a102c520c6067815e905b01ec0f1415182a208cc51a882d04b2096c0a8860f0cae19ac33a88b5116e23cc45788fb113222b447f8831126608544f88a370f4221047c586ef0df228b405285a10c3a141c28185f10986131c2628eb3146221f4513889f05920b4c15e82a51865227e30787c10f0a227c512842106ee0f1a44fc7850c3a183c32b8f7f14663b8c2e78a2f03ea15f41d68dba90fb19ac2388e54908328dc3d081510c1e195c3358675116a22dc47988af11f6226445688ff113e08544f886330c6e198c33087e3145e28cc2d3887d1efe28b451280a50b42187442087c50dde141c28184bb091a3acc2f285bd037205f45138421079d210649989f1081a105451381c506ee3a041e381971d660a3c3818502905b28d441689f102a2183c32b866b0cea22c447788251eca26dc45a88b711e622bc47d889910821f547c58a370df21e84516861d192a1f9c3c287c1081a106420a8a25144e1e640e28a33041632762d3817d0b7d32564cd876f0e8a322e51780f101ae162c64b48419336183c0a88931042a19ac21886630cc228bc0788a3301ae162c73d818d08ba21dc47388410fc61f9464e8c9b0b723ab464a8eb3191520b651a860f0cae054433589f10cea22bc45a88b111f622dc477882d11e620947bd8f65136e3e34052861d02a208547c585a10dde141c2ff820902fa08c406781649f1b27c40a88a350c1e195c33586751ef622d445b88f3145a1be47c5c9330faa27c451b87a10f8a1ef42068419082a1e145128a2706ee1f9c1e383c90e7e3df6024828e9ef705444f886330c6e198c3308f7b14663df44db4f8988be3dd27b2c1af083a3d927c3c79d0f4a180c7c2c1c5144d3e0e1038209038a10a27c0c0cf04613df6517860f0cae0854335887d145a3df445688af11fe23ec41888991f023dfc5124f7b8c1e10747bd4f81814a3c6451381c5084239fa78cc66b1e313dfe2d3818d0f1616fa7bec60f0ce93dee3308a330b4e198c5178657042a19ac0d781871eca208c41288fb11de20b444c88b1046216f429586709ef31874052816502c602f40798047008614047bbc5ff041121f6307866b0df2161c2478673115a22c447f88ef1062222c26f84bb0bc212f411b8a3101ee16642b8481790fa205a449c8ff11253dd63ea8ed09ee700ec0754ecb84da3b2a0f2c4751da107760f285d903b93dc62378f5e9edf166c2a94f6d8b4e18240c6878b0cb616fa771c5ab1dc53dae2d58aac9ed31be4309807f097a160c2724c8981ae06346444f678562315a2e5c4a70b953d960f081e302fa06140c38081144a28cc51685498b5619843cc85489e3b182c78e4f0f8b5619847874f63838219bc12a824b041e082c0878f629cd3375c1698e689ec706447984151946e05444f84f5f852e0f92737c59509e921a61b0890510af235c42b41518f4219a43ea8937146a24cc4ec860f04463d7c4db841d1dfe22b445a88b11cde23fc45b88ef089e21a4479882506d61f1437786f9145a3d845138e5d1e9e0e041bb825f029a05440878a250226140c6108025095228ca7b0c1b107c60afc0f14f5f844619bc32b860f126624dc3d086690faa070433a88ad116a23fc45b886911e639bc2278ab108a2094c1b580c71ebe289c1c1838106ee289420c8c210f8a1f0451986f90f0a16ac330861b0b9e172c516864f03ea066425387271dbd3d7e3d08415052e11bc1ef4f5d8e8a3d6e33187e69cdf22d445b88f3115a23fc47e8869044619bc49987a10cd2117c23a87ef144e1d443ab8415052e28c43e283df0df20dac51684530b2a39bc26180c70ade14741814f598b563c3a7abc46b1cc319a473044038c2e100a7aacf330f813d4e30786650cae19d445688ff11fa3d2a7a8c19d032a00927a7c66f039a088c1294f4d8f9e3d2e23487ea9e9319843f34f4781ae08c27a2c5170c9d3d0e06781409e831e543c886a09843183c72c878b1841100e0f085c70f81100620086010805398673082389e7f071430d820a9e7b16ac3cc85ce9cbb19bc72e4f3b8e8a155a79cc37708420f2279bc0f71dc13cd60528e7e9e67226c4754f31813202340124f2f8f161f02439c8fb10e53cb647f88689e5712f4794c8ff113e179274cc62f1d313c9e30d85ce9e4b1e143e04f2391da195447788b10ce93c86482889591ae225278fc7450b3e155278dc2150cd63c6a78ec18703c13c6e32b8675115a23fc4188f1988da395278bc5170add0db63d2841106d93c5630786570ce93c4e33287a50f9e11943f58ec10ce93c4620b83e082db0f7c1f2816d06e93c3e0cd85ce9e1b0ddc1e44f0b8b5e193a784ce5100493c1e2cc85749e0b17840ef4ef98cd21eac77c4f03843e0092780c60d0b1a19ca77fc6571d093bf60c880249df73a140d788b9047220ee43e883a9df311bc3f54ef791de21aa77ac6570c223a140f08ef391623bc647788249d9f) (ReplayFast.packedGroup 6 0x2fce0a8802d146619842d589b7146a3c54456889304b201c430b8933126e2fcc2f081d50362289c7f38a290436115c4778a25019e107c0af8d3702263d427f3c66f04461f547a7864f01ee045c285855f14612fce0a8802d146626dc51a8f1511623bc445388ad0cae1994038861702520aac0f0817d030a20c45128a2d10be289c20f8bf3146e1e843e284d51e51217e3d286171cb61f1435384d51e5216a45e887f78f1e0da43fb885e9ea3043c7a8402d936e28d478a88b11de222bc44d88ad0cae19940388617025205442d381870b7a16fc7b6848d005a1e1c7f381d90f6a3ca42698a2d0e12140a7f3ca25136e061c0a882ab1e3a06c40d68a27083e34dc70c836910ba3abc432827506e636ec1db8e389f1f3bc445386171f1e3c727f2c14d013623da76ec29b1db93f8e06080f29fbb3f743de4831915e223c45688930c321c247798f6b0a0e140c5188a2f09761234286855f0a6a03dc4184fe1809a1b2c1494fdf936e3f6e30b8ef11fb53f762ef84de9fb722c433c4fc19d4a3e6645686789ee315745184f618a1a157278ac6571fa53c1e43e8a369e033b6c772819d09693bd602584b49dab12ec25e8a31022e3b3628b85709d930a1414187fc9d87146c0124ebb898613fa756c757146d3a563a885749d1700f402085cc80c7018c3014e7b8a0e140c77984bb094228c4517850d0afa1d5c2ae4e638392009272bc4131ec123fe30d8ec291f7199477a48f980123aea47bc66f1d1520be2d3882e91df199473d48ed8cde395a473c61d1f81238e3038f9891b71eac7b848d98c1e3c4a46bc46b1cc523563368f069197199478042798d6e09e2463c6651e2920163528804918309b4471455984da156245fc2b71d2922ee00e8ed484cf099c76448b784da3b32455c2611d5908ee335823a8cf3199433c437384ce0dca1b8c26706e10dd6133837486df099c1b742f984ca0be224dc48309351276241849c84ef098413b427b84c209ea2afc6670abd16fe2d385be8b77169c2dd46778cca19da3f5c6690fd508fe335823e846f19ac11b423d8cd608f23f6c6690fd91fa633487e88fe319a43f845658cce15922b1c6670ac51576333855c8ac3199c2b0427584c209d2401c8b710051fe647387f8901b239c406483f91f220fa454c8f91195224646b889090a3235c42845e591de1792427c8ef109d229e47788ec914b23ec452481991f62062447c8fb111d1dee47f877a903f23fc40f416f91fe05ba438c8ff10e121ee43d88c6910b21ec44241bd915606f2407c8ab101d206e46a881a914723dc45143fd91ee0ff23bdc8d90ef5229646d877a8d0722fc34148a391761a0a450c8c10d0518c64548630903f22943184819914e18c22f2c8a10bc9200e45185e4837b207c0de416f903205ba003c803000d1fe63fc80069fb31e847abc7cf043a3d5a7ebc6d30533098c14c4fd5837208e633582389fa71844339c6650ce53f4600d838c9dc7186432f8ee29f9f070412647ef8cd21fba72dc7a51cb5172e33085ca9f5318747d44aaf8cde2aba558c66f156115b6135856c91bb09b446e4ee784d63b9a4fbc26d13ed3a7e1368e9e9d471b247514eb584de3ad2743c26b1d0d3a461368e909ceb19b473a4e6784da399a149c26905250a4613482908963121c25844b7890e12da3c1c5af0f0505ee2d8817a851b09a4146428f84d20a3a145c26905150a9e13582a6855309ac15442ff84da0bfa152c26b05490a8e13582a2854309ac15045d38b56174a2e6c5ab0b9917462d585d08a43122c29044b3890e12ca25ac487096915c63368570899f1224267430784da0c1a180c26d06010c161368304860709b418145738cda15ca2b7c66d0add15d633685748aef19b42bb4c3b845e30ea631c30b18c50e36137838c871f09bc1c7438b84de0e2a1c4c26f071139361378e4c84a319bc128424b8cde092a126c66f0499093e337824e9e9f11d47a748e584da23923a5c66f0e953f360df82089f3316247cc4fcb808202aa129c66f04a53f26395848d019e14c47b78a2e9f8f13143014ef38986165c28346718c2219940f18ef30ce13c8e7428024955b06c41f245cb8b561e542e545cf8f4216ac3328aad0b9e1e145178f230f8131de0c48c769f8b1b743854f178cda130c3014ec38416083c0c98f309d0b19bc761487f8b722f823ddc7bb10fd22d630384e509ce12ec2ef84bd091e1fa45188a2f0ea2164478b48258cca3a1445a88b1116e23bc479882501013bfe3328efe9f57043c08980248103185c20e80810df23eaa33ac6650ce93f0e10a8f189f83168405282091f7f17fc2834fbd882a1e943e04fbb8c2e107404086f903c6171c3e24fb98842066c79f4fb78cd606bc11c4f8d8b023e327dac17d04153ece3e987d10d413ec63d087c49f5f18ec32687e6911723bc4454fad9de6077239ac73f0e693eae7c781e28e6b1cd43504fa98382095405282089f4f1f1447488fd91fe19a447e87ea90cb239c4324fa5983e1f127d1c7cf0cd211943d587ea9f43195c7cfc7cf043611ac63acc750bb2175c7304c8b9916266a0a8c151146d3bbe33784c30b2e3bba7cec4151f371e943e24f998df201fc24784e69e1f186c787415182a23e645144f4b8f9e19a47a54f999ea628d27cbc5790cde24cc49b85870b0228bc5188745022e145c12585710aaa))) (q (q (ReplayFast.packedGroup 6 0x1e64804501181fe08da807c7d514511bd610e86f4a01b01740564837802a067a05ac895106d019603280b4a0173ecc3275009a00e289264ec7851939401e20d81e10bc61f02802c65d188e223c118862d0a69400e2a785530a36400602180ea9fff14643504ff791263aac7fb4ffd9eda1e2c7aa4ffb8e7614642a74ff98f5a0dec3c14ff78aba3fd631587e89fe73a947558e999d3221f27f8c6a11fdf14743ac856e9fdb046407548c584460ddc7a7844f08961f6446e48a9915223122e3ce7b0b8e3b527f5c22304a53fa600d819e97e707245f94fe7818e3a9a7efc02704bd3f6e2f087b903c53e6e2dc87bc9f2f07341298f4f08be28a451b8f518f9e3d363d087ea9e071d5c3f7456b9d0615ac2904ed5882e3e6a756c4c30ae1391e25d84c31c8d39ee0d8841703c5398e25e855e9c9708bc17a4e478f6a28c26c0c041096531ee053870902ca058c2818047187702f407945c3839e398a013c0270af2054451a85c3145e161c2be8a2d1462029c3848ef30a0618645198c3b02ca058c02381150ffa1a1436582ef05ea0aa42068a37083e1e846108a249877009c51a85c3145e161c516857902a2029c38485030afa28c412c8eef022e147c0af804701e5170e51a80270af226dc61d8a2d0b0228c428b8c7b0b861d143318555028e15c42ff8f97146e276469fc4731e4d34b60d78215046d170e32b861102c603dc08b89d9035e170a63dc027146a30ec51685811462145c4db86110af2096432b81170ae215cc2ff8751146e1e8433a88ad1d561fbc22f846904a6088c5144c3b82a228d40138579136e029c3848503091a128451986530c223964457889b180b061c2de4ac19cfa16ea3dbc6570b8719d410a88ad1d4a08da25cc5bd0617226c457867483af3c842ae41d58ca61e2c25c41838ac63c843f6414f8b7a01d644d88af0ce5009e01389b7146a184478a88ad11623aac77880750306077c038814e8307178c0d881af144e276472e8a29146e19947a6414f80ea26dc51a8f1511623bc44568eab1d4a184401381e1082e289c0a78c0513b1053e10a88ef1e6e08da03ac183004e05444db8933126e01d4038808f0136029c0a78155187628d43088f151162222c5168ef1115a19940f18599146212f427287b71e5208b45604075804e05444db8185144a01d40eb81d50362170c6144075936e28d40c18185144a3c54458888b0616076c03a4c63838e009261dc1ab035e27647428f03049530b612888d18496088c23c46718bca134c2de4183830626dc51a86110ce2009c20b8a271e2a22b44588ea51d563bc460289d9035e234403881de980b199472e8a29146e1e847a64183936e28d430886650ce2009c0a881db03ae30b40538a2d082e106c78a8183115a301442e812905560da46b64c0596ba0aac757884b04ea352c17382db1b1e35643db8fd709823ca25f9c37902f52f4636384b49673318c1ca8c3a91a30854477823710bf033c07b815c90a73ccc2dd48318a2e15ba37ac7cf08c63982338ca350dea19c44db8fdb03b91bd6338802702a204a41558d81185a0ba417180a71b1e352c6b68a2d0dea00d472587ff90a60da23dac50d0abd19c60138a350ce21ed44ec8071136e184478a88ad1162224c77881e102ca058c2f080cf01ee045c4778a310fef18b42af47b5936e18440d78fdf03c119c63388a33136e28d433280270252054415581d51b02198478a818500f222b44588a250c32229c20f8a2d10be289a338ca35004e26dc0c38653136e18440a88d810ce622bc458889b1de216fc0f0878b036228942e1c41f144d12e63398e7d0b7d0f2e0e3817a86e71b9c154430b8c2e05f40c38a330cc21e6403c85d30c32123451684e1097a16645184027936e009c51a8f15115a224c2d08a2d0b32167c5188a2f097a1434756855c835b174c76383ce80f305f40c28ee50f32289203acf1511623bc444588af111e22b444986570c2e24d44988f1d03c228cc0be8185030605fc3308a250f3216842cc859f0ba628b45188a2f091a01d425e8e770a1a034426f85330aba1ffc4688804805b1ffc4504027805a26dc30b8151126624dc51a82590cae3c5445688af1162224c755889b11163bc403c840d082e106c5138a25039a0f2c0ef85e10bc606b40138a330b5619843cc8fe714520c2c0a6808f013623dc22f8a370f9e1faa185c30b045e0f1a013c2ab0b7e1e1c3dc84e5145a029c631802709720dca1e5c9b7146a01e420d8a25082e289c2068f151162222c12c802d0c2e0544499893702fa061c51986610f323b942e985eb0c32123451684e109ce12f476a87b914623b1c63d81170ae20f2c047809b0a3e07661bc802480f326dc78a88b11de2222c32b802d0c2e054433881dd0bc206c40be8185030e289c5128a33083e1e6433085d318ca123405384e1145900b603889b70c2e04a40a882ab146a096433286571e2a22b44588893111600b4519866117e6076420d8a250f3201e451b87a10f6a28b459c85eb0b861fdc26a84d3097a391c5188765022e15d23fbcf29106216a45e88c050d661fda59cca2d081a3b6c24688311daa3b1c780870505e920c679484df0f7230123dac6190e1239ea03cc9b7083607640ed8151115a01c430b812905562ce44188d2d0ba634fc51683690f6a01e442e8f291d5e3b5413a8ec71a45) (ReplayFast.packedGroup 6 0x16044cd8a310a2e0ff42aa8047096e1a1435e86cb02a2028c10382ef02c6108c03382a8820f198c3a2807300ea28b451a8a330ca618140138673115a22bc45888b91126226c4538817116a16ec24683fd146212f4085820700e2041c4cd9013019e1c542ab48b5946a28cc30286530ce622c444588a7115a3aac75286630e8a01cc03a8a2d0cca009c49a89310f0a1e243c58787144a39b45148c65040e01c4782820b0bd228dc3d087cf0fd222d455587b91b0931960138425084227c451387b38df23e72083d01d004d01ce03a8a2d146a28cc3028e59115a22bc45888b91126311c40b810713361634039848f1ef628bc3a28169114e12347bd848f145e1d141fe8a31097a1c542ab80cf2026136c3de87a1146d1c5628581bd8206157a0b4c48d146a194c3c285b91cda28a410d8231019e01de80c87e680e728cc51a86050ca601d45168e59115e226c458888b020e266c2c6888f126a24c42de85bb0f121e1c0b484e709be01dc03984bb097a12fc51881bd145e060406b8e530e271444287802c837b1d1433185910a2e0ff412d85710aaa011c7f64169946628d4302865300ea28b472c88af1136041c4cd858d0b761e2c51287870f12223c013893512621be43dc89f1084a05a451780f101ae14ec6658aab0ed2333a0b4ca33146a18143298075145a396445688af113622c44458107133616342dd878b144a009c37c89f1084a1ecc3dc87870f121e142de85a70e8a198c12d8e6d145205a427084bb097a28c42c8851707fa31942b8855500823fb20b4c21b04661bc47558665004e074c49a893100e613547948169146e23643e7881f037a1fa438a88a087fb1644735410b804e10343e387c10df21e944f88423144d041e5198e59115e226c516802704aa27640a880a31eda28942128219020e15e42c08587146228bc28b87450cc615540a48570820f28cc72c88af11363db451281510556085409488b1111622b47528a2d0ca6181401381d3126a24c471f8107145e123c2de84e709be062c0c085e1098208dc041880b020a0ff2083c2151cb222c444588a7115a224c75286530c0a169c332893512621d142cf86631c82137c2468497092a154c2a780cf0a16145c477881f146216e40c0855d0abe041c08587bd0e26001c3d1879f089139062f084bd046e28c407b8ecc9c7f009c21280a3115e226c4568893145a28cc37782f505060a1425b8e4b145e123c2dd87b91c7e16643b48a3714621d5c7204e4b8dde009c05187450b3e198c2a787731c96142c28b875109aa3dc280ec0a302a1391e76786729917028c10344b987061e0a10cc5eb0bfe083207ec7a5144d01d651a8a330ca6181401381510e1203f403a817d097228bc10b85790b4219cc4cd80f1115e035c64c889b0b7e3db43dc8a25084a324210bcc7b191501d63848027015218743298605040e082421285ff144a141c7b6857900e903f60a88709004e02a430e8a351466194c3028935126240a480e817d03ea12e4517902f1336035c2c588ef0ce6085c10c821b115a22bc449889b200a3db4246849908ba140c28288770b2a391c3fc80fd146140be38485a10a060bd4025902b8d961ff225cc709004e02a432986050b36140c24684b8a03b009c054901d1d0140a630e85ff0382141c2d0825aa03b009c20684250846289451387a5184140466c78d590566352a804c601041d400e44a88b29fbf07041074fc98bc2157a78ac57d1ec118562fd85ff1f0e1852782c027038a070451389d9192b118c10e8fd4936f092c4ec46158a0a1bbc3de4079891a1e1476d4027804e266c51a8c95146601e42c690290c3228b203ccc951466198451a89b70c22009c4cd8fdf02a23c5445688b11d56222c77880790c2a28b403e8e7b03be077451385e10bc606bc206841b09c213944ec8a25146e12343dc8e5d0f3230c45148d1d1db600f43e785ed1f9202b230ac079136e009c4cd8a351e2a22c477888a7115e325451986610c22186430a8a2f2012364a30ac6190cc21d142cd8f6b0942400a03cc9b7004e266c51a8f1511623bc444588ad1d563a9464a8a330cc218447ef815102fa061403c8a250bda18643cc8a2d0ba601f42468e7b0c2a13845138c310bbe107c7828041146e28a405687cf1f93407476e4f05936e009c4cd8fdf1cba40426c9c0d72009325651a8fdf004e266c64a85790b1a16146458a2d14621d143318e710a2e15542a780bd094a03aa64ac9b7030e169c32b8611004e266c78a88af1162226c4458ef10b7e16f48168a27192a28b403e8f0503b932564db8a37091a009c78a88b11de23f7c0a88709205607743dc8d8f192a166c6c980f11f923262815c1510e1226dc013899b1e2a22bc32b86651fbe01c4815850313b216542cd8e5d146228bc514850d04361f3c40c413f80e204fa808c9d9035e0854808502d8362105c78e502b9e2a22b47528611035e085411b812b11dd40a6013899b02a215e42c6858b0b0a28b45178a310e12128475d4f058f723c12813c7450b36153c812c6490fcd22262478659111216f27aacf550b7d408e3c285bea043011c25a501f8b2a3ab280ec45f0fd5406e44584e09e0b139c27285b91e093f6e3c285ba8c2b18543c285d3091a139c7ed84e0a03319242ab5017853a1ebc3765015808202b2809c103028140262468edb0f0a)) (q (ReplayFast.packedGroup 6 0x4146828831706220c846575051a0a232841898d9ca0a30c3418d8c9ea09f1a443cd504d998e0c4c6fe504b80924126364829293bb278c239846913b9278e236846108de278a4e5c60f1395411e3a383309daf06bc76b8fb6a08b012c3fe50438c4619d2820c7ef1d8219ca4e5c6090c2e272a81fc6590b7d40f636f86dd0c0540ee32985be9afb223c29b4d479a8e35f281cc78b205123f647e86729a8f0e746a350378d8a0cb414950298ca63d526bed0291af940d63c586591ea940ce24785bca0631f0460f8672a0530e646a84d47875a351a80ec32b1d95403e31286231cc13ffe17e86a090df21bc484436d88ca0db27f9cc7d182e04dc6724fdd8986165428348ef8c1e23ba7cbc0a90846071473f4f87830a23ea518c18514613e063a283fc91fb23f44564e7d9cfa3db203dc41d00f607727bec66303531d142a741a3835200340d14f7b8b16035c4774f07830e23ea766c6e105513a6600580ac9c83061420d88fa9aff01140754a37818e009251ac41b184128c620781e0905b10744164a2f9fe622b2516c5910ae528a6245864e944f3b6472c4a258ca619ca4eccea5115a232a4dbc44d0fdd266e36d86bb0d4124de39380cd060524d610e893388ce08ea498c9031d3122861118f7490fb0ddc7ba83c9078e05cc7be4875808a0a4a3d1c7a10f811e7e3d08f4a8e0f1c0438386a08ef71b0438ac7170d411c36450887509351bd644288448c2b085443e45dd842a08e22e7c1b90de9124e2dd84919e661ef210bc40d1d9903f640188f280e73f2411b4027917a21da003c02700e6186c51a8933126e001c33081510c1e085c51686571ef605f40c9819901fa124410780710146024c4cd80250b1a19d445c88170926173c47781410426085407b89b68b9f033c06b8a2f0e8a146c2ab4493946a195c013807302a2183c003861b01fa124410780a3133619d4458888b115e085c516858d1ef605f42468d93145e12ac7c34491946a195c013860f038a070451389d9042a19d44568ea51e0d03f651a865702a2183c248878501f91246013807302a2108c5138f7b0332085c51a860f0cc2186c76d90130cae19d44568eab146e3e8c7368a288893195c30780d0842f28d403981510c1e001c32b85cf0cea22c445382170f0a172430a4217946a195c013807302a2183c00385cf0cea22bc0be86610c363b8c76d8a2f042e12342bc85a11b26266a0b7ce790ce903f607e80d191e63b6433a400780e628d40138933126e3c3c33081511ef606640f981f51fba28b472087910f2a172414980070b1a161c4cd8a2f0e8a3e02003c02700e63c3c7bd81991c821e5414987910f0a054451a86571fba28b430686751162229c457888f188e22b475581f503e605f4512893512621c5451780071336364c06b849111de18a4316862f0a6e28dc3d087e90f821ef41c9877b1555001e44588a71d4a009c49a8933126224dc12a82f513b21bbc37f82151afe1f1c3de86a10462124424983930bc6177c2ee87a30f3e1c34068823702de13942248053000d1c5601380731e1e3dec0cc8e410f2a0a4c2e48791146a195c7ee8a2d0c1a19d4456889303ea07cc0be81510cc216ac49989370e8a0ff451884bd1f02266c12d87150cde155c06780eb11de394410d900e9f03167c17a854f0dfe3ffa720ca350cae3f74516860d0cea22bc623802700e63dec0cc817d0cc2186c76d90131c8215e42c685810b0e266c5188a2f04aa145c4ec8555042a3e02720c02700e6186c3308edb1fba3dec0fa81f30332054472084b51d8e1af417a4e41804e01cc7bd81991fba186c3308edb091a054451a8657145a183433a88b1111622b47558ea503ea079c0f981931e1e12ac1498e4104b63e5c80e86ef09be12f451887650ee220c280ec66f004e01cc7878f7b0332186c3308edb09560a4c7ee901303ea079c0f981510b5624cc49b82f10dd640667d987e69f2f19bc51a8a2d0c1a009c039861b0b5624cc49b84bb09be1bbc17886eb00da133c01282a9044204647cb4e41804e09542cf82f513b21bbc10a84df09763902809c7451fdb1cfc25a4fdd804e3dec0fa81f300e606640a88f0f0c36172c384829305e93dee51a865702a2009c0398f0f144a198430d85ab0b9a3b9436387850c1e19d445888a7111603f42e78f87041a08642fd8f7a9f0f28b4246815100e6198451a802700e2028c04f899b096a16343a284e1097612f451885910a2e15542b88f85817a03aa2e7c07302a2173c0134f7b838a3e1c5138e3f88221f022e7cf0f144a02a471f8a3500e6183c33080270c36173c51b4f71914e1f02782c5fd0a0d3b36038820e8c2b03f4013861b0b5602a430a8e7e81fb009c206842301fa1f02735c4c30add392e04981c3041138fe013840d08223e147404d858c5614da6bfc8a711163f72300c5ed0c020822667c04709653196300820a9467192c2aa48b5808e1b1c25b430b897a3d820b4c6530c0a161c247814e821704540124107861616fa03ac4b70d861552039c07302fa01d45168a351466194c3028e59115e311c44d85bd0b7e123c5178f7b0e8a05a2039c075145a28d451986530c0a009c0398107145e161c2478673115e22c444d88a7111616ec3c58a2518ca081c03884e70df21ee44f8809f096635fa083c07300ea28b451a80270e8a198c08385790b1a) (q (ReplayFast.packedGroup 6 0x43ac13e863f0bf619bc31985e90fce0efc1e18991131d2656337847e9317085432b82308a5b09f4875852d13162646336866f04b2096c052815915ce285c5098581141d262e2968ad121d609f418483910c8218fc337833513222bcc4ca8997076e114c56c898b086e1ddc4e68a0d08ba21dc432900f06e1265e2fd85e9041a43c24cac52d15e62b4413e8289050e190431f86330bd20ec41de845315b22afc7728437141216e43a787fd15c526465498ad10c8218fc2fd85e9077e0ee41e1820d15ba114c56c8abf03b610dc4d9498f841a09624c5cad10c8218fc229899115b114b613e86410c7e0cb45d9852d1316263c2298bc3132310dc505498b865a14b45d990eb04fa262c4c7866d0c8218fc2298bc3086e43f4503899102ae039c5e9857d1409263e31f863321fd262e29690eb0cda19bc58288d78292048a296d0eb04fa19b488089d70a5a262c4ca8997131e1e8446b89d31322055c0738149140a2c542be8a0693a7190431f910693a3048c58a4997932a403c4c549958cda287c4cb815701ce05244ca8a1c931719b433789d31316055c0738149132a27424c7c66d131e27f40ab80e7029227ec4cac57d162914b64eb9101065a43ac13e8289050e19bc31985e9144627544ca815701ce052450d8b1b162a14a4296821516261ff43d08a0113fe11c47ea8833188e08c40be8f3c940319bc4ea8a230c8218fc46b91071415275e8808bb304fa275c5008d331d9f1e8446b4d33843a19b45118a1f0b0a34cc4568ea5086a08ea699ca23144b183c33c4a218c0a2892500c27d0cda190431f86330bd234cc5118a1f141a1614229845106ee0edc1dc845f14023b940dc8ecf144134ce196827d0c8218fc3198d332206282a699c32d04fa0cf433686410c7e34cc2f187ab047a3a944569105140e27f4883c37708a544162eb85850cf134ce882866d140e161431f86330fce1e64504860f0ca634cc31788fca20b190431f863322053b3e3028a251d9e08f24ebcbb3065a09f4320863f0cde18cc4eb89cd2207114c87fc3b90fcd275e337827d13ae1f3c4ea866d13a6161432b8677115a0cf41a090fea2030cfc5d950ff9d561fb287ec66d0cde27340808a06a1f71b9c3ae4bb3a1d609f4336866f04b6055c0738bb3142e284c2be8a10a1f30d145c350f78cde096a87ac3bf0fcd43ce37d887b109943c63378258a1df0f0c3f350ed864e2b52875c27d158a0c9c5a68b5106822da45a8833f06762bdc5a486e71dcd429e336866f214d43a6336866f067a0d245dd8b1d214f031c033812687bf0f7c5fa8bc7058a2dd21efc3df17ae0b245b943df85820b3c5bd43dd87be178c1ee4fc1858a0b2c62b4eb1878e17241e24e3980da019c2b84dbb9d621cba6dacec7096a010417a4d3789e63b1a698cd371a620eac6d94d3787360e646904d33820216147e0823a9a471d5c3f6477f897a16042af439f8efe0e2a1cbc3971a6e36ec1cf8e38875300ec0a390a6872f0e5c69983a91b690e5e1ca83971a45439e3ad84c90add439632f85170b221d04255854ea017198c80550e389f21af402084b6a1c318342c08672a1bf05cc0628024a1bb183433c4aab8d4a2aaa86dc5990ee53fde30684bd0b021d5c33c8ff7115943664df8ee31381435e2ea85e10ce63b3c11c47c38f4a1be43e150d5920a241c44a8ed90aba175433950d38c3602640cc8208a1a30c0418380c10671433e02086bd09f212d285dc327008a03ca620c6610cc61ff2619cc41058a0ae41688c32988342ec16582b3188142ee85d8c36a19b1b241df879aa19700340764da1a1960c3418b8da0a19736b41888df8a1930f3c0ba838ea18f431c18983211b45431e65b831119493716091806e9457002400a81a09333266406b8a2a9b4f369c18b831d1b89369e6d383231c454316362828ea187205c45c50c181ae0512146c6c90519268e06c80d5134542fe022828a9c8f391c11b50bd8e460c0285dc2bf1b2942e67d28674a16f394484380eaa16b010c0d346dd8dba1ec2859c60f0ce942c63848fdca15f195433950ad8fb6193a855c11b02320092854c047214f02f407650a5818203b2851c26b04d20bba850c049009a173284fcfa50ce542763c28c1ea1371284814500f83721e943078471201e28be51786749afb35f445750998c323f724dbcedb136e3b9284bcee51db605d44dbc04b033d185623889b70c2939ce2d08e72a12b1bac154509381ae16240a050918e96072c12988f7211f192c2658570839717fc0e58571211b147c012508b8aea15cc2ff864b04a53dae30c8f6aa113186428350878086011c2e641d78eae12f428681d70fe13eae8378fab1d1341bc128824f03963a22842c09b011e009281bc045206d420e05e8120a1033f84177507f814e058a83ec6fb10f6211283dc7cf11f941e6324854ea0ef3a947e150758b3a140a60fce5b183e3bfa839c1af1e0d41c626581150ae1415e34b879aa053029c82b486f8f4240a21b6cfa310de0db2837c21f038e0932836c653020d41ae2d081648797087c1e55069835e3e1a833c1b11f0d419610f864ea0c706c447d5061807603b282fc57d20bb14342b04ffd8c123ff282dc7d5089d318e0e58c6281fb03f43e24f2b8cce3caa82cc61700fa39ea679c13119e53a7e1978e9f0671415e38490558b42140a829c7470671) (ReplayFast.packedGroup 6 0x2fec554882714192116340825d0c8218fc1d883ef089e43c455d46818d0217e42fd8409080e234c407468184ba18fc2fc85fb0c660ec41df840b100e203a12ec6ab0006274c422825d055a1a0212ec0030d560f7c4558421108a288c3378b4904ba054c82948ab80061aac42289d30cde22ac1568b9d08fe0d2c5c848ab80061aac42289d30d012116155884505460a84370806111562dec1688a9a91570aac16282c3141121161ef82ab07de286c54e8b77058a0b0c4ff46ab8d56203c46f85fb0bf222ac469840713ae09b4337847d05fa0bec218800305560c241c88aa1050e0a241948bc317be2f6c55f82a5107a12041e1884516a12afe1e886930dc20a7c0128bd702ce20141b7886511992a8645583df000527fe5fd89ff1551237e337847f0d5722ac00186410c7e0f7c5e58aa121da2a7422783b70d5522ae0018309072218fc31987470fce2f6c1df83c113a62dcc5978bdf0d6222ac38788de95772d5c54ec66f00562a7255bc6e705452ad61df8b72956706445f94aa780ce0a82240c63f0bf219bc7fc878306fe1202552caa905a22fea550cbcb0c8218fc5d18451086a2a763378a9593c211cc5334a5b94462e2c55282b116e5288e51182ad056e2a6a511ca9d05862daa50fc70f0e5d28761558bcb17e20ad416682cf14122e4250dc6410c7e3b42506c6e110790f7e1ef8a1d14362f1c15782c7141928761ef82ab16e62dd415a82cd16d627fc54d4a1b85560ab416082c3171e27fc5534a0d85560f7c5c589ff1549282e03082a494130a8c15086e100c22aca4ffc06113ab1b8415249d393a60cc44c889d713a1274e336875f1d3a27464e889d316d60b145cc49d385720ab45bd49d196e62f5c1598b8a8d032dac1a38b82810b014c04245cf8f56173a001c6810006033c82948d38cde110423e48c3884a096242dc60d14dd21162fd866f0bd2096412d808d041920fe320863f0bf217ec337844f080e11fa41ec2a500321a823ffc63f0c661f9a355c22d165d1a06340827d0cda190431f85f90bf619bc4e78a1914261aac1df83b908a6113c23f810d0eae101c85389d716391aae13e86810c8218fc31986ab0ffe0ec4229880786521f9a3ffca170c6617a47728a150c0a195c33789cf14320f241bb8a2f13f11aae13e892b0cda284c50c866f139e1a0414482690c8218fc2fc85fb077a0edc229844f0f060bf423f86a1080e04343ab90a70dce2c72351c29f080d1a0613e8a03142e28643378fa1139d14b623e840488c7118c53343558d0e0c1a015c46708d227ba002c0610dce0a92001c0030d460014336866f005604a409889d102461da458e427589ba1bea015c309000600141c889d500561ffc13a40058d46000c296866d0cde0014198832f06aa02f401a81271542019c19d8a9c86ab19b41aa8e9d0d022c0419d8afc8d030cfc87c435597760cfc58e40358cda19bc1aa40058d46000c002832b15de2a4c336866f1d3a2b341a28abb018e1aaa002c6a300062754296830907220ce40608035107a211441f88c30d02234c42d8005156e1ad458e866d0cde0da407f867f820627a2002c0c10cda19bc4eb8005153a0d1454a812302922a62002ce6708621c8c336875d0d9e275c1c886b5000a2bf45cd83490d622e442208b8d100e099c1b88b270cfe1ddc3978b9f0a460f6c5c987690a522e52002c43107220d141a18b1108822c244038299000a0dba403c66f07a211fa35ac66d0cde1aae02e81268d47000c4ea83090722274c35186b506562824505403584c209e413a8277100e00d435586b113fd282e0608391068e0d345058a95163600ec358870f06d209dc094884511a63bb43974a0b8cda19bc09190a7028e2a72504c32b07221a8c184866d0cde0d34504812302520da2504c02b04ea2114469866d16361ac438783690e5e04a44e885230b4613443b88a0916312746336866f025204f44e846b580061ad44e94a098d561b4483e827694031b4437d46b58cda19bc1a08347069a2e1c5808067017a049a351c26106122174757827904ea09dc01580350d461aac35a86b113fe0cac1a08baf16562efc2a685c9208927fe4ff8c0693a7000c296832f068e0d3456690a71575203e33789d308fd000e4ea852d06120e44336866f15aa000c1988ba31402211443d880f17be0d5c58280bd024e019c1a88b8a901f19b4337875f0e2e3a743ae8bd70ec62e2c36786ab0df62f4c1a784dd160a2a941aac1470245000e1aa8ad513aa0c24195839117b61ac413b8843101e20f434080031795281e030802480070e44337847f08fa0f44218844117860dbc001800516a2096c12c812902a6074c0418aa491af19bc23e43558c8218fc22f8355089e0ddc56a866f11ae2816237846d13dd235e33789df0cda19bc2398a5b021a2c1446b8b5086ab0d5456a80c11cce2f7c1ad8b8b214e0d7c58243558a5a0cc45d183550ec22f7a500c2610bee17e42fd85e904f209d44038bcf006a2f8c2a683db165d27fe55a8b411812300c2e490e293fb108410749d393a611f24eac52d13aa2b245b7866f168e096c0a48b73067e2bea4fdc66f13b927562968ac916e627548538afb13ae0d345c149d78cda27324eac66d0cde275457d812302922d1a4eacb6b068a2dca4e6c72321f5264633687230db61d724c7c0c71ccd14b629683270652))))) (q (q (q (ReplayFast.packedGroup 6 0x1e847dd4eaf85360092756c60f0caa1e2c5604e7b88d223f25e9cbd31c2138fe30786751162229c77890069c271b0c8224e0f89862a826ffc7a51c7d2b062c3848f158219ca5bac41b16e906b67728619035936a603082a89b0b3aac7a54d7d8d0e415a699c269078931de3d28411184131963c585be98131bbc2834c07932a1faa601c6c90fcd3006235907a97fb0a6c1794bf58e561e143f34bed835e3d5a5bacb750bc62fb25f8c6231b092fb632c8c7697cf3d343178fb697c73a94755823b0c5e3d325efc6130cb2123c3c5849297b736bc1888dfa97af1e943d08a5897a737fc3dc8e12979f03740718024978f186c0c98fcc97873b2417a48538c12214a5dfc7710ede38d25ddc37d17552ece66385b919092ebe343868f0e152eae0df817a974736a41918e2c973f179c2fa820a973b17b46324b9b838601ba5ccc76b206e0bd25cac26f04d6101a56cc1c515b2083a5c9c5eb1eed2e46263806e971f141c28086bd0ff92e3630e8209041602a42144b0d8c123cba585cb0d1616180a4fec5a70cb22062045c7890f0e0dd4044c8670d050006044800101151efe0e289fc8baf1efc2eb87c697171fbc790905c90a7214c3e34b87838a028c211820e970710946454b7f838602541044b7b8b2e3ab25bac617031240d25b9c5a120fd2dbe3348eab1e522dae3138f4c96af192c1254b4d8cb240ca3e1c4150f85268e32b8a2e9333268c4cc486f8c1e21ba518c1b1146120b630b882c8b8f185c2e3456b8c6e15aa5a0c663204d075630781d49113181c4444b2f85923f02595c6171da9229630b8e7a8b5316a44524b27818242ea450c0c705fd09e623a88a084c3098413c414f8c0a194c0a74b1d8786412a2e5c6190b952c6e2ba8573099642323f9c5ab0fe515762c084bd0ab92c66327856b819215aa448c5ff0bde1c243b485068a77162c29d889114412c56111866f0faa198c3274b138446092a588c2550382083c7428f30961314343bf4b059c1e0c347184ad98bda101a45fc5a115b10ac661982b1117e366c1618c48960311ac3f58afd8bc608e2008c011003e03ac0798afb8b3e2b7a579c2710646431a221c4430c9d2bbe868833095cf1f543274ae38b222b7e243848b1ef92b7632a857d0a1a35f45104891912222ca56cc4870912029430e850095ab121c24586631e750ac66198c5f1b5a0ac46eb4acd84fa0f1a51ac7a114692a86088851f0ae128762ca8eba94133bfc7608fa284af19bc12b49e3842a31d24cbc83b12123c0a4cac6230c5e3bea46bcb5115ee0d345b448c393ae2afc41fc83f061a0c5c5b7483f96e60c445d1471b8e360c5c1918bda8e372dcc18e8b7e82cf011c361871a8007000c003816713ae20fc5b9831106462e8c55f8bda907f000c003816713ae20fc186831d16de2afc5bf483f8006203e18b80068fff26b453c858914e118ce5bb83171795059e337863313c6230c31989e302ce26544cb4167876e1ffc00180070c8218fc2fc85fb08a6203c46b840502ce2b345d547ff8786000c41f88c10ffd20fe2fc863f076e0f0c3c18633050a09a4320866f089e1ffc38e8a09003e1a8441f829d08fd28260018eca93c7000c0038b51158a0c3418e8b4d157e2d9a407c003000e190431f8453101e17e42fd840502ce28245e5463380062a84319828f0d8a000c50e80068c6717a40018eb30c662a841de85cd0762001c3378045007e2b1412c842115aa19bc12c8421081a000c00386410c7e2b7456c845913c6299a56ec66f04b2108400180070c8218fc22c89e314c92b6630487a10bee19bc2f48e591162229c3e286ef0a0a2b6480789f90df2293a56cc9cf0df2279256ac66f15a32a1454189eb201e2952550c003000e2a841478045009200fc4cb8ac596a20c6c5624acd86262b7a564c26f04da114a55fc0c120392aee39486a0956b2d4457b833f1699287631f86330fce0efc50e4aa980c202aa4ffc6410c7e19bc4ff844e943b287418e831716fd1a6613683050d320092552c00f01e52a8636286c90ffd2a6e54d8aa116f60abc5cc4aa1857a0b245b54a9b971e2fd41598b74949b1b241474a23808a431250ec63f0c662f6c3f383231569282618e830d1411286e06082fe941b1afc022828e94132ff44728baa93ff0fbc23f49fb8dc20a8a4f1c47f089d275e4eb8ad5062e2b224ebc32106362dca4e9c6bb0e152656337884504b5264635f82e711bf00fc147425d85c20972455c37708fd21160518258907b038401248278dc20a9a355c7470fcd1a064f5848f13c9059e33781668903118c4f7437b88d6292a1b7c36f178e2dcc1578b8a86df0dbc5b582c1171d0dbe15a82ad16e909763708061054d059e4f189fb14b1000e00182ab0cde1aac0b3825d05460a841bd86e100c211fc552425d84ba0dbc1d881670d56000c337847f0c8218fc227848117220ae41a3833b17f630044c88baa890319bc1a189e313f62e342198a4c86df059c355800305560dbc50e834b06860cf41bd8b8f173a2e1c167899117310dee1a58ab721d10dbe4ca816782ce108442241678d020f4412e8289050e09a4355800305560c241c8866f06f611f440788d308620bec17e845d10ee21940b3829f107a1e4c240416785560a9434986e1004a059c1b78be7059e2fb21bdc2ab0bf217ec50d8405153a0dec5f882cf059a) (ReplayFast.packedGroup 6 0x198c2ce80a71dc612843c885030e023fec38351e18b56167c336851707fa155432784ad01be089488651df9dca174c30c8ec6a3033aac8c051dd950a3f6453151db94e63f6452e51d98ca606243c58e3e9f771b0c3fe446394f629ac5088fbb13810dee1bd846314b1475e8ea89b5083226e28eac41b083a27ca8e9ceab180d47460d7841d14323f6450151cf8afa2a028e6cc4d239726d420b89f89c97186c72585cd095a00928e4c049034d09de3588276a38f0a6c03751c58cc646f286ec0a322f2056c2bc80f721ba2f8c45650438cc21e843ea8b6f11d21f04757c78516d73b6c772804b10db404c3f348038f4221b477b880312062daa479cbbb084a45c40518b8706ee3abc11388ab018e03040ad48cf91d2410c479487990f2233a8e1c1c508f547062e68bd11dc946fe3d784cd053e296c30140d18f423e9c3e2862301a13e9e3d08fa6a2cf198c073874f22cd46f63a28e6ca377029438490a3237318740528b7320d639cc05e885889d700944238e510c9e03240ae42a38b42187405281c5041219848da8bc70b561f548358841017a009442c80670a02141c52d84a10b9213ac7bc82a30fcd2eee0c88bbaa36f1e7430151b58c3a066402750439d563b648214ee19dc2262a610c7a1184146ce052861d038a08240be88c7232f22bc623919689731e4425c51b19d4a46be10a823aa35b03dc5b951ab85362e428d4c26f04da112a63dc74718f545662ce91589e931e647a451a78cc206b28d2c6610f32468e3b78e6c9ebf1e947af87b29167223445951a1814a08240be9197a32e262a8cfc40d0f8944f644588a70c26175c3de840d0bbe44f27afc8e9082a3d7a8cec7490671466e239823aa3333e744748f5f9e5a3d7a8cbc0cf20d5138625e857b09c1465655090e70bfa0a94203840923270ddc23e5191978e00927afc1b908da3d7a8c7c2151e3228ea8c6ca3f13e61ecc51d518b8b322a828c4c9bb13462722435c1b908da21ac78c467197ce3edc4108897106a19c40ef5187808606828c2c65d042a20844118ea5188e08dc11880f7019e05828c1c51b0a2e049a8c0cc0714cd45fe2398a72a2fb16842835073937e41cc537517b940620944de517981460592584c16502b6166407b8b0914f9458620c91609f9b10840e28207173a3f328bbc58714dd423e847829b05261c1417950339db243825e1c0a70e122f0c8144853835e297c7ec8a7a8117196430485a703721e9433586f910a61ecc87680fd11d223ac25f8f2d1d56226c1f08f4d20661f34045517580ba00923d9c6130f6545ce2cf8164a087410c7a64bbb844a2eea03ac0750aa145c604f8197040d45be2a38ccea2db02345e78160a2d7167c2a9468b8d1600928b4c59f02c1459e28b85930aa931a62108c68a2cb107c1525163a10e03b2027c4a91d16421c850804e861715ec1855155915a455473051618df2175a83ac4a1014a41d28afc7a11ff94576475889b1ed9456e2f8864ea2b3039c0b2501ba03622c211ac2350ac5455e05e8164a2ab189433a50318c1e40c28a9c8a70bad44462f09110a2a310a479a47b58afa1ed21bdc47106f5453e51f8419141d022e0b5808aa29b123c8a3514b949e10545075149933a10444cf50d5884a43528a3c6090cb216ea8a2c0a921613f1e3d78fc681df0c9c077514381fe11cc5f1508d812a42327b8c40d1ee14506745820c89631b0c258513f838a108c106513d89c601c4103513b8986165c5c75139838a02a42118e80a26f108c6455135838a295a899c7970f261a82898c6130cb2123c2dd87b909bd124e304849288d71e8423587cf21da3d3448188a7225f0e9c3de512d8e4e1482895c57f1ced44a6746864e87d70fac30151278bbe3d82892c27d085921662448858a247106c20b8a3aa243143453e511f88e62f9a3e3c7510add01e6453888b0f8e01e426f511d8e121dca88dca3d1fb2292288cc7471cd9445e3c2840d0791445628689fca21b443401248ab88a622ac228474d8f2a1d343f34be79d4a3aac5f351138f2a1cfc3f3511191261592887c59709e944362e1829b011e0454885c4cb00dd44267ec8a86a20f029c283446788ce2992882c0451dd9440e1d58dc2a2030aa426486e70aed43fe37382f2a1fb0bac2b682f49eab18247aa50fb8aee1da42b850f1817a43c287cc32708a543c602e811ca0d70294835502b809a40aa318c5e50c6143b63d087cf08d63e9a875c3bd21d3012414850d584fa0f3a864d0c9078d431605e811ca17705d41c642a38f5e1eb439e42a185420a8c03586eaa15f033418350a7898e1fca847c08f05360baa83ec26904da0cba76fc26f07023b7a0d6c799035941ee2f685ef080d417613e8338a0af1b1414850558e3a0c1a7ddc7a1035e3eea757c5ef0bda101c5ca8eaea097131c04b8504a08b06bc201502f8202157a813c05d015536a61768da905e9407636380470ff93f562f4864e951318243098a889f9b2e547984fc18a1a15f43ab90d50fdd3df626385069eef1e1481f4f578c3242c279ec57d215d3cee053902e9e5f01c482a4f038d8a0a4a077c0c101dd04460488162821704440854c078f4211cc6034efb85f61142776c6c905213b562cc85728db30f841f283750db20222498c83512612fb63d08bec9da319b426187f290a71be432c848f10a53b262cc908e9d77)) (q (ReplayFast.packedGroup 6 0x1fbc003834d01b2323a013ce59115e226c62388ad1d56183c4d18a4f08423e8452e8377038a1e8432e895d12b20e443df82070bda05f4202898b0b7e16f422f80d90f0e1e2429588fd0fde11743e68755004d078e22c800683bf06fc0c8820883b318742fe8601032e2e3a0d6c48d02fa16f204dc09b03b226e44e3860f0cae19d4457889b1eda271445888a7115a3aac44981df137a1f5448b891b035a198c335859f0e8a27248c487a103c60dec37786f9136a47844e187730b0212f43a88b5d1e5208d43f7437ba25e1f120f1c9171236148c4df90d91ff61e148eb87c083bf026c4e38fa11391076604d89c903b2271432d8609035a08cc4e3867523123e8445788b1137a226c453837703be26fc1bb87d513921e8430486630b3e1d1473687850b7e16ec3e087bd02fa123420686f9078a153c4da827d0c96146c28c83031155077e304865b138e19d445888a7115e226c4e487a10b3a182433187451cda1e143cb85bf0b761f040be848d081a0f148148553008a039c14741d9813606b44e389c910fa3e844de409b835e076404d846310460dec523409b83b208540ef809b15062a1c32d818708e61e842d38617035e19ac338409b83b206b433181e31dfe22bc44d865703be076430b81af23ba217c04d41df83be06bc5438fd914ca1e840ec8a83030e196c5388617035a198c10a87451cda1e1463d8403112e10747528a17235a08da0efc1d9035a198c77f81df03c7078c5ba8eff115e226c32b8617183e295463dc1870b7d078e793845f06ee112c1368f75044e192c10a81af1dfe22b4752823701ee22bc44d865703b2185c0d686630b3e1d1456f85551cda153c07287850f2e123442385c3096e16ec04891ab23ce107450a41df91623bc40ec8617035e06b48ee91db030e16740ef807103c5076630b81ad0cc607641bd8a47150e106c0c287a1208a47945bac78523790dee0d78eff1c8222b48e98a4883b306bc0d687991dc621f48ed8f7701373c9c1bd86571eca08540d78eff115a3a9411b80f711623bc430b81ad083e214c003859f15be058c0b08071011e026c06f81df02fa11641e4895303b121f63cc91c4904706bc411485f830e408a429c74f01ce4172411c41b1f25118e5418e411489078e0c3865b035e085445688af1d4a311c11b885f046106b60d689c1138e19743078675115a27240f18473236203dc5b989bf0b0e27243d0860f0cba19d44568eab1fee11cc4e191b10fde16641a68d6c83c7271c4e48fa1137a183c3d091890cba19d445888a7115e226c4da81e3138a3db44dc837708c626fc5a686f9158205f488b87c488c7183c32e867513921e844568eab0b4211cc8d887ef01ee04343a884f51385078e4da89c713923e844de87a10c1e197433a88b1114e19840f189bf0b0e1be43e287bd23ae1e148d28e6d0ed6363a0f1c661138e27247d089bd0f42183c32e86751162229c4578c470c32078c21791d713721f043c2839d212e35da0f1c6610f321524736817d0e8e262c06c8006835b185c23181ad1046078c53c8a871506197424781870b7a447c44b41e38c2e06bc32b8eff1e4e39040f188af1162117c44d8ef122363c1c0c385bf205a10345a6878514a221f4520482388c606b430b81af10a629e45388a83014e061c5ba8823113e291c2068bc290a7118c0d681af042a3bfc4568ea5046e03dc78e81e3842a06bc77f88ad1d4a08dc07b88b11de222bc62386171dc2061c8ee41ad8c2e06bc10a8c7b09a206b453c8a871fb229940f18a47083606142398ed683c71f5433081af0f3239b4889876f0e8e078c038809b2026174c0be918503bd078e780816302ca3a8481080f3033a174a0d6c1af1e4e39048398215035e3bfc4568ea5046e03dc33085ab0f3240fc3cc8215035e3bfc4568ea5046e03dc4588ef1115e311c63d86610c2e214c770817d0ba6123475d807103c610340d64ebb8b0e3bfc457888f115a195c0ad8163019e166473b91811f422a0263dc617035e3cdc53c8a8714e23f640538a651d7619843cc8e6d0ede31ea79bc1af1e4e390479b907388e6292279bc215035e3bfc4568ea5046e03dc33085ab0f323cdc81fc7d51cda000c3b7874702c6058404d8fb79ca203ca79bc215035e3bfc4568ea5046e03dc4588ef1115e311c30b91db1dc205f42a44ee1835e077c0388ee09e3b2dcc77f88b11de222bc44d8f2708be06bc720861714d629bc8398a3f030e40fc816840d0f0a21f45274ebb948e106c0c2889f1047197410a882110463a9462382371e6e08c2231c1af1e3a1344231865d1f6e285c75d8a869f6f3c9c412847314313dde8848a649ecb45ec4128fa114313c767db86171eca3c747bb8a1714f229c454185a1083a061c8bf4f7788be185c77f88af1136479c20691cd23aa10745088a1510fa061c7bb51e7835e3c1c88dc47315093d967db86171eca446c53c8a710b4245fc0be818523a31524523517f835e461444f4f658cc21f5420691cd23aa10741bb8799124e444c3f387471ec9446e77f88b1114e3c9c3308617035e3e1c47d817d22fe18642a48ee514921e143d14fb78c2e06bc8e88fb723b6446c8f2817d030e15248ee51e5835e085447d84671dad478e29389fc9f6f06bc20d8f8708ae299278ec1af042a3edc7938835142e2a0c778841d1e39456605391589ff7) (ReplayFast.packedGroup 6 0x5920ecc2170116009c04d81d906f629dc235ce7d1cb10dee04d80270116085c0ec860f0b0e19547568673115e22c462388a7150a1e8416a8a15226e05f44c58473019e437216ac6f908321f120ecc60f148229142c3865502d2123c339817d116244dc453888b13e61be426f81d909cd085e30782170ce2085c04d866101161344013860f0b0e195433988ad11623a9445382d506f608d43ea821517ae026c051861b0c1e119c3c28dff0f822964206820f03563a3a233c66116d50dee0138217115a3a948c742d59162229c30d84d10c1e463416a87851db63b94749804b096a1a247268d4685ab45846ff89f8842f026c30d808b004e183c5c3821714f6290450887a10df21064151c6572171085e32a860f0136022c33081c50c362e1c01382a3042e1e842c38c010ce622bc62390d305aa103420c820b124e24ac501817d11fe1f544c580cf01b2001c88982fb05220cba16ac60f0ce622c4453866109a21f1481886f90f0a280c76d87d5092d085e30786550b0e19cc45888a714321be41bd85df042d0a8e30786550b0e19cc45888a70cc2026c524893d128227cc3d086f90f8a085c20684bb097a23fc8c58a42842f183c2c386550ce622c4445861b00f2085c272408b804e026c0458a7914e22a1c52380a50c3a1e841518a830c12063481a840d082244d410742a381162a1c04d8a71014a009c523897b12fe16ac3308bc7236a0a8c52b81b906da29943ea861d014a16848dc8429041e17ec16a42a38136022c5388661236a172c0138f97052211ac2ec809b1f2e285c10a897b12fe210415180f708ce1804226823e88d7026c0458a71014a172c0138661236a3e5c1488a17178e291c543897b12fe168483588411ef20a8c5e78a6500ce30cc235449388b6001a045c027011608cc04d802709d6124c30e80a50b42208c5b98709216245e405e88e711f2049a411c61d08523e0c10785ff171e012c280449389d6026c30e80a50c1e009c0e28f35041210340be849314f6290453b87a1207113ae307882309d619c63388a7a89d7208c01384ea909f29244d18a3a89d7026c33091b5014a2f1c8dd809b117e168432a8661236a02945e385ab0c3a183c214820f0bf617fc0e185070dde08d433a87d5116213ac45389271f3a252a411d1b30135124e32a809b014a18740e2820902fa183c8cb8674820f19547e0408b8c1e29cc04581071346293a045c7a114d628fc307809b0132028c8a7808b0f4229ac32a860f0cc2186c2494497a22612d2083ca6b092e29bc51f878b0caa183c04d8c21081a081c0be8106892f026c0e287a114d6195430786610c36434c5c3914f09273e8433a8a5d11621f5445387c10f0a444c25a8eda85ab070c275408b94de063481a402781360e44787802705aa25e44be8a7915062a1c24b80a3142e124c52b8471082a022a249c09b0146285c37c808d00e23c3c541897b12fe08cc0e28421092605f40c888891e6215e42bd8a7f0a3e4652249c09b084207147878a830cb2123c54387a10146285c37c84930f0a01c4309823304162e742f5882309ce221c7558f0d0c01208e21081c512f625fc2bc857b14fe2a84401cf3106f22eec2964601950e119c7a88a64892f0b5410a8a870f42026c7878a8314f2009c309849714ae06e42388f5f142e2e0c0be8b4d112e13867528eab16de08fc3f784bb097a03dc3a888d514fd125e16a8a870f42009c53c809b1e1e2a0c247897f0c26134411984210f7e081c2f5817d0322065c5a684b3112e227444d8eab111a23ac24b84e1142e11cc7a58f4d14ca1f2447944e18c261be43e284df09ce12f41668a7f0b3238a224bc97b12fe15e42bd8a7f1542009423981151d2a1fba16ac0270c26026c787849700e2026404680a309c2259c4b18a7714f628443d08fa11346396437c8a5f14a222b44588377108e108475588a7109e3dd43de845f0f0a2f8c3f783c706ba0d3413882d489c3026c78784d1092e026425980a3011a01c430985870caa19cc458888b042a13842478a8513461802270c61309ce13846c686f90b32284a300c6130ce622c44458977150a25cc52a8a150f42300437c8a6309ca211c7c490d6892f184c04d8f0f0c0229ec24b86719346294224bc7a114ee194c4b089650c260714210820708c605f410a8e591f4222b44578a5f1d4a3aac44d83770b7e16f420287890f0e125c22f823917c631d43f781b7036604143e6875500591806309809b1e1e161c32a86731162229c30087b30ce22e0c0be816913462a12338c9a31431180630986550b0e19cc45888a7115e311c456889301363c3c300816902fa081c206842117ae1f1437c8b8313f1180652a8421040e05f44c580cf1611118e2f6900883b301c42ef919f040d009e04d8f0f0cd6009c052861d0f7e07645438a5708e206e45418609014a18743df8a570b42100c50b84251785100e20a88db1e5a200c47484bb18123e720ecc2150c1e195c33a88ad1d4a3c64013809b014a18743df8a590cae183c33a88ad1d4a085478782330b420764239847f17c62d5411c810d03563c5c52942358c1e195c33a88ad1d4a08d44d18c9514cd08d652c8fa11495009e04d8f0f14d629c45378a7312be256c3078fa1134639643d08a5d149e22b43ea8bbb06ee3aac0138099011a3cc44238f7508a6117c17d80c117c6))) (q (q (ReplayFast.packedGroup 6 0x23fc2558695127a249c4b5870b0df210642c08e42836f026c013808b03f6028c30d80710cc63cfc77585cd081a1e1424681b706f6119e3318f1e836f12343098517036e118c37c8a130cae160480d90e088c7184c2eb8e9b09c506de28c85170c7a121c2d584bb097a25ac0db437b813607ec05180750116184c01380e7000e195c33a88b1227a1be4151c45b13e507ee04d802700ea07ec523808b0c2608cc1bd8a830f16118c6ff916114ae0a8c50b4463950601d48ae8a4686f7009c2cf809b00ea07ec523897b12fe022c30984d10cc6186c5e3846314ae06e42088467033212448bc816301be2a1c012847108ae0454532837b14fd12460fd8a5701163d7c50b4467978e186c2cf8f8322f2037c7254463804e026c0fd897b12fe1d142cf80750cc6118c0e290d3178e16ac0ae85550aa618f428d8519004a01a40db4463948e08de073849283f701d40458613004e026c119859f03f645e40b180e701ee001c15182150cae19d44568ea5046e06e422d8a3a86f712f482142a38b3e45e407280df01ce058c56f8663038a2e1c21191370bce17a42f6861b211e2e540d390df02ea049c202851715ce11f2108c0cf02dd07ee01387450b3e01d404586130cc6085432b8675115a22c47528893114e07ec0ae855501ee142c28b82370efe178c52182d5142507ee32b808b0c2619d445888a700ea009c04d80cf01ce05bc003817d08b6081c4f98a49081a1be47d841b7838a186c25586030f5a084203ac08b0c26026c03a81b7014607ec52b8a170f4a1be420a919883f7026c0db8075004e022c04c8f0f09a2198c2cf87450546154c25b879703f50a8e2cf8adf0e8a028c309866301be195c33a88b1114e08d45dd8e6d1e621e1449387c3129506de04d8027036e08547878a830cb601d452b87a50372022c30986630e8a3d7c5438a1708e22e0c42984d502fa001c44b84670b7d06de03a809b004e3c3c04584d10cc608cc2cf8745036e05742a985550a2e146c0938e9703f739b411a41b780ea026c0138bd70e8a022c3098663019e195c11a816f0cea39b40be88b10f0a3dc410340758136009c04584d1046606dc0fd897f12f610840e28f0f0cc6167c03a82a301be17b440141fb813606dc045861309a20dec0134075813201d4245864b0a3607ea1bdc0a301323c3c331859f0e8a2b7c1bd80750aa6192c28d84b70d1a07ee1518f3103f62fca1bdc421019e039c06f816f02fa3f341bc83c5149a0f220dbc09b0842081c0cb819102fa07142318b950f7e17ac787808b0c26134401386630466167c3a28adf06f6033c07380df000e00940db8b9b053605bc5418a87142e196c3d086f9042e119e3c28e6d08071164532416f8cae05bc4c5437b8b3e1084103819702ba01d40db9182842f12442df41b78842118c0e280670812464c56c408b8116009c04d859f15be06dc10b80a50c3a0dec201902916e61c24739917921461294251854111ce17c42fb84c5098e437c80544038c3a02942148f831e6a17fc0df8501094a069a1bdc09b042e187405281b7004e167c3a2808b0cd6077c233897b150e295c541847103721824201837b142d119e5eb809b0c3a029401386630c1e195c11a86751cda22c43c288a70f821ef420686ef1f7e3cd21bdd1b9047310948b84217842e06de045809b004e06dc11c849301ce41aa11cc09b0c3a0714052820902fa1efc0138a47148a183c3298e59115e226c2df85bd0f0a12345a041b7804e167c045809b14e229bc0db913722f205f40678e591cf2262a0dbc08b14de256c04d802714e2167c56f8663036e17b411c82a38f7e31a404c808d0322009428d80df00e906de5078a71011629bc0db823988d628fa0dbc0270116026c5388a730f4229bc329860f12ba25640e287450cc6108410a8e591f4222b445788b114ba3a94755889b114e0ddc73684050f0a117c3de85bf0fde31d411d82390de61bdc0c0818b0ea61f2c0db81050059022e04d861b1e1e009c2cf808b0546029425085010bfe426c8a842a38116085e53881d994e6403c527408b8136186c78781c5170e022c2068f35229d022e04d80270cc6167c3a281c521a6022c3d0861b03b21bbc83a8a710c1e195c7d0867514ba22c43ea88a71e4a119a0ecc09b004e198c2cf8745038a434c30d81d9014a3b8c2508bc70f0a14042a785d70a3623ac42c8c47234225ea0ecc09b004e198c2cf8745038a434c04587a114e2183c151408b8c36260c53980a509422f1c280854f0a362162013c1d914f207640458217004e291c5418f6d112e3aac22d80070e8e2a1c3d0847317be1fbc37787510eae436c53f436d8bea070c784421783b2022c30984d106f6026c10b861b0cc2295c10a81b90f4a2a1c238836d14ca1f5426a88e91d5e37fa26ac61309c1125e264860286f7026c330861b038a434c04584d12382064c3098b8703b2085c78785ab12fe25ec50b8a8708321be48768a650faa444c14884b51db61e4422d80070e8e414c19880dd179e0bf479891bf0d41085e7878a4683b3085c0ec837b092e294463b8a76892f0dec0ec82170116161c32a8ead14aa183c339907711590dee0ec821701161344013860f013619ac5208a451476161c32a85a702d2123c0dc87a50ce605f445688b11e52229c25e918d1486028c645840d0f8a13542cc8c71199e) (ReplayFast.packedGroup 6 0x61c1184f638cba035c8954f5f8cc2193a7acc223038209541264f5583820954589436786ce3e427a2c0ff23353cde0a186769e671234793c78509a93c9606a81448fe311a43ab87cf0fe101de331874f00ed3c7e2a390a898031b24600440184de09ac2004e078f421fba628ce0709b6314278ec65f0942153a78cc425015239fa1b0c36506c13c2e7d686749e0f1e2c20d8f549e0302fc0764efb802e00740904eeb8b5e0e32770c1c104953b7e06481209daf323c0958c2486db06fc1b64b0d8f422c3275dc2210495293652683af220536ce1d68db29d5f0e745e14ea1812a028474dc025108e3bea74bc7591cd53a5610181ef0c0521ae20a886a9d1f117c7a64e8b834e08322edc819112a176c2b24e7d80da0a9273cc1c3012a39fa0f0c1b1082e0782730ce8b2381393607080e900491c36241870c9c971b847734abb8b5a16bc321864515751af635e84b69c8f071430e8fc69ac310cc21b8d6085f31c4417c4e438e92154a71dc3f1054e01ac30148d191a211fa6dbc013001602ba69ac32913210e666db83ab075a0e6469a4db79c760e6c1d78db69c77347c1ce8d269c1f04bc6474dc38026002c0554c9fa18e0c9418a8c9e9b1b42a41d485009aef1af43854d6f8c3a216401280950a01302608b8599181134ee02e90829a67087c125480183860954089824a8f1f05ac2dc8777031e20043c7405780ae021a681c01500360482652c009002a069c47c4ca186621f9c73687d3060d32563778c8b8c1e427a641ce9305221afc2824c77842a183c32b8e4698e3183c3db4b5d95ce050e861814296032c045ae468b84d21a2c1484c65807e30ce35f829087cb17841f24c218b6216ac0d34c0983823a141258163043e3cc2600c3c321d109d635286d304e92d36063830696132d345844bf58c363d62027c619009d2f9e392830497872f0c6db83a31c752f0e1c983991b852e765af8b610c9d2dfe4498eab0ac10d8614b8360910f3aac4498757110e1fa25bac3bf1dd92dce03082db01612dae6d28dbd0572365a5aecd451a920b3c6a64b4d862e0c8c1908cc496132c2418e832519412c266d7831b19492c0658082c50582360a580cd6f0592359a57ec72506012b9e32a858b0ced15862b185610bbe3fd256fc38107d2009413f82ee95b317fc1254125824a1fac48189070bca20e4314823e824b18bc3138125047d08f63f78f210ac908ee11e823b0bc2178c316862f0aca3c843f84a898882399a526cd3b075a3482516cf63043e2c4246ec71d11b928a60d78e40932b195c46c47f78cae19d205ac5850fee22b405a456b8c9615aa499c6052075172611285c889ab181426a492b8c1e2a22303c607169923e630e8b7e911b1c9c857481d87f2110440e882990520c1a444c5ab216d19e630b900683af15ec0eb41cb838e072a312c5190e5108768a188ac83f708747558ea50f9e2c02045c5170faa2b243a285911112022c3f386c703f517560dc888c816b04042c288f90cf2189431085d5047602d481748f98b0a19dc3fb88ac91e71d242cd855491d7131427f48e79d4a3aac3f687ef0c5e2bf246dc8ad0ced233e1c18ede913b320c09b8d028827104c46d488d8f563982444c7d90eb220c23fbc8931d4a040411e823b0bc21fda418c66d0a2e16448ad883089c3183c27048878afa449a43ed123137210444dd485f8c1e233a429c995035e183c3d08be722a9213e20f8bc2892310942484841a28e2fd429948238dc61ec2401c5971c1d1c0e381880281df011407748038dfa1a823e1c7490aaa146485783348e8316b4514473783e60bca37bc9a50b0a29b2338c58d0b0226a2335c1c5084614b2300c4db028117a63a28f6e8bb31d142cd854e8baf16bc3cd45c987022eaa2d4c5a90059163e1378d3289d73c3c4d544e7812a3a02272c5930a2e15ca271c74f0fcd13863298c6489bf154c2aa85c92049135632985ba895b145c2c88554892302a474044638a2e28b20dbc5ab0cda145c2c890e7036d0ff63368f44872f12b42e6408b8cda145c2c890e707fa1d0439b808a86f70d2470c4075843a01d211bc5170b1e39aa0fdc66d21ce022a039c5850caa19cc4568ea5112601ca0dbd0e52251022e3508e8d1e1501ce286810100e501d607f8932804f132446a40118136009c045807503f601c4051801112fe25ec5238a170df2106411b81b703d207e41bd88ff0a36119a0dbca1708321be40db837b950608463c58f6d1e66175a0dbca170df2198c30d8eeb0b9a1e142468463097a29fc28b84668023026c0fd8011036e0842008c01100ea022c01380e7000e116c309884e802300440db809b03f6084604584d1004e0264331859f0e8a119c2a98649096e1b1c3f340118116184c067801102fa05ba008c02701ce001c06f809b038a07ec046809900ea004422d8459127a28f47988847070205ea0dbc09b03f6028c03a808b0c26009c33181b7085208441cb81e906f50e5e04d80270cc6022c309807503f606dc05184290422186c04c820b1dd617340df8eed073e121c2cf84670a2e146c1cb4211892205f410844918132028c073828b028e055406f861b04163bac2e685ff037e0e7c24385410ae20e5e798893d12d616041cb41b7813607ec05180750116184c01381c5036e05f40fc821106f713442cf874508ce2b7c2a985170a36)) (q (ReplayFast.packedGroup 6 0x444e1728c3293eb3abc54f880f16da01145d082cd222630cc4fa51139d5e203c5b690f105ba2e141ea8a3aa1e32a7c4078b6d176a2ec451f90898b5617c42f385050a0e151c8154eaf9742203c5b69037008a09a46328dfb15fe42245d38eaf05b6426e1a28b849d5f203c5b68eed1d5d42264078b6d0c8a18d467c87e6a0e7203c5b68e6920cb16ac2d891c8a02743345de49f5976a01c44078b6d0be2179c7498bad0a0a136c4fa4941901e2db40248bbd12820a3c5d386bf1d2d401e4c88e969fab01047dd480f901e09c48234fc98c8a18d43f34bb98f7e329238ac71517091ae636d86b8976316ac5d848a98b5e16ac454480f901e2e8238ac34717711ae62d785ad0d721c52790c331000d2ec626884db09ba2eb48b78bb09e3f1da45dc4eaf977a3a5e3dc8bb49ce70cbc0034e69845a2ca25a5c1f3169537be2d585b1007a37ba6fdc03b0b5a16c405e91749bdf07cc0d04ddf965a076c5514d278bce3f52657c65f0aa930166028325062a32ba602ccc5062637ea18fc319063e2df25e1c289078d15a633685f10ad2193a08ec0c7023902064538ef101012ece00a801b023929367578bc291531aec3cd4805949a0e941d183a71a4d110e22284428df705d40d046d1976632fa130c6a50da2201445486fa8117198c04540d18c1e03420f0c61703c100e601c82608c17182c6024ac18caa2b026ebc14b1e3d366e0a390f098f7182c63d4d958a3a3a5a424c6b310912dce01f8b7289731f5c25c4c57839e315a2b5c6430ad533e601f909a94470cb45114cef819a44b2571cae3003121061b180068db3178436c46598cb2210203cc61300f1137e33084de81172b8c04542178c12085a5b7c7a116dd14ee32a853a85ab184c16a4ceb81ce46722ecc6630bb131de0538e7289731eb425c4c57812e46aa624c6612225310e790856296d70bb40ff82ee96bb162c5ae4afb8382434c7d54ad580763e124b7c2e516e9250602483bd051521e602381670a9a42247f642b7856e0ad480943978cbe0e5a15dc2bb10f239a416782cd189121e615d8c431ba20b446ef42bb857621e415b82b918cd21e615d8c57057e386a15dc2b5057a0aec62f42c9859221e45b582b5057a36b2164c941200e0b041648dd69283365c6ca82cf1b3521e615682b320c918063008def069a33e2300c347068a3452243c6ad0e5a21e422e411f81ce1d242cf8e430ee6438c0af40d38cb6034c0c5823082030ddc566830280e706e48394019928225bc00c8afb12fe259c307850d0afa3cf44568893021a3f2463b401992820854119896f090e122c00f8019023e25fc488825b00e6183c32b81010b0a33ac676866315aa17643398771019e257c45c8cef102e1802039c97f12ce24443078072a0e704346384941928225fa836c75716fd2896307818720d925de0be85d38cc2174a4a0c923128228944ab49419282253e33087409283183c4b7848b0b5a2c544b38977130e3cf43d088af11363db44a0827920e6253a88fcfc11ae1236e5bf88daa22f22b47a780f716fd442616782c9186d440e45c8817028143b6086919aa1d3035c7b250dd8f9e119447e4d9f9bee0c5c6cf50d984fa0bba861c25503823cd273bc88f1ced390e2cf80e71c85373630d86610b99157e2bd850d097a0c2c6e6855e944b430c4b7897f144a261a85cc59b0e923c72512c9110b0a28944568eab2171430e4bf896f2186195c86350c38afa430a863c9871cf71e843e7860f1cf537361ae834d06ae3732861cafb12cd42e63e787a10eae1fa26d9c1cd1af3097c1284ac18c0a2b0264fcd611af12bce5798c9e97872f0c6d983a717851d063ea8740a16f186c2e647418cde088c3a04f718f423dc26c2c7a11b0931961738c64a163191431f86029f1b18347c6409d813a05920a1c1430ce542be3308edaa13f055c07846c18d821a827dfce7f0c3a3efa84dc2e316e930360968c0ca12f308c21b8c26905f061c417508f8cae41de3e78f4d1d833b048594ecd85d63b3417a50758f5641ce2378106944f289c483506b8496192c7774f07830a196c7835065855e386a7bcc7931ef14116325854ea08740ac177503f8f5a0e0c202421d8c1e08743fb503b8c2e06bc07f87b6a0730d3447350358b0a2dfa701c1c108f20932687c7ab0fdd33ee67d833f0692380a67dcd0f067a33ea817d0a12091408e1238122a03716c483246bd81ca1af27dac61d1f693e063318f809ab7356c1648d40882706c4209501398ae310c1568c389c9302f472450098146096a803cddf058a37427fdc3ef156d3fe63088a30836f197c0db41fd83fa07ac3014023803e008c11487409feb165473544e18d221c2a0c4c18909c123b630c8edb1dca12a44764883808e220a3c7c6af0f1d3f6630d8eda9f830c547e04849806e21227e6c0550da60afc14c4fc1863a35727d8c01301d53eb67c98fad063632361868c8c9f5b3e4c6ae8313191d3e4e18480f08deb08e401242618d6e127437a82609f231864059458398c6180a2b1c4bd0b06158a0c1c75703051fb63e787ec9f13183c2c086210efe224c44a88ad120a19cc3118f4c8c43183c3d0862b0c4223f27c1c7a11eed3de63e88ff89e4b0d8c7924f77a1c21d5c45688931d563fd42ae409b84b2026a7b8d0b31b0a22b263dc65b18f502b601d80ad1edf004c0764f658cb6) (q (ReplayFast.packedGroup 6 0xcd4762888d195d1b06325863b01ca164c08b8551008205721b3c0d506cd1ae645888a7115e226c30684d509b61ef235bd103144116b610682070382096a180c303126e0c04113864e8ab31e2c63c44f187723bb221dc0c7024110e621c822f19da04c46b64439887204d409e8c16887330940998ce48867002441b43d38e92039c2aa4369853a10221a0c18d030a271218fc00b1fd10c664008f22850b0a1452642b982061dfa14cc4c51d290a160fa839884f7003405740b99e62082205bc5b11dd500be210820c805300bc01480b900aa09b42d785ad0be217cc05b871d04f60a6415c881d050a1bb436083ce85731f841e642998e2a00a41a5822d16850a162d785b108820f9c1c7427b8ed602de05b802f019e036e19c8006816f0c6401780b900aa0c7c18480291702237405b402f863618d432280b900aa00bc06d89f106521f9c3c285ab142a08b463c8a1684c709f400340db84fa0c6c003402f805202e402a85f10be600bc06d828501b609ec3b5829881b709ec156880f04f60ad401480db068e2fda06dc31b04f60ae401483b1077e036c1168b3c81b7033c04180db045a2cfa06dc263045a2d0c59b8b31168a1b5c38784830d5e036c3bb8880850b01443b586ec84f700bc35c40db8e1e14c439740b7869a2be2041c6430b5618d48158ec509e21552028c26d0b5e16b438e86c50d4100be11680290172015413683910b5a16c45a1802f01061b8459e82d1152e00fc0308025018e0142041c39101720154017802916860aac1e98a9705a22cf47258051869a2bd2017c2ab04da16bc2d685ab005e2c8c18c82c505862cf454b8e4b0dc2438c57a8b37016e04b435b827b1086204c06d84390e3a3952014c0b900aa0144116802916660a1457a826d019e16bc2d68345164a1b9c041873d06710a661568340850b014405c80551fce033c3b08338834b002c18340838dce3a9c2ac801322c9014631a8051077e02e402a8645010608b43bd88071fcd020e02880830d720b647fd408380a20ec405c80550c8e1914227898f01061b4c35c40838e4609b42d785ad0dce1a8414490bc80a300a41168b3280530c6c0d2840d01720154391826d0b5e16b401486e70d420a1414486c9156e3c3485e4029834a02e402a872304da16bc2d680290d420a1414486bf086627c2014c6b908761b6c36781a5017201540148fe7119100a621980b900aa09b42d685b1050e0bec0128051119201741168a97026e00a41b4885d1096203414c8417010510ee05c843b00a92326116877b868a2bd2369c343068a2c3a219c2b5059e2e5a0d2c40d0172015413680cf034a0f3c19c84330dce1b4c20683c501720154220877a901f08b4591477b8d720d0c38ac22d16691b4e20680b900aa09b41e781a5019e0ce421986e70877263c21d83450d7308b4592443b845a2bd221ccb3f0a622cda0d2c40d01720154391826d078a0f3c85e83770ab2069418d8030834b16bc2d6899a817306943b480b880630bb416489f0805f00c40178b22861f16ac2f885e7061d02e60d2822d0ec202e2187cfbb0962010428340b99676033c18780b905ee0cd459f87110a5e1d9459e86a50e5e232475f81e305f1069611681a4886716bc2d6877a87a70b6c505434185722de20d2c341168501564078b6d0c8a18d402a81a507a60f0c219832d0fcd10ce4078b6d00aa0f4c1de8ba707862ef474b880f16da10e42198ba104d20b7435c87148873203c5b6805507a60f0c7e44433901e2db402a83d3078625021e9c1a500aa2e844078b6d04d2191431a8433176e0c7421c8ba7000e09f414487e707720f4c21d8bb5059e1b4c8448a9f1762283a369cbb5101e2db402282690b5a16ac2d885f10bce01840128bcf015e0384268901d09fe098478f443b8eca1b8455d44398866203c5b680550c8a18d487a44339652069402a880f16da191c32285ab065a288c0b38bad08660ec41df82e305ca114c5de8a9f176a42242dc84db03c629a2219c7e1034a16ac0b38bad101e2db45118b290bea179c5de84390b72271410681a51742203c5b68269086510e65d38bbd0c8a18d43f3880f16da06940ed8a9f065a401a219cdfb05b6426c57f41a597422b3c18d8055101e2db40d283d5850e001a0d2c5ab0b6206940d089f487a72e9c5d28ba10be617d45c28407056a0f544fc41a5959e39a45d08acf0636001c19a8b4b101e2db402a8ba106360ef45d3800704fa191432383b708a62e9454685ab153e0b345018a15087610e450b874f1c2628445d6852713fa393a02ac80f16da16ac2d891c90b6216bc322864700aa114c1c5845107ce0fe45c289f51742203c5b68269034a37ec1a28afe834b203c5b68045174e16ac2d88a9f07a6069459481db074a26e21e9c5ab0b6217d42f38e8a80ab16bc2d885f30bea0e345d28055175210cc3698eaf1fae2e9c202839307a628e27ebca9f101e2db40229113176a42245d88a5c93eb39a456740558b5e16c41c689f500aa1b4e8398ace80ab2e944078b6d0be617d40228eaf153e01545d38407072643c416e8c3280ab203c5b69037176e01141e88ba122260fbc5da8b8505a21a945d880550da643cc7eb49f58b5e16c41c68ba5101e2db42d589f507260e748098ba693eb16bc2d8838d174a41cc567880f16da40dc32285ab0c6a27d45d390cd0fcd) (ReplayFast.packedGroup 6 0x198c32b89eb150a088c72e8f4f0c1e095407b8675135622b42e3808b206a29f234fc9eb150a29543d2860f04461f54331865708de19d44568eab0fde171e3a88757106229f2272ca77118e22b47528215150a11cc8a188e717c643b44d5875101ee139453e44678e8a198c2cf84670d7a153a213c3a5075e1e8a207c0d51e6d0cbe2cd911c8553298c4e282a914ee0cbc72e8f4f04f2097c07b81170292119c28583678cae291453e8a8508361d5c8598f87222222b2197c9c51dfe22b475589eb180e2a12175c0df1f290aa653b89c514aa298c3318745213a39b2153c8b9102e0d9a145c0a50da5072e819890682bb057419183251945057666e83211b95026650d8b0880d301a42f8864f0ad23b7a021c599022e2a7c04c815d03960a2c02182a9054e1d8408b859921161f844028c5907310a9e2cc8117153e072c14582a902ba0a9c20682eb128a0cbc0a990a30dde1d7c845845f01a2251a197c26d20a20cbc49642eb8b32045c54f81cb05160aa4153809908560a2c08b8599153e42140e582a9054e0bac1f7876121150bae3b582ee855309a481b908502bd0a9e14581cb022e2a7c15381cd05520bb4175875f210a23542fe8b948553045c14581cb153e166413590851732057a153c28b022e009c0e58099153e0a9c135908505ea1d7c46a84cb05510a9e17682eb0dde01c484289390b8e244a021c19f007a010c0af42a5a0a20cbc4f840278eb6009a145c0990396045c3b5876111aa132c26482a71e9e0a94207842f0515103e4f9845714050a9e21382a7051627e44f989b5142e103c833428b85920aec01f905683970a2c0e5869e8f070114619469f8eca045c2cc85731cde235431b86490992274c3f341cb851605740e5815318ca24ba0e5c1cb0d1709a4136844595fe3c820e5c1170b32057c1458705153e111416e81cb10e9111608b859902be11141848aff126e27dc2b944458516045c54f859902be001c071876516350a2e0ae8117153e166414587730eb61d64222868b167a2184851815f05ea1a7c071830316851a2e22285990516057408b8a9f0d161e0c430c153210a2c2419c892c8f07166408b8a9f05161dcc34587590eb6428c0af82f505de1a7c004804705521b341f483f70d421f443c1469f8132045c54f910d08551a2e08b8269210a23440af44458b320a2c3b987590eb6057404c8117153e1a7c5a5886104d21114842822302be06dc022819f004a1a2c8ef48618b32045c54f809902ba0a2c3b9875b0eb21a7c5a5892f02a6218456c4b4b967a24bc0a990a31e8124be58480da8d3f0a2c08b8a9f125e2d2c842868d0d3e1e6a5a5c599022e2a7c14587730eb624bc59e875901320bd42158f4f1cce2bbc5a1caff000d2cf608b8269088a1b248428f4f04463a340af839f21f2203a497c599022e2a7c1458099034624bc842815f11a22b661cc880505de0fa4215492f84de09a41cc48d1888a011473680250d1718dc8384445822e09a4842815f008a424488684788517057404c8117153e166414590db0eb2234413484451cce0cd48828bcf20e218dc81244458132057414590db0eb223441348117153e16647a783f10396054c01f833521221a2c776844520e218dc3f348d1822e2a7c2cc833906622bbc0a9826d1e9e0fc40e5428b8b3223440a9828b0ee62c243ad89f1141610bc16448d18b3223445a187730eb627dc15290bf05622bfc4f848d1822e16640af415d822e16645a5815c84a30734125415d822e2a7c2cc8b3d02ba17fc0e6899b0c92192c1278ac908f105762cc8117153e2cf456c8b1304da09a43b0904715fe24b422b892e8133045c12a81c11eaa2b6412582510b32192c4cd80990bd641c473388d1170e1a2c823876115fe054204cc09921a6057485a8b929697058c01d8160956f2a7c8428162881f27e420789b48397045c0af80e3179e072c88543f1956e0fc446a4b43a0e2145c5984b3f8c223c2a56cc1170b3215cc46a864b15b12cf608b802503962d5c8384b3b8c76114a1eec29707b9230e46189f0966f186c0fc8e60966b186c2d590871f6d2c8e6cf831116451df63be87b089c31a24270402380322a7c336811700452cc6004801301e52ca61888c4a964b1f542294a9f89162a7a591cd9f061a36aa587cb0f06220c5c6ae4b0f9a8a0c346a1456f8912122c2b7801895ff2bfc587830d063a368a587cdaf062a367257fc31706462f6a57ccaf9197a0c746664af9864a0c6c70e4af58e461d72567c7d515f92a9637f86a0953f12244cd8018952f007455246678cce4452546d04d06360c3465c4a698c92439c7d94a39980a0c3418e831b196d27f600d800d01e527d62d58f5e870b1a7c3d68025070a1e0a4cdc5990ae1217630d885c92833f046b248c9822e3b52450c2ff11422206065824a90bb1984425cfe1205e3b6a421c179045120de45790b28e1740f4385481d859a36fa409c01b001a03aa027c661009d00f60f9803d033d0c167e88304901f1b2443a428b807e0a2a15ec13d02622272157c2af1ab63552157c2bd1b060abc6a642bd85660af46a4480d8dd6282a403c01b21951dee3ea84e38cc6138a397c60f1bfd10d664f8d61086a357a38ac6611cd9139e0e184e68daf1b5c16382cd1b591b5e70d82c31b79060e08181828da7187477946cf8e92390c073859f19d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a272ac7a51ca93fb6342904e9fd310840e28197014208327ebceaf000d1d2e7a7874a868316cc0c383409fa30d9450c4fbb83e63982199c7a106653c8653d8f5114bd2e5653d8fa314a1281e5ca8a071e412aa616d8aa89f63106c5214f9585d6154a626c1d318993a6600889b09ad326f47d189ba985729042088a50985308544f041d78f9e075a4eecd69192604dc61546f598521bd4648448193ba120452c4e4b93561e2c4ce4c7f9006392a556c7a51559129e2538c9e981704d409d8c0a827304e463f47b793d21d5c4f743f7835e18443db43f587ea0fda69dc1950a9115ee2bd85870afa29b2699c57f0b1629fa5dbc1471a750e264e3841714ad05de0bb838888e311c44f6448b838e34ca244c48909162eda600c71d18022302723c0131d3137362b38cee98031f54180403989b200e22bdca710af629fa554caa914152dd62348a86955300fc0308aa91c8e02ba399cb75009a0efc6008dcc8e6300247d8430386120c0a33dc7310cf61cca7bfc15320c13dbe06083271afd018e02f806281d70c240754f6b8c7641127afce930f3240aa470c63911c10d061a089b8946718ec5194f418382094a79dc25f049d069677681a510a5080610081ed0c05160e33785829e6b318c1294f338dc61d72791c9c9082e2962554c03f15513c862e184069b9b43346e6842e9e3f110c50d4f1d864e27da786c1ff04bd3c2e033843a87ef0fdc301400585b60012779c6c320413bae52b8297142d3b7e05390290e12420276dca791506123c5384471950e11c452b47258e4a2d3233fc67f01fe04344d4467f8cfe263276bc9430c9d1fee44687fa8d031a044f34ecd931a035c4f34be7861239b43f38be715fd0f7e1ef89d8932f11cc4cb90ec90d321a43f74ebf82ea42d275eca41091e28fa757c0d501b2269a750c0c913e93a5e07391688bab11c42ea4ca38b56328a58dce8d16353a2e0b889b6993f165464f8ed097171d5c2bf8103171539f620c8ffc9cd3035c4ce4e6388de292a72ac4111ff90da63d783689c9f172c30c8fc7182d392e2e18ed09c432aac6b847158f321c524c7c281131d2cf61bb8b3c9c370d746e94ba18846186c5d08f3e959b1e4c56643f1954e0fc2709c4231e7644e26dfc0a522f936f633187451f0208dc25688b50fcd36a62478e52954b36a45558aa51c4136a63a38e229b47006408b8a9e9b3f06441bc83ca8f1f00dc3c74d9da1a64642444c0f10cbe22226cacfa9032621626c1cfed06710abe0f982ae9acf09f45b5473783ea1cda6b2c59f0e8a1dca38ac7470e29358631b88c89abf039c8b94d5b8f1200b2566c37f15993536246860a9a9345b40b14d438432140239dc73b0a9d305e7d98c1696373ffc2284afb84aa2bea2b7c56f1635310e06f8c42857f05247c24275857e09d256ac14715a9182e32d860a872f186c1cb4ccd8b2a36522b5c63d0ad52b7e8518ade997346a475041258cd204921b6c5fb06d930367f98ed70262303265bc7af193d32be42c8506994739448b14c9f8bfa1eb47f8402f838a00ba1bec37d079532760c985c892731d5c49c4bdb8e8a166c5ed8f1c98b30f2c05c4c438b3e3af2489c75905fa244a24bc66d0f5e125a619c5850eae236a612c7570ba12f6e28d8f6b0942166c0c98d6e8a1b14345ed40b98382095474280b8954b1c145524c178e7a3d22602c27d21f92fde0cc820c87a7167c1e94bdb8af6398a1cbc199072d2f0e246912a86c31d5c1b045d18afa2f0c82f44a989521742550caa100851a6e0e082551d0a19bc11187d516de2004327869b0a412f0e8018676977b01342814bb78ae20062080c41f02011b660518c7720521c2436c4bb59a66010a5d8c5871c3d2eb62718f331f011aae31d864d0d5506f62c281bc975316546ca90e722652b6656c83c68d470bf417d86a1004a1ebc3514ba78f2e2f0a5d2c61d22892e86804913e9733065c14383c4972f161c7bf4b858662110459e4b818b1201fc8604b7980e23f725b7c1171ea92db614b8bc5054237420d9c1b3005918563d5861496bb27642034b5781ce01da5a5c197050e0f3a5a1c1cd04992cf613e8acd15b332741e249d98c061bac73e49d388f23eaa333cd230cce24024c7c6850e0a36a24a3c8a3101525163c28a248e971d2c1c548819cce263c440436182060d823c1c3310f060cd2429c331220a0cd236cce8720851b4e323824a8d4f3de489987351cd90d9e1b389c513d62a14239885315050d9e4e2897512e22a1454182a90da6298c0bf8a551cba3d3c13c80f7128a44841b3417f9dfe22c477888a7115a3aac79687a10c2e11bc0d88417183e3fe459581e11e9a0f845b787770d4e05fc3e686d8928b045c12f49398206158a496c11300dd244e28e872891a30b447ce48618c3a029489d420fa14a0cc20e1c1c3041d20c68ab81628fe33b343e3c0091edd176e334850d0eae348c48085db1209075e3d0846903ad1d7e06b8b5c86671fc43ab8103188505962cf80e704aa1d7c0b281f90e92167c72182551f520cca3afc7490382167c72180e704aa3cd4199c33302ca0584871898f0ee51a6e34d802486673b1419946f5826e359a154c2a90da7195c369907715091b4e2348a848d3f095472e42a98552298a2e3c1c1155e1bd2272c9d91e890aa61548a7709ca171c34f46bd8a2e16443e345c78faa) (ReplayFast.packedGroup 6 0x40b45128eff115e226c30586b30906223c4568eab0612195c4a48a59133e1e843c3843501ae162c316862f08ba14dc3f488770e1e1d5445e424d81b201ec38a836703ba061c13c8eff11623bc451287850ef63fa40b491190c6e22bc44d860b091a40b452c8a4f0f4216848148eef085a27e45298c4d0afa30241bd810683bb01ec06c81dd118e22c445388af111e22b4755825f1cba26ec3d289890c1e246448a822306121c544e4836708de1fac3f7862f0c561f2c3ab89c30116270406b858b1ef62fc47298aab1f35077603d827913761e9406c891b122e088c32b871513920d9c237874703ba27044639075115a270c7558117004e1f643f791330ea2358488c407b81b201ec12689bd1496184477f81b10f4a105c60f88ad1162418c3c28f2d114e3bc40be8b2b114a1bbc03884ab06d60f8c72b829521b2280a255c3cd224a0f2221aceff11623bc44578c47144a061c3c28f4709c63fa2127cf471729093603d80d908f209343a384ab04be130483783670f323d2435587d10fa6093c1c78b4d086912ae06c807b049a1d1c77f88af188e11e410d8657103e0d9c3cc86611e9212ac35587d315de09f48ef817d0462033c19a872504a606ac7f288fa849b01ec32b89bb11b2272203dc527137a12fc77f88af188e22b475581cd01b219bc533874700f6097c12689a0897f1e143cc8a2514c5093653386ab049a117c7a6862f0f92138c7a48a5f21d2298a03dc7471dfe22c425f8a63128a01ea25fc95312ae3d2436087d314ba2bbc04084be80f71e8477f88af113622c432b8a63030e182c2468b571e5e29744278a03083a01ec3778f8e8a4f03643a381cd0cde1b3c77f88b11172205c412825f09820d9c3cc86ab049a092c22f80f7211e260c4c389af0d8229cc040858d00fa3d0c50c44c19dfe22bc44d8c47115a086c32b86650b4e28940c38f650c161e14067848d00ee149c2608a7a904b1b3c06c87471ef2073433786571b463eec40f83670f3219847a484ab0fa62bbc134827d23be1b0460b83bd076e1ebc202845f20ee400a40fceff115e226c62388b1115a1d1c10d86570cca169c51281871eca182c3c280cf091a0ce45ab827d0a4e29ec50c852b02d214c420e8a731f1e2cfc2d082d11c61149e75587cf103e149c389c4691e411b3e32b8f71139114e673d89ae89833d1c4d744bf84fa280a255ce4309421b3a1bfcec71b0506766d18910832b195c0b4848f0b0e2b0425f84c1030214d43c387890e2503660ca8223000e19bc32b819d06fe3bfc45688af1e5a3aac623888f0faa12ac1b385ab0f3219847a489f5238a1cac600850b164a11441b5845f01b229640d88f2317ae0f8206cc36b0f3203640d887ab1e2103665288f4d01b214e4317848d12ee08c2255c7d51dfe22c477888af188e22b40038a25030e1e148e28fe901b205a47b2862f095640b452c44ab9d56221c77c8a4f14a61e847a687e908be1d4422889371fe90dfe0ca819d0446001c3378917123627244dd87d5095627142d58661234a3d2460087450ec22c9422889c106fe41d439a89c3099215d412381171f5912ae3ea819d137611bc3d0891b122e088c0038657118e22b44578f2d1d56223c7a687ef0c561d443ab89c30116270406c88250c6e147449b8b2508a20dac1ee89b509561cac7e08e6d04be091c0139132904b23247fa89891b5226fa255c62b17e214e42c58587091a262481489be83bb11bc3d0860f0cc61d140458e6d13861e143ab8f770fde26fc48089031136229c2dd8fbd091a40a44da419d88ea23120cacffb0cde3bfc45688af1d5620940f1895112aa255c4a98a6702fe292c0e68f79083e26641b385ab032a077452e41958f32107c0e687a112a6255c62380070cae3ddc53084ab14be469c06c858702fa06740ca8231200a18bc2468f4d215e117c2f68edd10a126663d08eff115e226c32b8a25030e182c3c2848d1e5e297438490291682097c4cc80f119221ee464c4f2f9eee05a45308f8114bd12ae33087451f0212ac2c88a690fcd20967fd8eff1162229c30880070cde195c22c895112aa255c4a98a6714061e840bf841d104a1f145258a5d0dde07347bc807b06ce16ac0eec5cb0c323f1c7d987351e9101ee20e88b11de222bc44d81870c1601ec0ee848d1e5e2682801ca19104a29ca7fdc00708b226f27f4d02d14a13f9662691ca9f771a1c14487438e862bba7a1cf4320b9234606b858b0c1e1d7c46881409de7162c8604e4f8f0a384e0be83ce97b7186c7dd478f95c62f6a1d0c3a10f1d36fe2449090955b105c5564a018d4a2802489c1cf238d1f663ec8912941318746df44af8f2a12ba42ecf0f10b91d062a68ef28d4709b4351469b8e821a6a0bfca0902fd1b6670986d88b8f41bc2e34c25811e3f92604c65518492f6e1cb8bda8d3b0954604436188de0d822e8c6550ba10e1634e838480d317dc03442b7852a0ada1eec41507b91b062d58f791c9d164e28b859320e20ff4110821f0d8200922e9c61d1fd112be25785d29ff326bc2c58a7a9fe71d24073859f14650276071809c9fa7161453a4f8d8eba1dca459c5811f1a22cc7e9409d8b420272697cd2f1c5a16e471b485b8c0a216a478d1770551214647b8025021e097c55742d7882a1ecc37c807f11e2214416b4ff18b1a162c535409b8466026a254c19d0c32)) (q (ReplayFast.packedGroup 6 0x1c3a481431f022eb476287d315dd050e00b86570cea22b475582df03be16345eb8043028639ec0ea4143802e195c33a88ad1d560b7c4578459000e22c4445889b112621c40ef858d0436195c0a141bd90b6195c33a88af1136148c1548043084206f428b85910e8a3e04774848d1d8a22d470985bc837b005c01186570086108433a88b1111622bc44d88ad112621c410d853908b21d1400381439cf629cc54084bd1ed2040c0de8a190ac618ac13e8ad906620ce41b582f7019e10fc1a5814283bf29cc4ca8a4e83ab10342128c8b0df228620d5ce7b14e5008e33886f6802f010c01180171f52066c03c816588ae24f203ccfa90326029486188bf03820954869861b1d0a06aa00bc0430c1e09540ea81c7002e01e4135826d12b6258c4b58f3d115a224c2af40798086008c12a81d5038e006457d80170862195c23c801915f6117c12a81c11d0a23fc206861b0b56183c3378b8707ce0fcc62c860303f212ec6ce88010c7605942bd8673115a22c47558f5114e6286437c8078802f010c12a81d5038e008c30d85ab038219bc32b81df002e1a5449e895b12d6133c870860311621e7445382d5124e028c6af8455000d077e021802304aa07540e3801915f6070474288ff0c3610c423c83e718b207e46af81e283ab010c7878023808609540e080231f52430c1bd817d081a077c252865703aa0aa453e84351509075632b83c109821e2c0ea886f239d13065218a49086b15f473d43c19482457c53d41df8086008c861840d038209541bd80a51f5218742d08e850cae1efc0ef819707822e3c42c868d12d6252c4b187fd0f4a15f464a85028783010c0118fa921860f0430e80a504aa1efc21887451f5e10d20d4c8bf0a4d008e252802280f7294472a8a408047008c316804304aa071c32b807b02cb29ac53a8a7b0b0239ea03dc60f0cae15ec33988af11363db451f8a4303ae2922011c04300f6008c137868d001e09a44b9895b096e05942f1896302fa2b043c283cc82cb167c21884350c76192c0d44023894a01ec02181c104aa3a1421884350c76193410f80231e6205940cb89d282cb010c218807b086a192c5eb860f04aa195c1038b93081a05942608bd70cae15ec81887850d56078a260ca6b14a229d453d858121b9059608b899a80f710c402184c102fa18b403d81650bc501ee02184c102fa18b40cb8da31b3e10840e082551d0a10c45888fab004a3cc42f5845f0226200403d863b0c96193414f899b094a3de439a87e70f0a24cc44b889b1d5622bc790857b144118b632b88f11cf62a12252c043086205960b281e283572bec6ca84a518ee0fbc0d54527814a430c7d4861d038209547428f19032e064421085268bc7256c0b489628bc3290c72a8a528acb28ec20a89f28a6f39ec50c452783561292260c1c104aa3a142108d9f1b46081c2c78f30897f29247898a3a849f086c02184bf049e241c76c8e5909d63d1c154424f8436093c16f44bf9056311c75588af05be2b9c5ca44ab84de3e2a107c20f06710b7e4d78fa3133d012e16f8e87212a14140258c20894b009442c892c886b0954701437b822e41aa09fc13f040d0a9e0c681d483bb195c2c682a7119501ee10381971b4601ea0d5c66f154e1b4c150407b945a17ac0e08e85040e24b477e404380f610d443e81dd06f60614021825f0856346c18f84330346184432b8eff08ae418c7c38b3f1162267c52581ab0bc601c403e88a70f8a2c4c52786ef2132048221ac07b0086097c0ee837b1cba07340c286110cae3bfc22b80d9116226844538ef10836476433c87a1167e1f141b3878500e201f4377866114ba23b4771909908be297c0838a6086f7077403d89c90c1e231c3d088ad115e22c4755889b114e3db44e2866106f621f46b4824d0f810dee4e48043118e22b475587a104be39747a589bc83bb01ec4dc893b127e2924252807b0086097c32b8e5d1ee228f2021c04300f610d43088eff1162229c77881dd0956115c5188a4b10fa2f5c51a87c106f62952255c07b086a18440218eff11623bc40ee893f127612960bf8a3a886b010c03d89b9139226ec22b89bd08de183c72a885f138a37fc1bdc661049b1e141f1418994da29f40b48a74808701ec3378657049a3bfc45688af1126226c02182231e9e397407b811702920dec0c287d5086a2a0472081891c7e178454287850f6a27d453d850b1dc61dfc53944358faa3bfc45888a7115a224c3088435146a0d9c4fa850b0eae15942f08e40886b3ec43d18b0d0f0a29f433083e3a232124a1bdceff115e226c4568eab1126292452187570ac230242c08a41147e17a424684a10c160d9a021c24d1dfe22b47558893039a01ec32b80d906f6115c0c28a350f42390471f8a630bc21e1402183e314c1010e33081170b3210d43a888c90aea443c324851f0bd6010c857800d10d910d6703845f08b6094c20bc6ab000d0f8e3ab8ff71e2a29747718a5e86f701ec12680d91dfe22b4755879f1479093603d8657122e246c4e4824d1e9e397407b810f0226045c0a489c30eae302446d89c10b0226fc2f484a5094200940d18381079509364e48f531379071e2cc824d0bfe071c550424d822e3a145da41dd949228c452c40d99492115c533407b80f6036413c87d503ba3bfc4588ef108620e4438a8367144a1e143bd8fe9049a) (ReplayFast.packedGroup 6 0x25a45368a4304f24714529878508de16ec35c87bd208223f424a8f250de21d4c3e588a30a1101fe03c82230086195c03f8b6f033a24344d2804b036e183478789a7133a161c3d08673115e22c445380b91e9e267c6ff8785014102e632b804316de26943068223121a06dc4d385870ce622bc3ea866f13ea1984787861b0b5607042b485670c0602843c28795206232dc8a440a18cc2065488c8fd680ff01e4021865700fe25ac4ad890d0b0243847aa88ad01ee41b203fc0790032010c32b804b03aa26947c189a880f3005c021865712a61e8403c90b3115e028405c8a631e1e28f43c78a5f0b16035c0ca8785206210645018ba500fd02e602180a10c3a005c32b8079216622e440b88af1136254c4ab8f6d147a02e453080f114be2e945018365032f162c2ca875f218203dc0388e6f0eca397a078c2370cc63e0428b87450eb6128c5d490188173195c0a180788143005c32b8079216622c445388af02521e84307895312ae010c0e0866f14ba163405c85ab1e1e186c51e82d5140602840788a5f01ae06543c287950f2237fc52584971f661a8428e89f50426109c7bd41958c362264857817d091a4012078c61b0cc216ac0e0866f072e145c87287450b22439c2aa8a6920162224070821f004a42ac04984cb1c7201ba05cc079002e29742c68657216622c444588af1136223c4568eab0252183c4aa89510086298c7b68a3d014202e452f88e301ae2b040b4848f14061e140be818b084a43540ca83cf01e244c48158cc88173298c3318f810e8a123476284ad0b7a22d40be87e7079e1f242108e631e99028600b8657035501e600b89530086195c4d0804b00f2095478781c7035501fe0a18a608097010c05080b900fe2dbc025407f935626747258ea88097010c03f861d0d3e430c21486d90cde010c0e090c30d3e029411188011f521874214804b04aa456476f407f80fe26ac4ce8023054d01fe0218f551eb21a7c07b845f00fe17847c48a3f1caa293a05cc0170086195c4ab89a114c628f43d08ffd081a430c34e81aa8143010c0e081df04f22eec05c8b6f033a13ac4cf823d134a187426180a1032e42ac5898e7103e616545c740a18986187413c8b6f133e11bc5dd8223038212444c984150b2a022c05090ab171e423480f40a18c3a02847ee80d18dde034211ec7a10c1e010c5b7846f1216243c11186570116269c5608587091e1e1c3c48a212082188445787550ea6223c45e85330a6a2334757872c8173010c0ef8279003202e4293899f13521e84275846f0eae289c3f740b98032010c5dd82230cae02e43d0819703c626a47bb89a483c7070412a83188173010c5dd82790cae1e8405c81e31eee00640e089a914ea09547428f310af62e0c1038a13081a1be464541e394da29ac83a8a4e8173195c13c87a10faa010c33181e31eee198c00c8bbb0faa088c0e089a904aa3a144008f3101720bac5c182071a4e1d146af91c5000e24dc3c9873315e5078e3d080191776088c4d28a6d149e09547aa80b908de1d5c5c180f71a4e1fbc8a58a0f0a16240c14b823d1dee0f920efc0170086070432b89571342298c12a8e850a4e29740d58117049618ec323864b0c9a087c2c98f3114be05a40be8b9321f507764d781d58446070412a8e850d3e434c47f88011b3a00940518bbb085106b62c0819703aa081a03fc04313561a7c03f41ab94ba3e0c530416594ce2dbc4d74145828629f203fca55055241d453e402f8b1a286403f81dd037a0d940038a7b028a16443a4802e829f09f45c24143820630ca017c0cf045a154c246814e802f06b40b281ad0c1e005c32b81de802f00bc0a181ad0cde010c3c780170b96198446388af111e311c2d5861d0436070432b8fc70356035c2c58f47218e115c0be8c9f0b9a2f0c52141ab88ae290200bc017035506b60178f0f008500be30780430cae00bc137826912e6231c22b88af127a226c56c8421129626544c1402f805e231c22b88ad1b0a2922017c02f035a0b7c0f1424f94a23ef450841e3918e22b475580430286187400b81c1049e2e540be849101ae2f5c46388b9102e22c445388ad1d56183c32b837b132a28641b281e31f3a3bcc54083c18dde2de216fc1ad0cae231c4578c4708b2001c44d802f0c1e050c10d80430382148c15482df019e08c40be849117ae195c4638459000e22c445388ad1d560dec4ca8a1915c6166c3078fbd0f0a078c5a084e31502128c534437b9e96296216fc59b0e8e17a4470848d1fb6138a0d6c02f0c1e005c32b899f1e2626ba017c60f0086050c30e80170436070432b84211b3e174c16f88c7115a22bc45c8eab188e226c40b8459000e06b41bd80d70b163d1c0be8491005e139c03890c1028203dc86388f708be41dc7e8437b88621c4c53d41ad8cae148c2cd8ae305520dec00984e7035a35ba1bdcae30e8e20f42cd8ae31d863ba216fcf71135d078e2c2836502063cda0efc457097d06ae46388ad1d561e7c4d7414388ae050c32b80170356077c2c68e7b1491077e22b8a3e8357115c4ce414380863c3c31681df0cae216c33a8459000e22c444580430436050c7bd817d0b1606ac56088e30f0a435429b414383be195c0a18a6b14f6163473d41df8cae050c00b89a5134e161c29c41bd86ca2e020a1c85b0cae19d4457889b0a460aa421881bd08b2))) (q (q (ReplayFast.packedGroup 6 0x22c445388af113622b4449860f0086070463c87c10f7a13540be818b03021aa42488a731e561bc40dd83d70059014e011801714ce09e452c88c71172205c45888a70c1e3ef44688785238a29ea025c6570086005c01181c1130e260c53389af02ca088c5dd827904aa3a142938a8103c63cc45eb81ad14e500b63bf862b0a2614542d4402380860704337865700f2088c011861d005a012c09487d5129e19842e589f50a16014c0348ae70b16035c45688af0142311c44787910a6a12342e6817d1e8e18bc564807b1da2165450e8cb70db901ee7558cef1d1e1142034c04300f2088c011802d0096014c2e58f0f129e18740e0866f0cae258c0a18a751da216545d28cb7142210a45288c2b06ca2db2029c7d500a5012e01685ab0086008c30e8079038219bc3ea894f1e1e19842e591b500d2148c0258ca3121a2674307807b13523b442ca8ba5196e264c14882a10852267c8a482971b2e32a46ee82730a5e001c3a38de080f741d479e857d0eae445c4cf406980d2012c4d340698faa088c029cac90f1d012e33091b50b5609540528bc70d3500b602180230c3a01e401680530096130c03482a915ce162c45888b9114e205c2ca8ba5142a01fc1b28a550c1e43041e08f9c80d3008c02584c300f2010c029802d0cae181472c88af1162223c44d88a700d2162c06b8595174a01ec03f80870f5611bc47e862f0c563dec29a818d0b723ef44f940879eda28ea03fc0d70b1604a4021861d038219bc7a7847501ee36343af8ae519a63f1c1a18ee7195901ee0218023005a012c034858b174a035c72c88b9102e22c445388af111e22b4755860500f2187432b8279032e0d8c1b289f9125224943d5846f1e9a1fbc310862f0f962fc455585351f363dea034ce591162229c457889b115a3aac79686050046012c03c804300a6005c4b08965174a28443d08f6d148209e4528824f08de0a5c20a8f9d0f0e1e247a6816d0de61f34044404b805a195c0a28053005a008c03c80430382195c3028e59115a22bc4588eab111e226c453814314ea162c06b8f6d148609e4529846f1e9a188431785351ef605f42dc84910095014e03c82230116148c154802d1cb222b475588af113622c44538c470c0a008c26880790cae050c4b487a11eda290c13c8a5308de3d343f7862f0f9a1f2c3aa91c501a61e142dd87bd0d521c32025cfbd142500b603c8223009609bc1368b24804701e41118043038219bc32b807f004600b42d5861b00a63fc433b88af111e1f544a7866113ea142c28e851f00d2035c0ca85350f2a1e4424685cd0326066456486a1004a42ac26486eb16262f6c0374069805a19840218f0f00f2253c03f802300a63fc4034860d0cae19dc45888a712c629043d082d5142201ec528824d1bfd01ee30d81c11cba3d3c64e842317b62fdc85540698cae3fc433b88b1114e22bc021861b0b56088c0e0866f12be256c53580d7032a1f5478787850f2a1e444fa8a3f0a3a183c3508dff092e293a029c5ab0a2e2c52016c079008601fc0e981c10cae199442d8675115a22bc45c888f102e01a47f880b91e9e3fac22f808700f6035c016897512e229543d588fd208218bc313862b0f9a1f2c5f887551ef614d43578037117a1a0c466881b0e5a3c9422d84d3031e06d4794402d81ae195c33a88b9102e22bc4478017158205a424781c703160604729853b06123c9431584850a1e1444356818900a623f43d487a70f562524016407b80fe01e4021885b00d23fc405c8f4f03823fac22f80870cae19d445c88171162229c457889b188e29dc4b0896514a21eac47e90410c5e1f343e5875501a61ecc03d8a11084a053c003818901aa3c9407c80fb11de1ae40c08d5a829f1d1c0a7408780f2010c0e080b91fd6117c7a7807f00d23fc432b885b0cea22e440b88af111e311c4568f2d03a6005c537895912ba29ac52780d70f5623f4820862f0c561f343e58bf10eaa034c7bd85350d5e06340c088bd0d06228c466886710161cb41ba83091e4a0f740c48053010d02e603f80691fe201e402180230cae216c33a88b9102e22c445388af1136223c00b80f7033a062418481ab037a424c03881c7142a1e8405c8a45084e364c26d912f1915071e06b8ead1582123c729853b0a1e121a0d5c2230faa2b244b38a771eda29045dd82792156294414387b31422109404f90fc833b03dc7f8865710b619d4457889b008629bc535818901ae1d7c35b836500e2283c7b68a3f017309e42128c0480d301e401182230115008e03f865700d2050c33780b900fe04a403c80230faa1984021861b1946168c11189f50a163c3c32b86771162229c457888f14da29d4521860d01ae028429a8c970f0a1e845ed87a30f7a136c59c406980fe195c0a1807f0252008c05c807900863c3c32b86771162229c5368a430c1a01a47a78a531bfe1e143bd849280d3010c7878a4312d6088c3ea866f13ea146c28c83970cc2186c2d586570cee22c44538019025203dc034858303121dec3c287950f2237fc35087af14a5062632b80071082103a05cc07f0172195c0a140b990b6195c03f8145017204a40118677115e223c4568eab00f229b40c48a75031a035c2478a431ca609e43158ef914a502e603f86570286195c03f8129004619dc457889b00f23db43d088b9102e22c4453801712da) (ReplayFast.packedGroup 6 0xc2043c9d70e3620fc22088e480731ebc375829d07be02ba01ac02d10ba1ebc0e2861b0b56108c01a86eb0dc20fbc1f4863f0c82113c54e8b77010e18cc5fd82c513e100d6211802d10ba186c33080350072028407c8a5b13a207e427c85cc81f300b442e8423006a02be46180388143217433080a113e2275c3a081ac8143198452d8745166d00e638d8150806b108c016885d0f5e05740e2861b0cc216ac7e3903d0c061b942668039006a2c244f882b1015e359459b403582ba00b421185ab0c3607147e3903d0f5e180c26680350fb600e40ae802d0b56186c0e2903d0f5e180c26686e50d2a1a4c3308e51166a00940c985cd0a8e1dca01cc15d005a108c2d5861b038a3f1c81e87af0c0613343f0803590ba1a1433085ab11323f640c981f91dea0ac44f880350a9a300415240358d2a1a4c58482eb036d00b63d786950d261a4434281c50c363c3c33085ab0e8e00b473688991fb21f9c0c990bb0c7e42c47e386eb099a3bd42038e4d084643ac19c402d8e8e186c2d581c5092e1ebc348868502ba3c3c0ea85f7005a108c399833901f20fa4050803514b6077437687690a0e00e20eec61b0b56071424b86950d261a44347868502ba1dc43818038814303e41f483390846214c06085f70c3616ac0e284970f5e1a5434986910d1e07743768703014232740ef41dd867203042fb861b0b56071424b87af0d2a1a4c7338c9d004a08f404a806e81f30ce42118853018219042fb866f0c3616ac0e284970f5e1a5434981dd01f2009411e86fd141202546e2423d8d2a1a4c01283390bee1a140ef87650ed2274401c806f03fe2d245a8834515ed00e633783090b6600d401c812283bf1a5434980250bee19bc18486850b661bb43b881df006a048c52d80398292039c25a8b6116b62d1c01c8a9883bf17dc03781ff11ad077634789ff014100b60ea866f0e8e1ebc34986910d0a05740e28f0f005a1014203829d08fa214c64e86a2805b075431f87470d261a3c342815d1e1e00b414e83f90142007c467402d83ba1d1c3d786950d261a4434781c50c363c3c20481df0dfe1c0c3c18441077600b410681531e7d077e3d781c5081207740ea87470cde3c3c469885305e600d4051825b156907760ea87470cc21ebc0e28f0f20a60cd40ca829d06d2234c20341d582ba16ac30d81c50f5e180c26687470d2a1a4c34781d506720cc40608025193a43420eac5ab0c3607143d78603099a1bac81e86950d261a447878661032a108c20382f3014607540ee8193217639343ea8ca283bb07142d5861b0f5e180c2668fc70d2a1a4c0ae86610b9a47042a08e4d02f242b20eac61b038a16ac37584230f5e101c1b487470d221a3c7878335088222ec18341b5836a04b409a8cca836b341c09d8c8082bb186c33090872142414c0cc84af0cc246d42d581c50c3606d421181d50e16226485090871e1e1f840a8815d0546116c40441d58cc207140da842303322264330861b2142421c0ea89d702a107563f08661031d071e88f830d1281070e0ac814d091242120dec1bd062e0c8c6b841bd9a8a0c746a741b58c3606d20ddc0c7126e3a4432741b79612171457f409981322bfa0dac199228106b63f08fd88357089c17d8b24834b226c6238f6523c6182a0cec65713c504fe69883a3074a0e4c68f401d82fa08b409f400f803a003c076907c832f0a0413f88ce832b186c74990a11dda3f620c7d0a1210e0ce20c4c1c5207e0ddc7698bbb174e2e6435141818f8e43120bdc3a921f905b63d0860f1916188c7d3416588de2e2a0a7d14d1c9e05a2021c1850c2e106c02141458ff60c1a0a1c0971ef905067468847004a113c1c38b1a81f7024c0e140f9832605ea06acce519c60cec67040d3879e05d41e340b9817217fc26588f6817339d42bb864b1e6902860d28aee81133a9423990392335021e5e58bc913b101fe3d2886a80f71a1c140874280f30d9416b4069803a003c134826d20fa03b43a4833080af37cc71283571a01014e1de91de8087227c7328d2c803f007c009800b0036010a025c38b1499010e8d48e9a805b0eec75a802d041900be7338772805b005413d40239ce2218200cc6fb079d005e0218023005a00bc00b801916de088c30d85ab038219bc4c38983149206dc30788c70faa27d453d8ff9115e22c428e80a1114e1e143ca87911bfe1a8424b8a58803300640948017044600bc021802d004619bc4c18a491502183c46387d513ea161445688af1162142c44988a7057229cc3c78a7b19de02843c28dff14b211d422840198032005c021802d0046260c0ee4017802e008c533402f80863c3c016c02d00462a142358a48805b005c011804b118e22e440b88af1136223c094860f0086070432b8a67150a088c0168a81011629ec7fc80d700a603dc7f5802f084a2e940a78a73000e123c0b48f251ca605f4038850b043243ea017c0170046299c021802d1502088c0458a7b118e22e440b8a19005e0d94539861d032d014e0118a7b01ae04a47fc801714ce09e446388b9102e010c02981890282286413e905300e210943f8402d8206161400b802314ce09e45eb8a59130a260446388b9102e22bc44788ad1126010c0e98053143200b43c287870f12471453d80d71ec617443da850d02822b7424c870f0daa251c02b402d8b4e008c4c28981118e)) (q (ReplayFast.packedGroup 6 0x167c1ef87730dfe1afc0dd82e7021e044c006829301ce1bcc12387808377044c087874504c60a0c1348025043e19bc2d881bb04c6093c0a481c687bf1d1408b810f0226167c134872107be098c1418593004a093c3a986950eba101637f90fe87bf167c3908745021e044c134877f0c8617ac13f80e707d200943c186ff0dca1b9c37184990b8e41bc202825505e610ac20583df0b99171e31987450efe192412385c71d8a17043f347838b3e1c8408b875c8f0305042e645eb822e167c31085530bd61a143ae477f8b3e0f4c310854e8e43043c08987210e3e1d7a3bdc19117051d7e337901b04d20094175804d0aa11d4e1de83b107951d3e0b0884502bd1d366be830284fb34a469082b31a71001e13e800686130c2456741ab8356001a0ddc309037502661848098815f02bc003418f831e001a0cbc197000d00e601c80068313062400347498612212a0dbc309036d003e00780068e8f23cc00341418282001a03dc07b000d1d0e4c7800680d301a4003473d9d3e001a260c4c1000d0f4e1e98006841f083c003401f803e001a1bfc37f000d027604e80068e773eec00347399fe6001a39ac3091ee51cc618487308e670c24600472d8612237a38cc30910b91c5618490008e270c2478f470d86122222383c7d9000d1c0e74b80068927124c00346fb9ace001a37bd0d9000d1bce6af80068de3446400346dd9732001a36ccb3d000d1b5656680068da3435400346cf8e2a001a244c489000d115622a8006889b113400346c1974e001a35ccb4b000d1ade1848eca8d5b214c00346ab86123eda354c30918751a9e18489fc8d470c2454b46a186122cc234ec309101d1a6e1848d7e86030c2418046998612228234ac30915a91a4e8b380068d1b0c2440946838612286a15fc309057d047e08f80068cef42e400346758612427a338c30911b918ce72180068c5b0c24441462186123f8203bc077000d0a36184828c8bd70c2443a43e587ca001a2f4c30915f90f7e1ef80068bc7328400345e1861224da2efcceb000d174618490488b9b1f0c00345c7a2b2001a2e2c3091e05170e18488c087af0f5c00345b3861226422d4c3091419168e18486988b270c247f3458386123a9a2bdc3091f0915de1848b1c8ad3414c003455f86121fd229dc30913ed14e61848eb28a6f22ec0034535861222da299c3091d210d3e1a78006865b0cb4003427f84fe001a149c30905250c9e193800686570cac00340e981d2001a194c329000d0bf617e800681c30384003428f86120a3a17fc30905fd14be39c800681e70c2407942818502001a144c289000d037606e800681c7038c00342fb85f6001a271c4e3000d149e3a780068a2b07347e34513821615ba073c0e7000d060e2bf8b8b0bbe060a288cebb00490c4602a830d06222dc2287cbe701821112286c31d19b91426647831d193513e627c831b061a303a27ccc110626312a275c3151be5133e27584cf1c6913ae186831d1c21135626a831b063a335c66f85b9190d135669783250da1134e14383151bfa37c43dc8df8899f0c546fc44c98bd617fc2fe8b5c84fb09f420f83c484f71c8c19c41ad84f606b20cbc27b032d00e613d8038831309ec0c4414184f6050205cc27b0171130613d8e4c897f09ec85540f184f603c2257c27b140d129e13d8c7e894b09ec253449984f6160a24ac27b1e69124e13d8aa4891f09ec6ce448984f63522242c27b0e75115613d8c16889b09ec351443584f61a9a175c27b05d5103e13d85c6880b09ec612440184f61a721fcc27b0e690fd613d9084821709ec08543ef84f644ca1f4c27b18c50f9613d8cb886db09ec1b643df84f62b7a1eec27b0e050f5e13d8bce878309ec2e143bb84f6402a1cbc27b21bd0e5613d8846872709ec744438784f61c1a1bdc27b1f650dbe13d8f3086d309ec746435d84f623da1a7c27b0e790ce613d86a0804b09ec0124337861a2f4a143ce35050e387219acabf18a50cc61988317064638d2198cdcb063a36b218cc30d18690c1e71a832519850c1613d8f9485e30c546fa42df862a0c746fb426f979a21fc59640b7816e3b5a11ecdf9063632d201ec747000d00864bd893d0042245c20d801720d2247a010c97b002e24f4134826f01f21e1448f897b1306403c4a587a1118e22c445388ad1d4a24f423589730c1e09a4010826b04de1e8c3de840d08321bbc200892708be2e8417891af11ce00f41ae823c85af411c00342d584da09a483e9051000d0ae63bd800682cb1eac0b242a78c7241e2152c27b04da28da151c3bb21761e043f342878f7238da13dc27b12fe248c4c388c7042a22b475291432336244407b8a9e84f7005c4bf427398c2136c716424f94720cd4003424d9be6374c1a78d00847b35546a983951a8108ee1958fe283c70cdc579800683bf146438c854e8047174c01141dd889a08ea0eac5850c222dfc7cc41ad84aa078c1248faa82a313b427b860281f30a146a340af8cc21d32050c01712f5021e1f983ed089501b603683f4807309b47ff403588a20f9c592403181be146c774402d8f5e1a44347815d038a186c78785ab005a217401a80390812101c0438fc7207a180c01884cd0142110418240a18d2a1a4c30d86610b56414457f87411fb217343ef81931e11021e3d781c50b56186c01c840708120dbc04389f10dfe) (q (ReplayFast.packedGroup 6 0x13ec57482cf0b42285c561801704b5076e1a08029010a0efc32386450c8617c42fa86350bce14142808e81056a1fd456d8abd0a2a0b340ed876d15d60c7413189b4856b19143238341010a0ee42298055077e17d474080290c8618d41868263056a2b5c56d8abd0a2a10dc16681db13650ad602a830d010a179c2f885010a0a1b24134832d0ecd021604282b50fea01545f08341061a0cb414482690be2179c2dc8085056a1fd402a8be104d237ec3da4085856a1fd42a884d10fbe2cb45e68849006e221440887d90e423e4c51181290ff60aac053814b1546021458147fb84d216c42f885e70a0213fc2d987be8fbf0ad43fa8055061a1f7a3fac551164d1f7e15a87d9865a3f223dfc09107ad16e628287670a010ad62f885e70b721414280876d1f9109760148adb059e0ad4574825d159516e61a08fc90fb216e401f86c50b5617d41b38491051e00f22dcc26f00522af42dc8ae0868316bc2d583410d921e6a1a0c7bf20ca1f7c01f85510b563f2482b80a9014e0b8c1b387f514820d047348abc8feb1fd45a283a517f11fd61d383af16651f7e2f385f10a0214143b687de8fe32cb43f4c22d15a51f7e2f385f10a0a22a47e447d9968a08b457847678ece1f0e37e8aba8f7f01142f885e70f7e14143848c828f7f40dc2a885af0b5617c42f38c6509fe05547c987bf05021e6c7e447bfa06e44147e447b5867e2c7a3d6c7a700a91ea65698acb068a2ae23d3c313061a2b4a2a8c59b0aa11e9647c8e79077a32922a8c6430be218d42f3854f0aa2140427f85b30659175e2d585d68e732b0c18d8b4e847b0c4c11e446386360c4c6f8439788c632d20bacad3062e2b1a069c78f01a605d4526810a84531f7c4fa4179872a03141cb817904510ece1d990ba86331ce418b83188f3f0f341cc810a86330c6461b479d82163ad409f42d385a644223c7c3cf100a042a3c4c0910c3e018a1c9d06f097e0e4a3c3c0a9096d0ede1db90ba8f07018c05546db8bea17c42d886da8f031b1432cc049051d17a6658830d1979118e1868cc281eb17842f480f505fd042e523810b002e276a085c10b043a2922085ca49148e1e044ce8021002e276c69f8473042a26e42318a450f42403c4638997147622b45218c9d02ba239c2cc810b0ea215ba231c01713b611cc0ce862b0f021f5410a899d1cb222b44578ea511ce223c44d91af21da1d4407b8a431cde16642318a3f1d7a15cc52085870c6e19623c0ca47147a005c4ed8fa114911dfe3c286f0894b33342d586191da2125c3d684a507ba287228cc4a11dc617642e587910a320ce22f2c1b90bc91c1e3068b96823f1a1c08f44c98bee13220c4c421031100d63ea80348db34344222427b84da09ea297c52f0e0d12ae25580208b1f163c0104629883e1b622f1cbe70bc512c6258902b199e24ba0eec10d03b917962f286290c4e17522f2c6690f561794498475fa0a239ca3a9c63916751ce65948c368e430154385c30d062a2f62381c0e901b51bce127869b088907763d087eb0eae077236dc06f004917ae00685de8b9b319c5978c38857b0af45b8831d16f90af618b832317b106d602380ea825f06d465e8cff025e3862117c05d054904b6096822f18fa04ec672422f826a383a099c9eb0422276a095c12b045e0af40998c1a81b709fc06d457f9ada35c42948d6a827315fc718412b825604e22e3c5c7063a0c8c61b45c798c20c5c61f457f864636aa0bcc1790791154e66d831d19810bae36282ea89d70e5422942bd89d60af4117451595222a4c32744eb857a302a13dc6db04f5137e22d84591479126600b8a56880b005c4d643df8ce2057a1e9c6bb0e150df630d8fd91dea3b920bbc1cd02ed07ce0f9825e860b19bc28a42e78582317a165ca771356162c2bf8a8a826704d40978c10825704cc0954139913a04f409c402b80562a52109c6d704260b2c6d241f583ea0962109c2d10dad04b66b68c97025a33b20efc193004904ae15e889d025633020e1c1c31c460c3470241c3863a13aa0ddc3e90495047e3478519077500c66ed8d05068a385a006c59f0376149c07388e1001a057c182863304d219bc33180311dd20fa4321851903863a4c7a487e7023e3b141f786e302a1070e0dd873904d200342cf83050a4e00c424a80e702be1c0c31981c3014e0b9c7628d6509be093c54483ca837700342cf874503be057c8b588e10c4214e47a481ba83bf09a42cf87450062003418283e903be054c141837d0c421b2c109864d06f61f5424a86ff1aca101420f847884270df4310859f0e8a003418282830a821234134803107d2077c0a980cf04aa198c3af8f49002a272c7628709195e349c109801706ce20bc4e3437d8b3e1d140068305050609a401883e903be054c331854f054e14643f382690d3a0efc1f786ff080a3592141c6630a720a3c1538c0283bf167c006830504d2077c125853905063daa0efc59f02c2037c0ef4305808a00fc0af42eb8d7e1dca0efc48b156d06ee0538ec4801b198c006410f8dda0ce2006c1bb021e003414181df07a618cc07386490a323a4c1278b4d21de0df20efc1bb021e0034141821f0b62045c2cf866f0a720a3c0ef86850d7e3e32141c6c5051e149a087c59f04d2044c175810f004a01343a285528377043c089859f04d21d140dd8025009a0c120ddc2690e8a) (ReplayFast.packedGroup 6 0xadc6cb421384261732159cdb91bb60acc71e451587d22c4a028c03b017a0142284c6611cc1141612c800d04bd05ae0b5856489f7012488944f18bda3c12269c01b0bc203d429982250c9d119600b8499150e119453244af85860ab4622449d85c61cb2241c7910f2a0ce2163c2c705862072163ce1d058e36ba234c31b1829114e18e8325182110de1868c54880f0d1467e433789a60c7419b43979bee0c4c660423d847a0e5a202c63b0e250f661ec831b062635721eccc8d191d09be1378d710636326a137c3250a11015602a830d04dd0f0e01f85c4821f17c42d7810e873f2dd4532438f8b36186428c84a10dfa23aa1bac017138d0d4600b8eea83bf086c61441998332077a1a0c0a320c10ca602286bf05250c8644685728267446c09942fb8382470a06dc0e301b50be64de846913910b9634e824e856b0094141c0cb183909ee3ca8791005a0ce2132c7850da109861ce8e14836731bc1308c6c827339b4151410982720c7418b8dc881fb12ec07e4033806626ac4d689af121a101412d8657131a3e7c4d082652166183c807861b115e22c44cf8c47114e3ee464e899d0cc21f540ae802d097204143c287a3081a106479f899302fa03ec4c5802508b6033c17d834f049d04161fc87e6806704244ce89ad1cb222bc44d86050ca626bc485890f080a06344c6816f18f216f4019878d020904264d686050ca626bc084899f145e09ea084c265135a194c4d7810913423e7c13d4109935a3964457889b0ca61814210837715b2000c4d7890b121e005c12d898d050605f40b78c790b7a00cc3598105842a39644568ea50ca611cc8cd8c7511ce177408481050f9a1f2c3aa81b285070ddc2108c69173e081c554907a84f710144c641dd88e60772132c40504c9099e2d585910a2e439487383ba84cb26344d789891a7e26b212ec03f1779094e09f83c5021501be5c8806f0dbe35da115c02d0f35076e6998a78809710a4069804b02150686085839f027d061e2668b9a82ef01141414175878e042a0b5c419082227e20b3c017142d052e7f887fe81df094c3a5817681c336947b38dd0817705d418d832116e1020e36c805b8e461c5c222405180ba009201bc093004900a601b805102ce00a2028c0290b5640ac36582690106149c3b287c2806f00dc0288029009a16ac81582690c8e191432185b10be217cc2fa85e700b6141c05d85271dd237ec19384c101c201540a1809509e2114c25791cd17ca09745e240bb805216ac81586430c6a14e405d80ef1ede1f842aa405b806e16ac014902b0b3a13cc2a380510bea052c1e1805a829700a402885b10cfa00a42d5902b0b3a13cc2a385f500b73a0412f8b21045a2b0a028c5ab0b5e433201bc5ab005240ac01b805105ca14e40a54051805200dc2d5902b00a2188429c842505c602ec844825f0e7100de7e4805b006e00a40b5862101de0ddc2e1416b805216ac293902a81070c9c194808282cf1c2429c40ef8b56015439081670f4d016e02d8036817717c42f3859d220d016e01485ab205616c42d791c5071d01462d5816b005100de2d5802920561914271803700a20c7402d4051805218841e48539009a16ac81585b10be2179c0b385450f4e015402887010a0e02a40d0405b805214e402685ab205609a42d885e70e42016c0778aea806f00a405d81870a7216ac5f08bc517b2059c3d3805500a21c0401b41878b5605ae815814b8c8a138a077c54701820094384814281771cac7e440378f722f52014c645068200a401b83c30c6a016601e87e6806f00dc01480590f02021602d8aeb063a2b4a02cc5f30bce00a402c85f109fe141401b87a700aa01242d8904b05b60a943d4805b056a014202dc31b064a2f6202cc02900921afc384828e806f00a4024855104d217c42f380370e4203bc06087fb0296055436d850505ba16a201bc0290aa217c42f380370a0a13fc6f7815501de3eb201bc0290e121e02014c341010a0efc2fa80371d0200a41dc86470c8a01643fa805508a62f145e08ddf086e26f202cc0290fe100de0148037165a016419687e880b3021401480370d9217c42f985e70e5a16cc16d84ff17121d8c5ee86ed00a20d4402a4037805200dc5ec8721064a1fd45694037805200dc02a87f50fe100de2688341010a00a41df83b9072209a42d28265030e37ec5e28b2d151e2f345e08bd9160605ac01b8483086e1abc05d82f910aa219475b87f904ce0dd424e849b00b601641ec87790b6e16d4292822b0c61061e17b824e80530d0404283bf077209a432386450b62076c13d805508a600a46fd81870e16098c3df840709f60d0402a83b90aa2145421b8be917de2c1c5f58529026a269a28ac34100aa1c2c13186450c8e0ee42298a0306ca268212ec5f10be617d42f38437067e2c5c12e8b0a880f09a46fd8407067e2c5a203c407067e2c1a203c5f10be617d42f3843704ba0cfc585425d859e280a0c3c30d065900a63228647068202141dc827b08a601540ed8029077e16ac2f985f515ae2b6c55e87a7086e098c5318a03030e097416789bd080e2ba404a89d484f7076c1a08029010a0efc36485f10be6179c3fa8adb157a09ec5758051065234d439684ff05b60ad63b186ec84f72b8401b834109a216bc2f885e7063a1abc13182b509fe2b9413d852915da126c3dd8a1e856b))))) (q (q (q (ReplayFast.packedGroup 6 0x14420d9c1b318d50afe2f0854e857b136c0ec40bb8ebe275c05d8732856310b4131842a84d716ac01d859d0f050416330802d0209094e1ce848680cf09ac004801300ce1252112cf3d0afa39dc45741f583a6026a0eac32b04da02f40b382f5050a051c0288bb71b36087c1d48237201a2eec559819110522eaa0e1c2e9085906d604f820e83371f5439241738ee6164c1274163829203b207ac2dd09a501be15882ef02cd01b63a2819b0c9a01b4519892f0b360af4310406d83361904323863b03a2111403682f90a4901b60e8806f03a2066c0da81c30c761934023836d088a03d403682bf037903d611182550d3101be29d844480db07440cd8547036a07540e1863b0c9a011c1b683011b4e059c05f806d02e60dbc2e3816303ea0b1c191831d19ea0d7c6d8406d8ee61114320864701ea08941ca844706de094c3cf816300de080c370806d0efa38ea07ac4450c82191c31d80f48603111432586410c8e10120eac1d1088a14ec0da819b0c9619342a381d50bd90be611180f4836b066c05f81b483a314e4310819b0a8e011c326864b03a2075478e81c702a6124428241d58ee60cbc7a4846683a302fc07541c38d16153416a419b8e8a066c0e886210be2000c0e185430a7a193c184824e8387066c47081d10c42070c0ea8709057b3d2476241d5833623843b981d10c42000c2f8804d0d96066c127872318820c020e8c19b125d070e0cd85390386151449741c38a72066c0e189d7125e02ec29f41c38a72066c3af88e10faa170a0cdc19b0a96153462182bd038614cc22241c38a9a066c2a58c43057a00343ea8533036f11f401581c283370af40db82690d960dec2a3854d057a06dc29c8f6f03aa188437f82f90dca1b8c858868d0e62118420f8425077e066c0e844618fb60cda17cc1b70a721bfc2a3854d0ee507560db8f6f036e14e43658269057a075437f837a83ab06dc2f785390d96188413482bd0a9a15042a3877306f61d4487387d50fb60cdc20f842508f211ec0e18d79073e0be407b80330b9a0754533846114b11736530846114a506de2a68047036d0af62a685cd057a17c62d580291d8917362a685410a96193c00186210e350eb61d68d51075e34621d6c3ad075634720e5c1cb1a45162e00b8a868b07098c20f83ce85770aec0b342118422140c0ec447b890211ec0e1455181520762270c26302cd079611181e485930b240b3417b82f61cf2269cbaf09c21b8435f833887fb3d0479d41198d160464222824f04fe03b425f86630b62087c1fe4351802e3b6a03cc16706a201e21fcc67503790c661eb892e85130a2436641d994e217344f281d914e2195c2e689e5063229747cf8a72863329c42e689e50cae29cc85988ad1d560c6460389be863329c42e689e50cae29cc85988ad042a0fe418c8ea5043a43b48cd84730bc2269453680f709a6239a18cc319147e0ddc53885cd13ca195c53990b3115a3a9410a8ed3164a117c32588e7235e0874876875101ee269476a8a6c87f30c6451f8f79177610840e2837714e217344f2865714e642cc4568ea5042a256c0d586dd0d820094226821d21da466c59289a514da03dc764431994e217344f2865714e642cc45888a70c1e256c514846b137e29bc3ea8661005a12e4624810507f21e143d18419141e2e840be816f08b6033c01c824e82cf0c644da8167139e285c50c900f13f2231c457889b115a195c7cf8a03042a154450a8f6d13e610841bb8ea521da11cc8a1919b1426239c4c980f70ea223542f884c88aa3059c4e78a170cae28647cf8a030faa231c4568ea5201e27e418c89b5042a249c25c8661005a041424190ed08e6450c8cd8a1311ce264c07b851d09a71d4476a431982ce273c50b81d301360fdc07f8992850b00ec01f892e84232c8c6d084dd0631076e0ed858b1fa504ce00b8a7881df1adc18186971afa1c6c2a8858305fe14cc085892f057a134c31d86050292055c3b986ef01de3afc14281a281df042c3c78399081a11046d380ef042204ca269c5e109a6193c85a84470731181635b81bc8b7b198437845578bc2155a295c26904da1332116c52b045a16f2130c2611c4d07de66f831d198d061e7f681870331079e0fb873703ce1baa2fec215132d17b622d810a8bcf1ee409744378bce10dc63045e7862a0c7462545dd88a631822a9c5dd064a154a2eece310636336a2e6c01714e116de00b8a7e899b1d1457f85b684f73c3c13d842884571a14348822a80d71334301806b0dd9132e28b84cb023643ea2dcc5fd122516de29384448b6b09ac14e83ee8b4b2eec1b745558aaa193a2cec61b1f2109de3588dbb04ed00de5dd80368493031c1248443028915ee2f08e6a8923167c13480e501be12447878ec489230cbc38488911d7212440c888588acb19844fa8d2700061d2441f45558be6043a25bc745007a011407980bf206e000c7c98a2304d21cfc01487092052029c2d08c4110f218b4262837a833715447b7819b04be071a0cdcf930aaa1544022857b0d3602fc7708f930aca07cc061866f04d2188429c86cb033612dc3848eb9005213141dd456583823e4c2a880450aca188429c854b0d9612445fa84b68acb3e4c2aac2a71eb91546222892f1f2603042998f5c8a4b09640de4175949a05d228cc61b210e0db2161ca8314fa15f453b42b78586) (ReplayFast.packedGroup 6 0x9c629586a2842309bc138874104e61d1407980450ed61dbc10842738ede20c2138c26f042609bc25b8b0e84df09bc0088ac507b21ce43994265814e1cb210cc0a30e590536281814d03b1084e06086b68387090c122835c829b053409e831318a1053666c83131c1904ee1dc85d08093004418487e680231f943308663027640ac0088049038605340ec81bb09ae04da0ddc307063614320a6c663002204ec330902b0fca012407a81bb0c6e070c137814d0af2029c39686850d0e2dec7c641c38fca198c008813b0cc240ac02480f503762c9c0a981c681eb15e428181d9040a2c9c18a84ce80931f943308663027640ac13480110b6601240ec80f50386081609b84d903e717742298468826f04dc18d83251c59070e2d98045164e1aa421b876509b20bbc18e8600809304ec0dd86610cc640ac814813b0b661afc0dd87e50cc2198c81580110af216a4147824f02be01243f1836d09aa0b0a0ddc7e50cc2198c09d902b002215e40198f930322076419187e30c3a06ec2d986bf0a02130c16587090cb213520ddc033032207647c9857920560c8c30e84ff0986076a0c8c58d0b1229e209dc7e50cc224bc04c8445018203ba008c011019e1f9449780110fca1f8c3308663205604ec3b8819106360c9413981d90b423aba0c8c7711d5e168419281d906362efc14386f905c6059a09dc7e50022033c2a940118cc6004409d87e5021104ee3318f9302ae1f9433181bd164e071a084c109164e04ea008c6610cc61f94497902b002204de65f831d19ad004633081910fca154c2d0892b0cc619441a88edb0d0219cc00888af026e311c0be898a832300cc3f285530646074c33086630fca24bc81587e303ee1dc40c8836319890646497831d197e330c3dc8cbd0bda0ec41de8cbb0742321209eccd51826336428182bc82770b7c58241378cc204dc09d8017150504ee09b87e304b2198422c8a6308b6291479c866115a104de3f186610cc61f94497902b09a904d60b3817d04c901a62cd848480bb00cc6ab825b04be04dc6f2813b026a04f46558cf7188a090c05e869500760ea402e81f31e1a01a42918527004a34ac6ed8de9074a042c5f9849903221d946f584150e1e059c13b82631b3106466f386fb059e059a09bc03304b6097c3b881c11bce1dbc3458de9063a04dc1b2816716d609fc0c88cf706ba04c40498c44832302f45b587370df609fc695810b01da0e941cd83af0b22376c6ec8ded1a06108c1da41379bd20c74019892f195604dc62281f31e1a34ac6ed83a5059e1384085415581ce05546cc83271b9e0cfc67b81491aad05566228271095e01bc0b387090e0a07648108de309b21dc46f240e3898e315c5cd842a8163339421c8d5d0ed20d5c6b9408d986233cc6ba40718d061a74222406385c6288a02dc2f502ce084c16986d705ce30f2017c05b0eca026449780e700b6433c01783a902aa11140608f7f0d16026c031907f07ea0b840ec848b13ce27b42bf858719da0d146ac4063805e24bc0aa809b0132039c02d90cf0dde11140608f7f0d16000c03887850d7602340488fc50fb63d2430f878900c62d645b28b5f0a52279a046c167013624bc07383a902aa11140608f7f01c61a2c1eb80b1091613d44f389ed13d215fc307857d1e7a352c45882c122a501c604d86ef01ce0ea40aa8f7f01c6000c03883d7016216c424580d309de13d427e89e713da27a420681c30caa15f464583c1236d01c604d8071002a02442b781d91f5e06ec4f389ed13d219544598e9880b724bc04c80e70752055422280c11efe038c3458773011a016a080c2ed059102361f485151101016e4978155005e026c3b9805b0132039c1d4844501823dfc0468d4b19da363c6b68345058a35640b380611cce0dcc2da8100811b27b404c892f01ce279c02d844501821a2c2c3857d03b227a4013901f0c6e0fbc2f1402f925e0264073844501821a2c2d280a5005e086481086870db100be222892f018202640738f7f075205543458489032216c41a080e3011a0c440df80a50b4a000c42183c5079a08141e9802e843324bc04c80e7075211140608f7f02aa1a2c2448ab30b4a00bc49780e7075211140608f7f0d16038c04683110682209c05281d9088a24bc060834102ce05547bf801113ce27b42c3857f1ab20ab46a54099925e111404c85c7018211ec39a40e1888a24bc0608f930e2a197c2024099888a0264036831701c207642f085d881c3136c26c83310ee2042204cc92f07f201c44978445018203cc02383170abe3e4c08484d903b240a428186ef0a6a02647d4861d0ba611fc2808da7043211c420688c717ae183c7d2409982ce0264038852504f210b48e682b701c111ee0a981bc862f2e8c18e8ba3062e371a233c4db05de0c3418e8e0a862b137426b8c73062a313a01bc09f006d118603685de84e709cc71a44479c52136c71741a188560682202d0b704be06f21b7c37513610db62c9857a86bf01b4763432f8cc614cc3f3432b84b609ba191c25f04dd014e1df805284a7309c6119097186230bc388825282b7056c6068032828f051c1e7420184021e0a188c1c1058d0c0600889ea85f3004c05e82c6828f0fb41e64063828e122c01d866f01ba0f5c1f486d300c50bc641f83110fba3942177c2f11c590ba620f8bfc85bb1bfc19c42c78916)) (q (ReplayFast.packedGroup 6 0xde053820e8063002c01e4005801600f400240119d16477a002cec720561b2c13480410016001400880a701220a4469d83d68023001476380410d963104815801100621f6c12b8619194500c676380110066001427680410d96310469b906107523c0406185710fb6076c5ce4011800a3b1c27680410d96310469b902b04d2433c00587e723be18fc1bd80370c321fcc135817104c626da002cec72056186402086cb188234dc2f88269219e093c00880a71ebe0a443f38e6d00a634ec3e4864906f608bc5bd816100761dcc12c8005060a119423c80308077059c20e91cd13860c144e481dd1361004676384ed00821b2c6208d37205617c4867801119f23d7c04b803b0f3200cc127810b04be106c0968375023900ee019824f025e08bc0cd824f018e1dcc08e86b5043e2c62008c61904d2002c3f391df0c7e0dec008819f02e242c401bc6e30ee50046019805304c6409c3c1812f0f5e4732005c03b007e0114191803f008a24bc00885390d96002c14287190f0d004601f8045049e00442ab803f008a24bc0058047093a2be4142829300060a3c2d981bb010a093c345803b00220c8c04987b900921f6c2bb813b050600dc2d183cb0655012675781f6808f00fc022892f0d9200fc0248045808a0304005803b0e690116005803f050a00ec00884450e4216cc0228f9301d6074428d85d91ca236dc3ed82e3066d011601f80110c7e000c022403f807e011c2e1403f80ca1dbc038875f0d8a002c01f828f00761d1401981910aa20152023c04700ca0b5400580110faa013c01f80990176004c05f84eb0276468a05fc2270786000c362803f051e0b6c16a871d019a193c2f98763021d02ee02786c5001600fc14783c300ca0b5401b86b700ca00ec02a4099809e1b14005803f051e0f0c03282d50076026405d803700a902ee04c806500761f84546800b008e08f43d6804f07861b14001849d0faa00cc00882270c9e03242f340998016013c1e180030d8a00fc14782db0faa011c03282d500221adc06580be80e30e5c18d830d1965011e032800b0022011a031c7dd11c1015612f83d8808b1a743f3400b801602ec01d8011008a143c04c84450e361f6c06080ef01c217043864045801602ec00880df008a015431f800300e21f9a02ac0bb0016037c21b8721007600447c986f31ca21a2c3e887d300aa133c32481d10bb2119c0ec4045808a00ec398806281bf002c01d8f6e801702ec0088085125e093c2f083090fce1b2406f800b01960a4c001864e81bf24bc008824f06121f9c2bb85e100760c0c17f869706461c6486682070b5a096c1118d268177037c027c7450022013c05d40df8ed61d1401d80330ede019409580df20561c6412f867107b1037e019850301be0c6c0a5813c80cb1d14027cf930077013c3b5803a808f16cc05d403b809e00ec032815702a603943a0854d008e1b0c43c830f0bee1314351801106f61aaa072c03b00ca054c0ab80df061a140c0ec804f01ca03cc07a84d9157e383207acabf1c1103ce0a9830d066903960a9830d02ae140c0ec80e509ae137455f8c4e81cb054c0ab8abf18a1037e28181d901be03942238c5c81cb135c26e8c5a81bf140c07281d880cb019400880bb009d019602786c501be099406f8029009e1b1416a803b00221f743f087450b42097428184f102be1714147902b0006019469d86190c9e032465740658006090c12c861d084a01940bc40df809e1dbc079804f0fc21b1406f8a8d01ea12743dc84630bd1042612081c281eb03cc06f81d909f213741af814c81bf013c3ee82d50076004406f83de81cb38bc0728c5e81e7004401d804f05aa1f7411e80df0ede0f7a072c4d91c55037e36283c304322dcc00182590d6e088405fc6c50e3a03343b08554809f013c49780e50d92037c05f85a102e609740af80a7051d02fe072804f01be24bc05f828d0c4240a205fc04f125e16cc072801101be1f6c2bb80bf049e021401d8003077e1e6481580f302be0db4677864f0486096430e8d4281e7168406fc04f125e02fc01d81d91d8e04dc06f81bb0b6608143b8855281cb013c024c049049d037e26b84db0aa605640f940bf809e01b48b5404f8076055c0a9804f01ca02fc222817701be03cc006844505ca1f6c09d868b036e13ac22582e908fd03ce02780bf088a004407940df817e1114027801101be03ce736800d036d037e06f80bf088a0ca4345879300a9037e05f804f0fa61d9431240bf809e037c01d81570d16004419780bf0d3a1e4c079806d00aa1c9c2a740f3809e14ec6b240bf809e1184008804f0076055c15f404f8076054c0ab8011021202fc0608533164e03cc2af87e70132171c023831709b20764027874c817f004422280450e4200ec0a986a100c6137c00186ab0fa21f4c0ab81090d161f6c02a80f5066e014c81540558d7e0b742d4403b807601540e34063888a1a2c00887d51cda04ec2754055807609bc02a8b27037901562cf8063007609bc02a8099002217840e8854e80c700ec0e3405584de039401d80df00c6015419740638076004422282e51cda137a02ac5d1037900ee3a2826f042200ec079823b04261b1451180a70b66018c6da90370006086405f80c30d421a9c34a827100221f743f08e510aca17d48c382c700aa0c02109c01105e1084613782130421) (q (ReplayFast.packedGroup 6 0x56c00a856b018a08a200cc04d0d9631042f887db1ca10046815804d0d963104002805300023b1c30c85f104d2002c1ed831f086600447e3837b070a0d3c3f340059d8e001400c87091ebd006602686cb18820064005805880333b1c00282690fa61f441ee400584d21b2c815804d18823b1c30c85f1000600147af87990fc21f6c179801910c6141c2788143090617dc00d8e51195e1dcc2fb85ff1d060e544a1821f0a5a3a1a00dc3ff049d006600180051ebe0bcc3ed87e120561e6413486cb009a31047638619000217c400584e900321da400d887d053a0a6c241802f0c063c5c31e87290b420c9c785803304ae3032017c5fb078207240e68e5104b2005200dc7db0c32168412f8b530035006617986e90032120a00dc03304be328c37a401985e617e43ed87e10c3233342d0825f1946056c785824e800b09a4365804d1882000c00280310fce0dec37482f305750016815804d0d96310476380010be2000c005803d0009003e095815f006500168ef82690c32002c3f38e6d0c7e1f441bd83b7098a218c3f98171000a0c9c2d080331c92004412f826302ce02c4129813105a20b3468440058c32218c2d0876900d6097c00a4001800601342f8902b1d8e1b2c6208005001e477c30c82690002083427385fb037e00940178019049d000601d804d20563b1c3658c411e1e065430c80010bee31dc87b4001800609a402686cb0be240ac7638c411e1e065400291df001e00ec000824f0f22186489f80410e46208c00d4041800609a402686cb0be240ac7638c411e1e065400291df001e00ec4b782d9000207bc30c913f0ee613a474a877d0d1e093c30c87db05063d5c63b852113ea096c08482431721006e14c84828003000405e81628003002c19381ef1e1e065416c91df12de003c30c913f0556074c26882691722010400d80450906201c0948fa902ae3ae42fb87731d060e5423f848118320004408887b049a011c67d815504ea0cec20340479c020cec6f240458c32218c0ab80ec8083002c01283d71e02030c87b87db13e900ee001804d20563b1c3658c41000a003c30c91df04d223e45e38209002a00663ed8518802b093c152815a801f1f848ef4005a0563c3c02686cb188206547638709000a40ac1ed8f0f009a1b2c6208195009a1b2c62085f104d2002c01e87e70c7e079c1bd4005a056064c1ed8f0f009a1b2c62081951d8e186413480030016001400980fb09f60b640718caf1bae016430c80fb1e1e038c3ea87250fba093a002d02b1e1e01343658c41032a3b1c7cb83db055613442f882690006002c0cc800509f607ac007832d01ba42a417c81390fce39b4019808d08ee120431f87d106f613140fe88230366042c130839d0262339a007c00b02b6031c01e824e800b09a481581991e1e01343658c41032a3b1c30c80031cfe17ec002800f02b60314750400f9cfe3f7c13487d30faa1f441c382fb00563efc2d089dd006500168158ec70c32000c7ef8e7f04d20664787804d0d9631040ca8f9707b6002c19680dd2152030c28c8e6d0fa61f4417d802b070e0bcc880867f19d1000e020800500061b2c8158ec718823c3c054819480070014867804100060f6c3638bd118821ff427984f709da1f6c3f080a51e1e0084054816700660254007801504162e3413d822b1fde282c0ed9010802b16ac2fd8519037e0ad40f1400f814a3c3c01080a902ce16ac04a81ed03fe43dc12d82011946042c08481e3027e106432787270906203444686e308820acc13e83ab1b2e0d6c6e04003800a003c7878fd51f920014007800303e207a41e74003800a01040078f0f096602a40b387fd0d121a1400190cf02a21ec45058421055e051a007c00b007a00840028041001e0054052809520c200940f185b100321f9c62080a90d120d5402580d303f2172200ccfaf0c7218fc3ea8144802b00146c08661166e005444c400f8016003c06e892e801f0014005800f036a36da007c0410036001400781a703f2198400ac13902e9003e00580410036001444c87fd0d12042c4028399071a0e2c1f387d507c90016867804100160014018800f002a1ff425986890d8e068c00c81a3088a14dc3cf4019803200ec7bf892e8077029c022401984be0eb40854015801e00148678019002a00ec0a9804582ce10bc580403b800a00c449740158032059c33085ab001e00c400290cf0016370c059859d1f96458c2e5801500be018421981e3136e1e442178a9b0f3a00e47e381a0803300c400280410016006410740379946201c3ed89b6805f1f6c14140198cc2003c0108031000a010400580a7011e12d45e8837f07ae1a2473681530216034c6a383b30759003e01880050082002c001800f096a2f446c080af1f5e16ac33087d5005e02b4723814503c5003e0018031000a010400584f709da003c31a866118821e5c00c8037085a00fc1e68a2b005e02aa007c031000a0104005800f0ffa00ec0228037085901160208005006213dc276800f0ffa00ec3cb87e70c8a000c20f803f079a00bc5158fca807f0fb41f5403b8f2e006600c83c6801f13dc0018031000a433c2d585cb1e921e643ea87d1001e12ac75890c906f63f1c1fd8100801f00c47a48d3b0b9616ac27b8003000a01040058037001e0244222826d0631003e020800b001e1e0c21687af06f5) (ReplayFast.packedGroup 6 0x6e12d8d5716aa0a82001c001174a059c14b80a10b1610043d5846f00660d94001823700361d44434400380022e940b380a1080200cc1b281c1052e130c2ca8ccd0c3a04cc06b800307ba27ec2d78f17004236346534003943a000c7ee4021801600f4737901f0eb618dc324877d0fcd005624c89de802300442c58a8714b227bc3068f1a802300543098011093200040508401001600cc00b866d09a2008423c8223007a1f540458079005e06d4049826302163954541861b13ea142428f8198805f028420080330446022c09980d702961f5401e852f0932070400b866d005e042c72a8a830b56186c624866113ea0df4241818f194612d485b851f0dfe1bac127813d1b9a061a017c42504c61b543a182dd05e900860008011014210040198499038219b4268800b007a01e401087030b22145c26583931b7e12fc0e190e70b62022c03d83ba8043002c01e800101421004019849908de1eac099814b01ae00843b8876902660284200803301ae002c155803d0932005c336802f0ace046c01a8fcf006e1f5408c89f515063b6c2588e5519a2042c193842503aa1bea01bca6508ae042c212826302f500d605080170446090c532840f0063115c085402f9e8202e43258009013e09fc880806e8043070470f8cd30f8e00843f78e4512061d941b988a71bca0cec0178e0115622202017c7370df634f4213810a80431d441a3908b0ee615b402e4011800211fc01089df123a24844f687ab08de195c306800b007a00bc4f3885f0b0e1ecc82088fd02ce1d443e5803104b6166405190db1c3e1bbc1a6816d00223432018cd871b161dc45558d88805f002c2c886930066096c2c68d86804311fc0108a570c2600c453c8035005e00ca01ac1b90f5611cc07f81250c2a12ec35e403188e6148c017803304b6035c07f8ce90302324a017c59912f60854005803d00fe17542e786150bca059c3e48a650ea212ec06d801f21b615d437f8705022a0502010c473042a195c30684e50fee268c019800b0d2622b4528859901122ec200aca7f0b6e294c30689a313d10006000858b005d000601780170cd2000424c8375014216dc0d887ab08de00540198117001600f41c486170042240c3f787eb0ea2189c86d88d50dde03f2010c00b007a166408b88a71de23bdc72d84130f0a059c06d8dbf08f239b43308020802b04a412f802f06ea126423787ab0362005c4be8979001600f41c480150c2e208424f8f2d1d5623d455683e10fde1f045958777068e3882000c02f06ea00bc00b8a570eae00bc00b87ab08de1fbc4818905114e3bc477b88950826059c005801516562ab401986ef052a17ac099830b03b240a4053800100dd00be017809b006603fc01889bb07ee295a018c09b006603fc0dc8fc318e220d44e38ef1002b005482c81d8805f277c4f6891d124226c40bf89ee8043074c8168366803703dc0818e710b6d006672a810a802b185c0f0902d146205f48e88a828023103420890fd04c6276a002c45f001600140c4846d14b1001e0028233000e00ac7d08007118e22b475291af11ce1d4407b823308fa0874086834d006629842cc832100ad001e3d084211ef2071446388b1114e22b4005803d0c1e08cc3ea818917760ddc22f81ab0d821b74473844d0ea21d4c4558e6d0c8e192c3c280110e521ef42c7800706721bbc01284c90f5e0a7c37640058216001411a8bd7001600843078233118e11ac4588ad1114e198437887850f221cbc3e087bd14b205ac239800b0dde25244a68a59118e22c445388ad042a00f43078233033a239c3e587510ee615e421388ef019e093c23f82fd0112124a002c10b000a0054463846b115a298c0fd8a84802b002c01e860f118e085423588ad11622a1475288a708e60874876919b0f42239c0198a7d01ee1d442cc90db0ae61bbc31b877f0f790016005803d0c1e08cc330802d000a1f5425c86f1015e00e40088ba10d590046005803d02fa05bc067824e801f1e842fe4005805a186c330800b007a042c0108449000a1e1485788990fce0a8c1bd86cb01f1001601686610b56002c01e810b0042183c11988c708ae22b44578a671d4a311c3d184270832262c0b380cf174215a412782a3050219ac015837b0bf246bc14180f70332024c2dc4001809a001481586cb1882014c8898e9300023b1c30c82690006002c158800f0972004404380350c82089c1ca83c1214d00460058039098a218c3b49016801f0014005800105620f44815804d0d9631040298e9305b20aac8898ec70c321344001800f0cde17dc12c850716922d8c54c8fcd007a1da44268b6716d221ec500400f800a002c00082b1205601343658c4100a63a4c16c91131d8e18642f88269000600448ef879100320dec1a7801b001e050c5c890a71bae0fcc84c85a10066097c09189dd002e0e7a007c00304d201342f8902b1d8e1b2c6208001000a014c889800b056200641bd801123be120c3c8834f0c32123400a84c309d2003c0678e51006e009404d802f13da0dbc4f389e90c221954112402f843e3a0c3b9400f849e003c1418727054a02dc1e58126802b1864283803f0b4200cc651825f181a00541e58bb28037073c0174019a05601343658c410022477c00280531d26444c0008ec70c3217c41348003098a405c1828fc704b20f040e781c90032)))) (q (q (ReplayFast.packedGroup 6 0x2600580a10006005c53f8001022e3d3c53280311ef2002408b802711921cec28e83388013000400b800314fe045c7a78a6500623de400580a1004e1d6439d8338800700042ad80030066040c00c800908be00340918efb048e073400b858b08ea1d5c53287cf0fda060c4808903120a04cc44d88a7112a11642b1852703b2198c3f3838f0f0a2a0c3048c7b0f46196c2df89c7081a3ed2006c00908be006400180330206000400680170142162c23a875714ca1f3c3f681831202240c48281331136229c44a84590ac6149c0ec800f1a2a198c3f3838f0cf61e1454188cd0f4218243de865b1d6e16fc2dd86a50316126a007c00d0012117c2c580030066005c000847514ca1f3c0c1813302061d5c3f68905112a158c0ec859b12021164293889b01420734337855b0eca020c12e8029001e097c122861d1f8e047c3ae400f8b36149c050801704960b1c3258f6b0cee123454187a50c16271a006c00908be000c019810304b600443b48ced0b0a27b40078a868013000c01981030ab60004004801304b633a40068ce506ca0cf41a1816719c6338414e8af48027002400180330206000400b858b1b663d047a78757044229941cf8d111cce100c22b8d0105ae042c1b284e080130064001855b024600bc12180090876114401a4009805e006c001855b0246090c12f858b0eae005c77d8d03003200cc000800900261e8401a81e5089e1144085838308b60bf401b810505722a0c0d38a7901da322201bc22b09062a0c0d38ea31ffa06341d18d24806b000c2ad81230b1600bc00d824304be1d5c00b8001039a19bc77d8019006629941cf87cf066611645ff818303b2115c099861d09c6042c08f8fc707dd00be001855b0246162c3ab801700020734019810316863974557864b14ca0e7c09087cf0fda060c48089050266226c44a84590ac6149c0ec859b0cee3dac541848d0c16271c73c84211949006e001855b0246090c00d8e9d00ce2734841824e8037000c2ad81230486097c2c58017000207343378efb1a060064019801b15ea1d74228869714ca0e7c3e78183026600bc2f9811e805f102420584210719006e12f81cd0cde1a1434887af0dca102420584211d2a042c1c686350bae0f8a00cc0030066040c2ad80010c9a006438f875d1e661b9c372801b005e048c0e68b43081242c4101825e805f0ff412d8ce119d20d0c672401b8032156c38f875d0dce192431f86450c72000c01981030036096c091847d0886035200dc45f0032156c38f875d0dca3ccc3a886490f92000c01981030002073400b858b2162348c0c18901120a04cc005889b112a158c0ec861d0cee17644e38d4d15050066001801904b6005c00d87d5073d006e32680030032096c12f801b1e82162c3ab80a10002071432487c90c7e191431c80330206348c0c18905026622542b181d90c3a3f1c01787d706d2128c034402f8b361c9426682eb06f5006e001801904b6162c3ab80a1002e097c3e480330206156c000845f204611d46918a65120a115c44a87d30fa21f6c08585631a2e10840ec8d0b07ba1ee468940198c9a19243e48639000600cc081855b0002006422f801b0246340c77d80170b1639743ab8d230306299448089050266226c44a84590ac6149c0ec859b0e8e19dc153908300a22a0c246860b138e18745dc401b80020944008c0030066040c2ad8cf10eae00443db4019800600cc2ad80011686048c006c10319e2006c6744003805e003432b800303b243844568eab1126160425e855b0eae15842ae8f61021a18ac00a81cb0b3e00d2006ca8700322a1c01b800d14f100de543800303b2156c000852303ae29947a7869f1cba05241ba82230cde002c01e87d504f2093c08587a10075000e2ad8001001600f4345802f0f42000c0068a79001e27b4337803704aa0dd401c87d504f211d4111810b08a200ee7838cef13ea2a0a01cc00f13da002c01e800114ca0e7c10d87cf0cce2a0c2d586190b96115c182837b1e92042a01bc001000600bc00789ed039a16840068a790cba002c01e868b1cba0274532839f04361f3c2ed80f702220b1a006c00b0bbe003400c4003805e1e842d08657006e000c44d8836806f195c3ab855b0afa041c46d803586920d4c1ac8e331bee27346ea4003802e000c005803d0d1616841c7863301ce198c154848d00c63c9c3f3402f8b162a1c4f7860f021a026c3fb88ad1d4a008649a8005a35e00145334019801e27b200ac13313cd000e00789e68003008400a80010cae005c0018a0513de3b0401a400180420054001800112f627b4543846f006a240c48288a710ae00640b3836100661ecc0ec81a90852430a00cc001004227b40e0897b002a00640198255014630b47428113091e2a0c72a810b0ef608e40d640198006008400a8a8708de00d4482889513da00040b28939026607642cd80a90e12140c75c806d09423a1c54186f7003100860018215021a00840dc846d047e20ec484802f150e00d63ab8d0e805f01cc00140218006003c52c401b86963392008c0b5150d000e00881d9000629fc2db8a531502403c4f4400380022e940018233042a11fc00d8a5714b2195c239821d216600cc45683f117c6022470d88e680372e9403f8166800700045d281670cda187400a8297000627b423f89ef140a105400d80d10515) (ReplayFast.packedGroup 5 0x11cc4bd82150012002c00388151056225c009803304b603fc7a28ecf1076299448487d5002e1fbc7a68a830ea2188c7b68dbd148e29e421086291e8e059c1b2801c8027001c41588e9001600f4000800f00220714002801b0f4211cc4bd82150d26166453c865d00261d443ac875b0fde241c41c919b01ee007c3de87c50f0a1d9414580191ef23c3c19c84b10511007e0028011001e085400480010dde0a2c0ec86f902ce108c051874f00b6033c1318231084e291a009c00f0b32002c01e800100220714002801b21b61bbc009401b92f6184c30481d9094a2a0a009c00b000a25ec008800f00021ef43e28785081a105c0098019874e291a009c00b0d722acc2894007801600f43d08473000a25ec008800f000207ec8a188e717c62994019875101ee14bc00b8693004e166473790db150629e42b981d90dde2f7c31b8435148d00160088001000e00440078001130600142108a4908d60062002c00b0cae004400782150012000446388af1162226c445800500661a4c53d801301ee006c5248f0f00462a140ec81691582161c0a7817d0f0a098c1e4816706ee1be401590d70e0d006e46388af1136260c008800f00020e447b68019950a036400bc02d00161f5425c80af0a5e0ce2009c8c7115a3a940108010800b231c4568ea5002203fc03a80048023026c0198011207608744e44011950e271c0d7809b006603fc69688351de220b40b3883b121220cc44d8043148e185c000847317da3d34532862300161b3c3148366801f000c53f8001001e270c0038a80801f000c53f800907ee07d433f400d84363d9406780768013002c0508003002e29fc00081cd0b1619a400480330f42004413c8a6504361f3c7a589011206226c445800d001e367c7878a830b4e196c40c850b203e07640098a790c0e453447181348027002c01e859109961304774400f801600f412f800f049604cc31d864d1f5e39c47c084ad1e9222d2006c58b0f42005c000800314fe0024008827914ca3d2c480889b10e6311c48187cf04360e7c01986690016028400689c704be004c53c8f47034a05f454187990a92160c0ec808102cd004e08d800b007a00cc33785910a2e198c0788f811dd2076480a80e9098201f41c985b106f2092484b400d802e09e4532821b001602842108d9f1e1e003425f8a8303b20f5436e86b906d61e1421f914d05ee133409940118b161e8400580a1002e042c0188a651cba3d3c23a82230faa007c297905b04be046c0458381004a29e40ae865d150606343c58e7d1ffa085c0b3840d0dde065c04f82f4801f005c4e3825f034a092c54187991f5d00366cf85d3097d)) (q (ReplayFast.packedGroup 4 0xc4f4800704b20dbc77f8611115e311c44d800b0022003c4f081df002627ac3058f65091a003400a86811d9a0694298822d1006165c21e8d9120aa358a009c00500120044005800313d219b448f80130a4e3ebc13340138012003c0ef801100023de4005800513da001c1b78eff115e311c48f800313d2005400985cb0a9212a422a817d0f5e3d1c25380328027001400a8009001e27844f6865703b2161c73d89ee801f004400585bd000a1f540098015001e18bc00083770862002c00489ed000e0dbc77f88af1136311c30882590722195c00189e907a227ac512860b1eca1dd4340845d1d9a08b443b859710ca0dc46bd4011801200144f6800706de3bfc457889b0f0a1e6400840138016002400289ed000e0dbc77f88af1136149c7ad8f490f0a004663d89ea801f00040048005001627b4003836f1dfe22c445388af113622b475586110cae1b3c00789eb083a18a40b3400f801627bc7a687a3007a117c3c28faf1ee9001e0028009000210844f68657123e000c4f489ef000e3dc44f08bbb06ee41ec0058f7903561b0436e852f004a0a7c19c4007800a00244f689ef000210840e28657123e000c4f48f7113c22eec1bb800b1ef21f5436086dd089a22ac3a986470a5e125c21a4005800a2a1c000800f00220714002801b0f42) (q (ReplayFast.packedGroup 1 0x276c48f89ed000627a4000801706de3bfc0c288b1114e3bc43bf8678801b001400489eb000a002400389db031a15644f64007801200144f686570cca) (ReplayFast.packedGroup 0 0x5001200044f689e11ea627ba000c00d0cc2002c0028009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33170 : (runProg 6 (evenMask 217) (s33170,get4 s33170 0) p33170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h32 h60 h64 h78 h87 h88 h120 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s33170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z609,(R Z5362 u127 127),Z609,Z609⟩,⟨Z1407,Z6620,Z1407,Z1407⟩,⟨(R u107 Z2240 107),Z7606,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z161,Z3637,Z161,Z161⟩,⟨Z922,(R (R (R Z5773 u32 32) u96 96) u127 127),Z922,Z922⟩,⟨(R (R Z1624 u87 87) u127 127),Z6891,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u49 Z2502 49)⟩,⟨⟨Z309,Z3882,Z309,Z309⟩,⟨(R Z1090 u87 87),Z6120,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1885,(R Z7110 u88 88),Z1885,Z1885⟩,Z2664⟩,⟨⟨(R u14 Z466 14),(R (R (R Z4585 u32 32) u96 96) u127 127),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1292,Z6338,Z1292,Z1292⟩,⟨Z2054,(R Z7356 u16 16),Z2054,Z2054⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 Z659 109),(R Z5407 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1442,Z6758,Z1442,Z1442⟩,⟨(R u45 Z2299 45),(R Z7662 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3719,Z182,Z182⟩,⟨(R Z983 u87 87),Z5980,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1768,(R Z6934 u88 88),Z1768,Z1768⟩,(R u113 Z2521 113)⟩,⟨⟨(R Z349 u87 87),(R (R Z4215 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1112 30),(R Z6170 u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1939,Z7192,Z1939,Z1939⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z507 u78 78),(R (R Z4849 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1317,(R Z6402 u88 88),Z1317,Z1317⟩,⟨(R u120 Z2094 120),Z7418,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z751,(R (R Z5609 u32 32) u96 96),Z751,Z751⟩,⟨Z1503,(R Z6794 u88 88),Z1503,Z1503⟩,⟨(R u109 Z2321 109),Z7751,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1000,(R Z6037 u16 16),Z1000,Z1000⟩,⟨(R u43 Z1793 43),(R Z6976 u88 88),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z375 u16 16),(R (R Z4432 u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1152 23),Z6220,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1976,(R Z7293 u16 16),Z1976,Z1976⟩,(R u120 Z2772 120)⟩,⟨⟨(R u107 Z545 107),(R (R Z5013 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1349,(R Z6450 u88 88),Z1349,Z1349⟩,⟨Z2195,Z7450,Z2195,Z2195⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5710 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1583 23),(R Z6825 u88 88),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u126 (R u109 Z2361 109) 126)⟩,⟨⟨Z283,Z3847,Z283,Z283⟩,⟨Z1025,Z6074,Z1025,Z1025⟩,⟨Z1859,(R Z7054 u16 16),Z1859,Z1859⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z403 u88 88),(R (R Z4557 u32 32) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u23 Z1173 23),(R Z6272 u16 16),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2020,(R Z7324 u16 16),Z2020,Z2020⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z5258 u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1383,(R Z6486 u88 88),Z1383,Z1383⟩,⟨(R u43 Z2223 43),Z7527,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 (R u126 Z3195 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z613,Z5367,Z613,Z613⟩,⟨Z1411,Z6696,Z1411,Z1411⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7613,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z166,Z3653,Z166,Z166⟩,⟨Z927,(R Z5802 u112 112),Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6914,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u23 Z317 23),Z3886,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1095,Z6128,Z1095,Z1095⟩,⟨Z1889,Z7132,Z1889,Z1889⟩,(R u120 Z2673 120)⟩,⟨⟨Z475,(R (R Z4741 u32 32) u96 96),Z475,Z475⟩,⟨Z1301,(R Z6354 u88 88),Z1301,Z1301⟩,⟨Z2062,(R Z7372 u16 16),Z2062,Z2062⟩,(R u60 Z2960 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z665 u78 78),(R (R Z5454 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z6769 u16 16),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2308 45),(R Z7667 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z187,Z3737,Z187,Z187⟩,⟨(R Z988 u87 87),Z6000,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,Z6949,Z1772,Z1772⟩,(R u49 Z2525 49)⟩,⟨⟨Z353,(R (R Z4275 u32 32) u96 96),Z353,Z353⟩,⟨Z1128,Z6182,Z1128,Z1128⟩,⟨Z1955,Z7205,Z1955,Z1955⟩,Z2731⟩,⟨⟨(R Z511 u78 78),(R (R Z4861 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1321,Z6418,Z1321,Z1321⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7427 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z764,(R (R (R Z5616 u32 32) u96 96) u127 127),Z764,Z764⟩,⟨Z1510,Z6801,Z1510,Z1510⟩,(R u109 Z2325 109)⟩,⟨⟨(R u65 Z233 65),Z3810,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1004,Z6044,Z1004,Z1004⟩,⟨(R u107 Z1827 107),Z6994,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2557 113)⟩,⟨⟨Z381,(R (R Z4473 u32 32) u96 96),Z381,Z381⟩,⟨(R u23 Z1156 23),(R Z6240 u16 16),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1986,(R Z7297 u16 16),Z1986,Z1986⟩,(R u120 Z2776 120)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5020 u32 32) u96 96) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1356 u94 94),(R Z6462 u88 88),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2201,Z7475,Z2201,Z2201⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5719,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1587 23),Z6857,(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u45 (R u43 Z2394 43) 45)⟩,⟨⟨Z292,Z3858,Z292,Z292⟩,⟨Z1035,Z6082,Z1035,Z1035⟩,⟨Z1864,(R Z7060 u16 16),Z1864,Z1864⟩,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z4561 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z6284 u16 16),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2035,(R (R Z7335 u16 16) u88 88),Z2035,Z2035⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z593,(R (R Z5270 u32 32) u96 96),Z593,Z593⟩,⟨Z1388,Z6506,Z1388,Z1388⟩,⟨(R u107 Z2227 107),Z7542,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z617,(R (R Z5374 u32 32) u96 96),Z617,Z617⟩,⟨(R u60 Z1417 60),(R Z6719 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2249 43),Z7623,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z174,Z3675,Z174,Z174⟩,⟨Z933,Z5954,Z933,Z933⟩,⟨Z1743,(R Z6922 u16 16),Z1743,Z1743⟩,(R u113 Z2512 113)⟩,⟨⟨Z330,(R (R Z4012 u32 32) u96 96),Z330,Z330⟩,⟨(R u30 Z1100 30),Z6140,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u45 Z1899 45),Z7149,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u49 Z2688 49)⟩,⟨⟨Z488,Z4788,Z488,Z488⟩,⟨Z1307,Z6372,Z1307,Z1307⟩,⟨(R u120 Z2078 120),(R Z7384 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u126 Z2978 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u14 Z693 14) u16 16),(R (R Z5466 u32 32) u96 96),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1466,(R Z6777 u16 16),Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R Z7674 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z191,Z3760,Z191,Z191⟩,⟨Z992,Z6008,Z992,Z992⟩,⟨Z1778,Z6961,Z1778,Z1778⟩,(R u49 Z2529 49)⟩,⟨⟨Z359,(R (R Z4329 u32 32) u96 96),Z359,Z359⟩,⟨(R (R Z1143 u88 88) u94 94),Z6190,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1962,Z7238,Z1962,Z1962⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨(R u43 Z522 43),(R (R Z4927 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1335,Z6426,Z1335,Z1335⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7431 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨⟨Z88,Z3512,Z88,Z88⟩,⟨Z775,(R (R Z5664 u32 32) u96 96),Z775,Z775⟩,⟨(R Z1516 u94 94),Z6812,(R Z1516 u94 94),(R Z1516 u94 94)⟩,Z2329⟩,⟨⟨(R u14 Z256 14),Z3816,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1008,Z6052,Z1008,Z1008⟩,⟨Z1837,Z7009,Z1837,Z1837⟩,(R u49 Z2576 49)⟩,⟨⟨Z388,(R (R Z4513 u32 32) u96 96),Z388,Z388⟩,⟨(R u23 Z1161 23),(R (R Z6248 u16 16) u88 88),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1991,(R Z7305 u16 16),Z1991,Z1991⟩,Z2787⟩,⟨⟨Z559,Z5200,Z559,Z559⟩,⟨Z1360,(R Z6469 u88 88),Z1360,Z1360⟩,⟨Z2205,(R Z7502 u88 88),Z2205,Z2205⟩,(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z883,(R (R (R Z5756 u32 32) u96 96) u112 112),Z883,Z883⟩,⟨Z1591,Z6863,Z1591,Z1591⟩,(R Z2456 u64 64)⟩,⟨⟨(R Z297 u78 78),Z3862,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1039,Z6094,Z1039,Z1039⟩,⟨Z1875,(R Z7065 u16 16),Z1875,Z1875⟩,(R u60 Z2636 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z4565 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1276,(R Z6302 u88 88),Z1276,Z1276⟩,⟨Z2044,(R (R Z7339 u16 16) u88 88),Z2044,Z2044⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z599,(R (R Z5317 u32 32) u96 96),Z599,Z599⟩,⟨Z1392,Z6540,Z1392,Z1392⟩,⟨(R u107 Z2232 107),(R Z7568 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3401,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u45 (R u14 Z627 14) 45),(R (R (R Z5381 u32 32) u96 96) u127 127),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u60 Z1428 60),Z6735,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2270 107),(R Z7646 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z178,Z3708,Z178,Z178⟩,⟨Z960,(R Z5968 u16 16),Z960,Z960⟩,⟨Z1749,(R Z6927 u16 16),Z1749,Z1749⟩,(R u113 Z2516 113)⟩,⟨⟨Z341,(R (R Z4083 u32 32) u96 96),Z341,Z341⟩,⟨Z1107,Z6152,Z1107,Z1107⟩,⟨(R u109 Z1924 109),(R Z7173 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2712 113)⟩,⟨⟨Z500,Z4802,Z500,Z500⟩,⟨(R u30 Z1312 30),Z6384,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u120 Z2085 120),Z7403,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),Z5587,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1472 30),Z6783,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u109 Z2316 109),Z7691,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z996,Z6030,Z996,Z996⟩,⟨Z1782,Z6969,Z1782,Z1782⟩,(R u113 Z2549 113)⟩,⟨⟨Z366,Z4422,Z366,Z366⟩,⟨(R (R Z1147 u88 88) u94 94),Z6209,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1968,Z7252,Z1968,Z1968⟩,(R u120 Z2764 120)⟩,⟨⟨(R u43 Z531 43),(R (R Z4981 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1342,Z6438,Z1342,Z1342⟩,⟨Z2175,Z7445,Z2175,Z2175⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3545,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z5671 u32 32) u96 96) u127 127),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u30 (R u14 Z1527 14) 30),(R Z6821 u88 88),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,(R u45 Z2334 45)⟩,⟨⟨(R u14 Z267 14),Z3833,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1017,Z6060,Z1017,Z1017⟩,⟨Z1850,Z7022,Z1850,Z1850⟩,(R u49 Z2591 49)⟩,⟨⟨Z397,(R (R Z4553 u32 32) u96 96),Z397,Z397⟩,⟨(R u23 Z1165 23),(R Z6266 u16 16),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1995,(R Z7314 u16 16),Z1995,Z1995⟩,(R u120 Z2816 120)⟩,⟨⟨Z573,(R (R Z5212 u32 32) u96 96),Z573,Z573⟩,⟨Z1364,(R Z6478 u88 88),Z1364,Z1364⟩,⟨(R u43 Z2214 43),Z7514,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z156,Z3602,Z156,Z156⟩,⟨Z906,(R (R (R Z5763 u32 32) u96 96) u112 112),Z906,Z906⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),Z6871,(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨(R u23 Z303 23),Z3868,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1067,Z6110,Z1067,Z1067⟩,⟨Z1879,Z7091,Z1879,Z1879⟩,(R u60 Z2648 60)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1283,Z6330,Z1283,Z1283⟩,⟨Z2049,(R Z7345 u16 16),Z2049,Z2049⟩,(R u49 Z2911 49)⟩,⟨⟨Z605,(R (R Z5353 u32 32) u96 96),Z605,Z605⟩,⟨Z1397,Z6562,Z1397,Z1397⟩,⟨(R u107 Z2236 107),(R Z7573 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z610,(R (R Z5363 u32 32) u96 96),Z610,Z610⟩,⟨Z1408,Z6640,Z1408,Z1408⟩,⟨(R u107 Z2241 107),Z7607,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z162,Z3639,Z162,Z162⟩,⟨Z923,(R (R (R Z5774 u32 32) u96 96) u112 112),Z923,Z923⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6895,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2505 49)⟩,⟨⟨(R u23 Z310 23),Z3883,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1091 u87 87),(R Z6122 u88 88),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1886,(R Z7112 u88 88),Z1886,Z1886⟩,(R u120 Z2666 120)⟩,⟨⟨(R u14 Z470 14),(R (R (R Z4586 u32 32) u96 96) u127 127),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1293,Z6340,Z1293,Z1293⟩,⟨Z2056,(R Z7357 u16 16),Z2056,Z2056⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 Z660 109),(R (R Z5411 u112 112) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1447,(R Z6766 u16 16),Z1447,Z1447⟩,⟨(R u45 Z2300 45),(R Z7663 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z184,Z3722,Z184,Z184⟩,⟨(R Z984 u87 87),(R Z5982 u88 88),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1769,Z6941,Z1769,Z1769⟩,Z2522⟩,⟨⟨(R Z350 u87 87),(R (R Z4216 u32 32) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1113 30),Z6174,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1943,Z7196,Z1943,Z1943⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z508 u78 78),Z4851,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1318 30),(R Z6404 u88 88),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R Z2097 u112 112),Z7419,(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z752,(R (R Z5610 u32 32) u96 96),Z752,Z752⟩,⟨Z1506,Z6796,Z1506,Z1506⟩,⟨(R u109 Z2322 109),Z7754,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1001,(R Z6038 u16 16),Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R Z6977 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z377 u16 16),Z4440,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1153 23),Z6222,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1980,(R Z7294 u16 16),Z1980,Z1980⟩,(R u120 Z2773 120)⟩,⟨⟨(R u107 Z547 107),(R (R Z5014 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1353,(R Z6452 u88 88),Z1353,Z1353⟩,⟨Z2196,Z7451,Z2196,Z2196⟩,(R u60 Z3076 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5711 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,Z6833,Z1584,Z1584⟩,(R u126 (R u109 Z2363 109) 126)⟩,⟨⟨Z285,Z3848,Z285,Z285⟩,⟨Z1029,Z6076,Z1029,Z1029⟩,⟨Z1861,(R Z7055 u16 16),Z1861,Z1861⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z404 u88 88),(R (R Z4558 u32 32) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u23 Z1204 23),(R Z6276 u16 16),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2021,(R Z7326 u16 16),Z2021,Z2021⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z590 u16 16),(R Z5267 u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1384,(R Z6488 u88 88),Z1384,Z1384⟩,⟨(R u43 Z2224 43),Z7539,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 (R u126 Z3196 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z614,(R Z5368 u112 112),Z614,Z614⟩,⟨Z1412,Z6713,Z1412,Z1412⟩,⟨(R u43 Z2246 43),Z7614,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z167,Z3654,Z167,Z167⟩,⟨Z930,(R Z5838 u112 112),Z930,Z930⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6917 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2509 113)⟩,⟨⟨Z318,(R (R Z4009 u32 32) u96 96),Z318,Z318⟩,⟨Z1096,Z6130,Z1096,Z1096⟩,⟨Z1890,Z7134,Z1890,Z1890⟩,(R Z2678 u124 124)⟩,⟨⟨(R u14 Z477 14),Z4768,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1304,(R Z6356 u88 88),Z1304,Z1304⟩,⟨Z2064,(R Z7373 u16 16),Z2064,Z2064⟩,(R u60 Z2962 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 (R u14 Z677 14) 30),Z5456,(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z6771 u16 16),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2309 45),(R Z7668 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z188,Z3756,Z188,Z188⟩,⟨Z989,Z6005,Z989,Z989⟩,⟨Z1774,Z6951,Z1774,Z1774⟩,(R u49 Z2526 49)⟩,⟨⟨Z354,(R (R Z4276 u32 32) u96 96),Z354,Z354⟩,⟨Z1131,Z6184,Z1131,Z1131⟩,⟨Z1956,Z7207,Z1956,Z1956⟩,Z2734⟩,⟨⟨Z512,(R (R Z4862 u32 32) u96 96),Z512,Z512⟩,⟨(R u30 Z1324 30),Z6420,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7428 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z772,(R (R Z5653 u32 32) u96 96),Z772,Z772⟩,⟨(R Z1513 u94 94),(R Z6806 u88 88),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2326 109)⟩,⟨⟨(R u65 Z237 65),Z3811,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1005,Z6046,Z1005,Z1005⟩,⟨(R u107 Z1828 107),Z6995,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2558 113)⟩,⟨⟨Z383,(R (R Z4474 u32 32) u96 96),Z383,Z383⟩,⟨(R u23 Z1157 23),(R Z6242 u16 16),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1987,(R Z7301 u16 16),Z1987,Z1987⟩,(R u126 Z2777 126)⟩,⟨⟨(R u107 Z556 107),(R Z5042 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1357,(R Z6464 u88 88),Z1357,Z1357⟩,⟨Z2202,Z7479,Z2202,Z2202⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5753 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1588,Z6858,Z1588,Z1588⟩,(R u45 (R u43 Z2395 43) 45)⟩,⟨⟨(R Z294 u78 78),Z3859,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1036 u88 88),Z6086,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1866,(R Z7061 u16 16),Z1866,Z1866⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z414 1),(R (R Z4562 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,Z6296,Z1254,Z1254⟩,⟨Z2038,(R (R Z7336 u16 16) u88 88),Z2038,Z2038⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z594,(R (R Z5271 u32 32) u96 96),Z594,Z594⟩,⟨Z1389,Z6510,Z1389,Z1389⟩,⟨(R u107 Z2228 107),Z7543,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z618,(R (R Z5375 u32 32) u96 96),Z618,Z618⟩,⟨Z1421,Z6725,Z1421,Z1421⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7628,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z175,Z3680,Z175,Z175⟩,⟨Z934,Z5956,Z934,Z934⟩,⟨Z1744,(R Z6924 u16 16),Z1744,Z1744⟩,(R u113 Z2513 113)⟩,⟨⟨Z331,Z4070,Z331,Z331⟩,⟨(R u30 Z1103 30),Z6144,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u45 Z1904 45),Z7164,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u49 Z2692 49)⟩,⟨⟨Z489,(R (R Z4789 u32 32) u96 96),Z489,Z489⟩,⟨(R u30 Z1308 30),Z6376,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2079,(R Z7388 u16 16),Z2079,Z2079⟩,(R u126 Z2979 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z724,(R (R Z5467 u32 32) u96 96),Z724,Z724⟩,⟨(R u30 Z1467 30),Z6779,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u109 Z2313 109),(R Z7675 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z192,Z3761,Z192,Z192⟩,⟨Z993,Z6012,Z993,Z993⟩,⟨Z1779,Z6965,Z1779,Z1779⟩,(R u49 Z2530 49)⟩,⟨⟨Z360,(R (R Z4330 u32 32) u96 96),Z360,Z360⟩,⟨(R Z1144 u88 88),Z6194,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1964,Z7242,Z1964,Z1964⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨(R u43 Z525 43),Z4941,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1336,Z6428,Z1336,Z1336⟩,⟨Z2155,Z7434,Z2155,Z2155⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z776,(R (R Z5665 u32 32) u96 96),Z776,Z776⟩,⟨(R Z1517 u94 94),Z6813,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 Z2330 45)⟩,⟨⟨(R u14 Z258 14),Z3817,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1009,(R Z6054 u88 88),Z1009,Z1009⟩,⟨Z1841,Z7010,Z1841,Z1841⟩,(R u49 Z2579 49)⟩,⟨⟨Z390,(R (R Z4514 u32 32) u96 96),Z390,Z390⟩,⟨(R u23 Z1162 23),(R Z6256 u16 16),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1992,(R Z7309 u16 16),Z1992,Z1992⟩,(R u23 Z2802 23)⟩,⟨⟨Z565,Z5201,Z565,Z565⟩,⟨Z1361,(R Z6472 u88 88),Z1361,Z1361⟩,⟨Z2206,(R Z7504 u88 88),Z2206,Z2206⟩,(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨⟨Z148,Z3591,Z148,Z148⟩,⟨Z894,(R (R (R Z5760 u32 32) u96 96) u127 127),Z894,Z894⟩,⟨(R u23 Z1592 23),Z6865,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R Z2457 u16 16)⟩,⟨⟨(R Z298 u78 78),Z3863,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1040 u88 88),Z6096,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1876,(R Z7066 u16 16),Z1876,Z1876⟩,(R u60 Z2637 60)⟩,⟨⟨(R u65 Z437 65),(R (R Z4566 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1278,(R Z6304 u88 88),Z1278,Z1278⟩,⟨Z2046,(R (R Z7340 u16 16) u88 88),Z2046,Z2046⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z602,(R (R Z5342 u32 32) u96 96),Z602,Z602⟩,⟨Z1393,Z6545,Z1393,Z1393⟩,⟨(R u107 Z2233 107),(R Z7570 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u14 Z628 14) 45),(R Z5392 u112 112),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u60 Z1429 60),(R Z6736 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2272 107),(R Z7647 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z179,Z3710,Z179,Z179⟩,⟨Z970,Z5972,Z970,Z970⟩,⟨Z1754,(R Z6928 u16 16),Z1754,Z1754⟩,(R u113 Z2517 113)⟩,⟨⟨Z344,(R (R Z4084 u32 32) u96 96),Z344,Z344⟩,⟨(R u30 Z1109 30),Z6156,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u109 Z1925 109),(R Z7178 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z501,(R (R Z4803 u32 32) u96 96),Z501,Z501⟩,⟨(R u30 Z1313 30),Z6388,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u120 Z2087 120),Z7406,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),(R (R Z5588 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1473 30),Z6787,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u109 Z2317 109),Z7695,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z997,Z6032,Z997,Z997⟩,⟨Z1784,(R Z6971 u88 88),Z1784,Z1784⟩,(R u113 Z2550 113)⟩,⟨⟨Z369,(R (R Z4429 u32 32) u96 96),Z369,Z369⟩,⟨(R u23 Z1149 23),Z6210,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1969,Z7255,Z1969,Z1969⟩,(R u126 Z2768 126)⟩,⟨⟨(R u43 Z532 43),(R (R Z4992 u32 32) u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1343,Z6440,Z1343,Z1343⟩,⟨Z2176,Z7447,Z2176,Z2176⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z5692 u127 127),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u30 (R u14 Z1536 14) 30),(R Z6822 u88 88),(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,(R u45 (R u14 Z2336 14) 45)⟩,⟨⟨Z270,Z3835,Z270,Z270⟩,⟨Z1018,Z6062,Z1018,Z1018⟩,⟨Z1853,Z7023,Z1853,Z1853⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z400 u88 88),(R (R Z4554 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u23 Z1166 23),(R Z6268 u16 16),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1996,(R Z7315 u16 16),Z1996,Z1996⟩,(R u120 Z2819 120)⟩,⟨⟨Z579,(R (R Z5237 u32 32) u96 96),Z579,Z579⟩,⟨Z1371,(R Z6480 u88 88),Z1371,Z1371⟩,⟨(R u43 Z2216 43),Z7523,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨⟨Z158,Z3613,Z158,Z158⟩,⟨Z908,(R (R (R Z5767 u32 32) u96 96) u127 127),Z908,Z908⟩,⟨(R (R Z1621 u96 96) u127 127),Z6872,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,(R u49 Z2491 49)⟩,⟨⟨(R u23 Z306 23),Z3875,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1076,Z6112,Z1076,Z1076⟩,⟨Z1882,Z7102,Z1882,Z1882⟩,(R Z2651 u56 56)⟩,⟨⟨Z455,(R (R (R Z4570 u32 32) u96 96) u112 112),Z455,Z455⟩,⟨Z1284,Z6332,Z1284,Z1284⟩,⟨Z2050,(R Z7347 u16 16),Z2050,Z2050⟩,Z2916⟩,⟨⟨Z606,Z5355,Z606,Z606⟩,⟨Z1400,Z6612,Z1400,Z1400⟩,⟨(R u107 Z2237 107),(R Z7574 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z611,Z5365,Z611,Z611⟩,⟨Z1409,Z6665,Z1409,Z1409⟩,⟨(R u43 Z2243 43),Z7608,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z164,Z3641,Z164,Z164⟩,⟨Z924,(R (R (R Z5778 u32 32) u96 96) u127 127),Z924,Z924⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6905 u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2506 113)⟩,⟨⟨(R u23 Z314 23),Z3884,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1093,(R Z6124 u88 88),Z1093,Z1093⟩,⟨Z1887,Z7129,Z1887,Z1887⟩,(R u120 Z2667 120)⟩,⟨⟨(R u14 Z471 14),(R (R (R Z4587 u32 32) u96 96) u127 127),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1296,Z6350,Z1296,Z1296⟩,⟨Z2058,(R Z7358 u16 16),Z2058,Z2058⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 Z663 109),(R (R Z5433 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1453,(R (R Z6767 u16 16) u88 88),Z1453,Z1453⟩,⟨(R u45 Z2301 45),(R Z7664 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z185,Z3733,Z185,Z185⟩,⟨(R Z985 u87 87),(R Z5984 u88 88),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1770,Z6942,Z1770,Z1770⟩,(R u49 Z2523 49)⟩,⟨⟨(R Z351 u87 87),(R (R Z4273 u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1115 30),Z6178,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1949,Z7199,Z1949,Z1949⟩,(R u113 Z2725 113)⟩,⟨⟨Z509,(R (R Z4859 u32 32) u96 96),Z509,Z509⟩,⟨(R u30 Z1319 30),Z6406,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2102,(R Z7424 u88 88),Z2102,Z2102⟩,(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z753,(R (R Z5611 u32 32) u96 96),Z753,Z753⟩,⟨Z1507,Z6798,Z1507,Z1507⟩,⟨(R u109 Z2323 109),Z7805,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3794,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1002,(R Z6040 u16 16),Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R Z6978 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z379 u16 16),(R Z4450 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1154 23),Z6226,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1981,(R (R Z7295 u16 16) u88 88),Z1981,Z1981⟩,(R u126 (R u120 Z2774 120) 126)⟩,⟨⟨(R u107 Z548 107),(R (R Z5015 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1354 u94 94),(R Z6454 u88 88),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2197,Z7464,Z2197,Z2197⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3557,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5712 u32 32) u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1585,Z6842,Z1585,Z1585⟩,(R u45 (R u43 Z2383 43) 45)⟩,⟨⟨Z286,Z3849,Z286,Z286⟩,⟨Z1030,Z6078,Z1030,Z1030⟩,⟨Z1862,(R (R Z7056 u16 16) u88 88),Z1862,Z1862⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z405 u88 88),(R (R Z4559 u32 32) u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u23 Z1207 23),(R Z6278 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2022,(R Z7328 u16 16),Z2022,Z2022⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R Z591 u16 16),(R (R Z5268 u32 32) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1385,Z6494,Z1385,Z1385⟩,⟨(R u43 Z2225 43),Z7540,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 (R u126 Z3198 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z615,(R Z5372 u127 127),Z615,Z615⟩,⟨Z1413,(R Z6715 u16 16),Z1413,Z1413⟩,⟨(R u43 Z2247 43),Z7618,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z172,Z3656,Z172,Z172⟩,⟨Z931,Z5903,Z931,Z931⟩,⟨Z1731,(R Z6919 u16 16),Z1731,Z1731⟩,(R u113 Z2510 113)⟩,⟨⟨(R u23 Z320 23),(R (R Z4010 u32 32) u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 Z1097 30),Z6132,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u45 Z1892 45),Z7146,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2681⟩,⟨⟨(R u14 Z478 14),(R (R Z4774 u32 32) u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1305,Z6360,Z1305,Z1305⟩,⟨Z2067,(R Z7377 u16 16),Z2067,Z2067⟩,Z2966⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 (R u14 Z688 14) 30),(R (R Z5464 u32 32) u96 96),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z6773 u16 16),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u45 Z2310 45),(R Z7669 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨Z990,Z6006,Z990,Z990⟩,⟨Z1775,Z6953,Z1775,Z1775⟩,(R u49 Z2527 49)⟩,⟨⟨Z356,Z4318,Z356,Z356⟩,⟨Z1140,(R Z6186 u88 88),Z1140,Z1140⟩,⟨Z1957,(R Z7232 u88 88),Z1957,Z1957⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1325 30),Z6422,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7429 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3506,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z773,(R Z5662 u127 127),Z773,Z773⟩,⟨(R Z1514 u94 94),Z6810,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2327 109)⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1006,Z6048,Z1006,Z1006⟩,⟨(R u107 Z1830 107),Z6997,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2574⟩,⟨⟨Z384,(R (R Z4475 u32 32) u96 96),Z384,Z384⟩,⟨(R u23 Z1158 23),(R Z6244 u16 16),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1988,(R Z7302 u16 16),Z1988,Z1988⟩,(R u126 Z2778 126)⟩,⟨⟨(R u107 Z557 107),Z5197,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1358 u94 94),(R Z6466 u88 88),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2203,(R Z7489 u88 88),Z2203,Z2203⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5754 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1589 23),Z6859,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u109 (R u107 Z2419 107) 109)⟩,⟨⟨(R Z295 u78 78),Z3860,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1037 u88 88),Z6090,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1867,(R Z7062 u16 16),Z1867,Z1867⟩,Z2626⟩,⟨⟨(R u1 Z420 1),(R (R Z4563 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1255,Z6298,Z1255,Z1255⟩,⟨Z2041,(R (R Z7337 u16 16) u88 88),Z2041,Z2041⟩,(R u120 Z2878 120)⟩,⟨⟨Z596,(R (R (R Z5272 u32 32) u96 96) u112 112),Z596,Z596⟩,⟨Z1390,Z6516,Z1390,Z1390⟩,⟨(R u107 Z2229 107),Z7544,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 (R u14 Z622 14) 45),(R (R Z5376 u32 32) u96 96),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u60 Z1422 60),Z6727,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u43 Z2251 43),(R Z7635 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z176,Z3684,Z176,Z176⟩,⟨Z936,Z5960,Z936,Z936⟩,⟨Z1745,(R Z6925 u16 16),Z1745,Z1745⟩,(R u113 Z2514 113)⟩,⟨⟨Z333,(R (R Z4081 u32 32) u96 96),Z333,Z333⟩,⟨(R u30 Z1104 30),Z6148,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u45 Z1905 45),Z7167,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u49 Z2693 49)⟩,⟨⟨Z495,(R Z4794 u112 112),Z495,Z495⟩,⟨Z1309,Z6380,Z1309,Z1309⟩,⟨(R u120 Z2081 120),(R Z7399 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u126 Z2989 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z741,(R (R (R Z5468 u32 32) u96 96) u112 112),Z741,Z741⟩,⟨(R u30 Z1468 30),Z6780,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u109 Z2314 109),(R Z7678 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z193,Z3762,Z193,Z193⟩,⟨Z994,Z6016,Z994,Z994⟩,⟨Z1780,Z6966,Z1780,Z1780⟩,(R u49 Z2531 49)⟩,⟨⟨Z363,(R (R Z4331 u32 32) u96 96),Z363,Z363⟩,⟨(R (R Z1145 u88 88) u94 94),Z6202,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1965,Z7246,Z1965,Z1965⟩,(R u126 (R u120 Z2762 120) 126)⟩,⟨⟨(R u43 Z528 43),(R (R Z4942 u32 32) u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1337,Z6430,Z1337,Z1337⟩,⟨Z2170,Z7438,Z2170,Z2170⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z808,(R (R Z5666 u32 32) u96 96),Z808,Z808⟩,⟨(R u30 Z1524 30),Z6814,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R u45 Z2331 45)⟩,⟨⟨(R u14 Z261 14),Z3823,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1012,(R Z6056 u88 88),Z1012,Z1012⟩,⟨Z1847,Z7016,Z1847,Z1847⟩,(R u49 Z2587 49)⟩,⟨⟨Z392,(R (R Z4515 u32 32) u96 96),Z392,Z392⟩,⟨(R u23 Z1163 23),(R Z6262 u16 16),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1993,(R Z7310 u16 16),Z1993,Z1993⟩,(R u23 Z2805 23)⟩,⟨⟨Z567,(R Z5203 u112 112),Z567,Z567⟩,⟨Z1362,(R Z6474 u88 88),Z1362,Z1362⟩,⟨(R u43 Z2212 43),(R Z7506 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨⟨Z150,Z3598,Z150,Z150⟩,⟨Z904,(R (R Z5761 u32 32) u96 96),Z904,Z904⟩,⟨Z1610,Z6869,Z1610,Z1610⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R Z299 u78 78),Z3864,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1041 u88 88),Z6102,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1877,(R Z7070 u88 88),Z1877,Z1877⟩,(R u60 Z2642 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z4567 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1279,Z6312,Z1279,Z1279⟩,⟨Z2047,(R (R Z7341 u16 16) u88 88),Z2047,Z2047⟩,(R u49 Z2898 49)⟩,⟨⟨Z603,Z5343,Z603,Z603⟩,⟨Z1394,Z6552,Z1394,Z1394⟩,⟨(R u107 Z2234 107),(R Z7571 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3418,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 Z634 45),(R Z5396 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u60 Z1433 60),Z6740,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2277 107),(R Z7648 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z180,Z3712,Z180,Z180⟩,⟨Z971,Z5976,Z971,Z971⟩,⟨Z1755,(R Z6930 u16 16),Z1755,Z1755⟩,(R u113 Z2518 113)⟩,⟨⟨(R Z347 u87 87),(R (R Z4213 u32 32) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1110 30),Z6160,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u109 Z1930 109),(R Z7186 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z505,(R (R Z4828 u32 32) u96 96),Z505,Z505⟩,⟨(R u30 Z1314 30),Z6392,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2088,(R Z7411 u88 88),Z2088,Z2088⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z749 u16 16),(R (R Z5598 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1475 30),Z6788,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u109 Z2319 109),Z7743,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z998,Z6034,Z998,Z998⟩,⟨(R u43 Z1789 43),(R Z6972 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2551 113)⟩,⟨⟨Z372,(R (R Z4430 u32 32) u96 96),Z372,Z372⟩,⟨(R u23 Z1150 23),Z6214,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1970,Z7266,Z1970,Z1970⟩,(R u126 Z2769 126)⟩,⟨⟨Z533,(R (R Z5002 u32 32) u96 96),Z533,Z533⟩,⟨Z1347,Z6442,Z1347,Z1347⟩,⟨Z2177,Z7448,Z2177,Z2177⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z5708 u32 32) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R (R (R u30 Z1541 30) u32 32) u62 62),(R Z6823 u88 88),(R (R (R u30 Z1541 30) u32 32) u62 62),(R (R (R u30 Z1541 30) u32 32) u62 62)⟩,(R u45 (R u14 Z2338 14) 45)⟩,⟨⟨Z276,Z3842,Z276,Z276⟩,⟨Z1019,Z6064,Z1019,Z1019⟩,⟨Z1856,Z7027,Z1856,Z1856⟩,(R u113 Z2603 113)⟩,⟨⟨Z401,(R (R Z4555 u32 32) u96 96),Z401,Z401⟩,⟨(R u23 Z1167 23),(R Z6269 u16 16),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2017,(R (R Z7320 u16 16) u88 88),Z2017,Z2017⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R Z586 u16 16),Z5247,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1381,(R Z6482 u88 88),Z1381,Z1381⟩,⟨(R u43 Z2217 43),Z7525,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u128 (R u126 Z3186 126) 128)⟩⟩,⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨Z920,(R (R Z5768 u32 32) u96 96),Z920,Z920⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R Z6885 u16 16),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,(R u49 Z2492 49)⟩,⟨⟨Z307,Z3880,Z307,Z307⟩,⟨Z1077,Z6116,Z1077,Z1077⟩,⟨Z1883,Z7103,Z1883,Z1883⟩,(R u120 Z2660 120)⟩,⟨⟨Z459,(R (R (R Z4571 u32 32) u96 96) u112 112),Z459,Z459⟩,⟨Z1286,Z6334,Z1286,Z1286⟩,⟨Z2051,(R Z7351 u16 16),Z2051,Z2051⟩,(R u113 Z2921 113)⟩,⟨⟨Z607,Z5356,Z607,Z607⟩,⟨Z1403,Z6616,Z1403,Z1403⟩,⟨(R u107 Z2238 107),(R Z7576 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3339,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z612,Z5366,Z612,Z612⟩,⟨Z1410,Z6676,Z1410,Z1410⟩,⟨(R u43 Z2244 43),Z7612,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z165,Z3652,Z165,Z165⟩,⟨Z926,(R (R (R (R Z5782 u32 32) u96 96) u112 112) u127 127),Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6913,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2507 113)⟩,⟨⟨Z315,Z3885,Z315,Z315⟩,⟨(R Z1094 u87 87),Z6126,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1888,Z7131,Z1888,Z1888⟩,Z2670⟩,⟨⟨(R u14 Z472 14),(R (R (R Z4588 u32 32) u96 96) u127 127),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1299,Z6352,Z1299,Z1299⟩,⟨Z2060,(R Z7371 u16 16),Z2060,Z2060⟩,(R u60 Z2949 60)⟩⟩,⟨⟨⟨Z35,Z3437,Z35,Z35⟩,⟨(R u109 Z664 109),(R (R Z5444 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1460 u96 96),(R Z6768 u16 16),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2307 45),(R Z7665 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z186,Z3735,Z186,Z186⟩,⟨Z986,Z5992,Z986,Z986⟩,⟨Z1771,(R Z6947 u88 88),Z1771,Z1771⟩,(R u49 Z2524 49)⟩,⟨⟨(R Z352 u87 87),(R (R Z4274 u32 32) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1127,Z6180,Z1127,Z1127⟩,⟨Z1950,Z7200,Z1950,Z1950⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z510 u78 78),(R (R Z4860 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 Z1320 30),Z6410,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7426 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z758,(R (R (R Z5612 u32 32) u96 96) u112 112),Z758,Z758⟩,⟨Z1509,Z6800,Z1509,Z1509⟩,⟨(R u109 Z2324 109),Z7818,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1003,Z6042,Z1003,Z1003⟩,⟨(R u107 Z1819 107),(R Z6980 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2556 113)⟩,⟨⟨Z380,(R Z4466 u127 127),Z380,Z380⟩,⟨(R u23 Z1155 23),(R Z6236 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1982,(R Z7296 u16 16),Z1982,Z1982⟩,(R u126 (R u120 Z2775 120) 126)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5016 u32 32) u96 96) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1355 u94 94),(R Z6456 u88 88),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2200,Z7470,Z2200,Z2200⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5716 u32 32) u96 96) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1586 23),Z6843,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u45 (R u43 Z2393 43) 45)⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨Z1031,Z6080,Z1031,Z1031⟩,⟨Z1863,(R Z7057 u16 16),Z1863,Z1863⟩,(R u113 Z2614 113)⟩,⟨⟨Z406,(R (R Z4560 u32 32) u96 96),Z406,Z406⟩,⟨Z1213,(R Z6280 u16 16),Z1213,Z1213⟩,⟨Z2026,(R (R Z7333 u16 16) u88 88),Z2026,Z2026⟩,(R u120 Z2872 120)⟩,⟨⟨Z592,(R (R Z5269 u32 32) u96 96),Z592,Z592⟩,⟨Z1387,Z6496,Z1387,Z1387⟩,⟨(R u107 Z2226 107),Z7541,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z616,(R (R Z5373 u32 32) u96 96),Z616,Z616⟩,⟨Z1416,Z6718,Z1416,Z1416⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7619,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z173,Z3672,Z173,Z173⟩,⟨Z932,(R Z5907 u88 88),Z932,Z932⟩,⟨Z1742,(R (R Z6920 u16 16) u88 88),Z1742,Z1742⟩,(R u113 Z2511 113)⟩,⟨⟨Z328,(R (R Z4011 u32 32) u96 96),Z328,Z328⟩,⟨Z1098,Z6138,Z1098,Z1098⟩,⟨(R u45 Z1898 45),Z7147,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u49 Z2682 49)⟩,⟨⟨Z483,Z4787,Z483,Z483⟩,⟨Z1306,Z6364,Z1306,Z1306⟩,⟨Z2076,(R Z7383 u16 16),Z2076,Z2076⟩,(R Z2971 u62 62)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 (R u14 Z691 14) 30),(R (R Z5465 u32 32) u96 96),(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z6775 u16 16),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2311 45),(R Z7673 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z190,Z3759,Z190,Z190⟩,⟨Z991,Z6007,Z991,Z991⟩,⟨Z1777,(R Z6959 u88 88),Z1777,Z1777⟩,(R u49 Z2528 49)⟩,⟨⟨Z357,Z4326,Z357,Z357⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6188 u88 88),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1959,(R Z7234 u88 88),Z1959,Z1959⟩,(R Z2757 u56 56)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4867 u32 32) u96 96) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1326 30),Z6424,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7430 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨Z87,Z3510,Z87,Z87⟩,⟨Z774,(R (R Z5663 u32 32) u96 96),Z774,Z774⟩,⟨(R Z1515 u94 94),Z6811,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2328 109)⟩,⟨⟨Z247,Z3814,Z247,Z247⟩,⟨Z1007,Z6050,Z1007,Z1007⟩,⟨Z1833,Z6998,Z1833,Z1833⟩,Z2575⟩,⟨⟨Z386,(R (R Z4476 u32 32) u96 96),Z386,Z386⟩,⟨(R u23 Z1160 23),(R (R Z6246 u16 16) u88 88),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1990,(R Z7303 u16 16),Z1990,Z1990⟩,(R u126 Z2780 126)⟩,⟨⟨(R u107 Z558 107),(R (R Z5198 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1359 u94 94),(R Z6468 u88 88),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2204,Z7493,Z2204,Z2204⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z139,Z3579,Z139,Z139⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5755 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1590 23),Z6860,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u109 (R u107 Z2421 107) 109)⟩,⟨⟨Z296,Z3861,Z296,Z296⟩,⟨(R Z1038 u88 88),Z6092,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1873,(R Z7063 u16 16),Z1873,Z1873⟩,Z2628⟩,⟨⟨Z429,(R (R Z4564 u32 32) u96 96),Z429,Z429⟩,⟨Z1275,Z6300,Z1275,Z1275⟩,⟨Z2043,(R (R Z7338 u16 16) u88 88),Z2043,Z2043⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z597,(R (R (R Z5276 u32 32) u96 96) u127 127),Z597,Z597⟩,⟨Z1391,Z6518,Z1391,Z1391⟩,⟨(R u107 Z2230 107),Z7561,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u45 (R u14 Z625 14) 45),(R (R (R Z5377 u32 32) u96 96) u112 112),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u60 Z1423 60),(R Z6732 u16 16),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7644 u88 88),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z177,Z3707,Z177,Z177⟩,⟨(R u23 Z941 23),Z5962,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1746,(R Z6926 u16 16),Z1746,Z1746⟩,(R u113 Z2515 113)⟩,⟨⟨Z335,(R (R Z4082 u32 32) u96 96),Z335,Z335⟩,⟨(R u30 Z1106 30),Z6150,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u109 Z1918 109),Z7170,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z499,(R Z4798 u127 127),Z499,Z499⟩,⟨Z1310,Z6382,Z1310,Z1310⟩,⟨Z2082,Z7401,Z2082,Z2082⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z746 u16 16),(R (R (R Z5472 u32 32) u96 96) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1471 30),(R Z6781 u88 88),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u109 Z2315 109),(R Z7683 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z995,Z6020,Z995,Z995⟩,⟨Z1781,Z6967,Z1781,Z1781⟩,(R u49 Z2532 49)⟩,⟨⟨Z365,(R (R Z4332 u32 32) u96 96),Z365,Z365⟩,⟨(R Z1146 u94 94),Z6206,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1967,Z7251,Z1967,Z1967⟩,(R u120 Z2763 120)⟩,⟨⟨(R u43 Z530 43),(R (R Z4956 u32 32) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1341,Z6434,Z1341,Z1341⟩,⟨Z2173,Z7442,Z2173,Z2173⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R (R Z5667 u32 32) u96 96) u112 112),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R u30 (R u14 Z1525 14) 30),(R Z6819 u88 88),(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,(R u45 (R u14 Z2333 14) 45)⟩,⟨⟨(R u14 Z262 14),Z3830,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1014,Z6058,Z1014,Z1014⟩,⟨Z1849,Z7018,Z1849,Z1849⟩,(R u49 Z2588 49)⟩,⟨⟨Z394,(R (R Z4516 u32 32) u96 96),Z394,Z394⟩,⟨(R u23 Z1164 23),(R Z6264 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1994,(R Z7312 u16 16),Z1994,Z1994⟩,(R u23 Z2807 23)⟩,⟨⟨Z568,(R Z5207 u127 127),Z568,Z568⟩,⟨Z1363,(R Z6476 u88 88),Z1363,Z1363⟩,⟨(R u43 Z2213 43),(R Z7507 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z154,Z3601,Z154,Z154⟩,⟨Z905,(R (R Z5762 u32 32) u96 96),Z905,Z905⟩,⟨(R (R Z1619 u87 87) u96 96),Z6870,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1042,(R Z6108 u16 16),Z1042,Z1042⟩,⟨Z1878,Z7087,Z1878,Z1878⟩,(R u60 Z2643 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z4568 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1281,Z6320,Z1281,Z1281⟩,⟨Z2048,(R Z7343 u16 16),Z2048,Z2048⟩,(R u49 Z2902 49)⟩,⟨⟨Z604,Z5346,Z604,Z604⟩,⟨Z1395,Z6558,Z1395,Z1395⟩,⟨(R u107 Z2235 107),(R Z7572 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3428,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 Z657 109),(R Z5402 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1441,Z6742,Z1441,Z1441⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7661 u88 88),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z181,Z3716,Z181,Z181⟩,⟨Z982,Z5978,Z982,Z982⟩,⟨Z1756,Z6933,Z1756,Z1756⟩,(R u113 Z2519 113)⟩,⟨⟨Z348,(R (R Z4214 u32 32) u96 96),Z348,Z348⟩,⟨Z1111,Z6162,Z1111,Z1111⟩,⟨(R u109 Z1931 109),Z7191,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z506 u78 78),(R (R Z4839 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1315,Z6396,Z1315,Z1315⟩,⟨(R u120 Z2091 120),Z7417,(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z750,(R (R Z5608 u32 32) u96 96),Z750,Z750⟩,⟨Z1492,Z6789,Z1492,Z1492⟩,⟨(R u109 Z2320 109),Z7748,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z999,Z6036,Z999,Z999⟩,⟨(R u43 Z1792 43),(R Z6975 u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2552 113)⟩,⟨⟨(R Z374 u16 16),(R (R Z4431 u32 32) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1151 23),Z6218,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1975,Z7281,Z1975,Z1975⟩,(R u126 (R u120 Z2771 120) 126)⟩,⟨⟨(R u107 Z542 107),(R (R Z5012 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1348,Z6444,Z1348,Z1348⟩,⟨Z2178,Z7449,Z2178,Z2178⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z5709 u32 32) u96 96),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1572,(R Z6824 u88 88),Z1572,Z1572⟩,(R u109 Z2360 109)⟩,⟨⟨Z277,Z3845,Z277,Z277⟩,⟨Z1024,Z6072,Z1024,Z1024⟩,⟨Z1858,Z7032,Z1858,Z1858⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z402 u88 88),(R (R Z4556 u32 32) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u23 Z1168 23),(R Z6270 u16 16),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2018,(R Z7321 u16 16),Z2018,Z2018⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z587 u16 16),(R (R Z5248 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1382,(R Z6484 u88 88),Z1382,Z1382⟩,⟨(R u43 Z2222 43),Z7526,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z3189 126)⟩⟩,⟨⟨⟨Z160,Z3635,Z160,Z160⟩,⟨Z921,(R (R (R Z5769 u32 32) u96 96) u112 112),Z921,Z921⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z6889 u88 88),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,(R u49 Z2499 49)⟩,⟨⟨(R u23 Z308 23),Z3881,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1089 u87 87),Z6118,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1884,(R Z7108 u88 88),Z1884,Z1884⟩,(R u120 Z2661 120)⟩,⟨⟨(R u14 Z460 14),(R (R (R Z4572 u32 32) u96 96) u112 112),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1287,Z6336,Z1287,Z1287⟩,⟨Z2053,(R Z7355 u16 16),Z2053,Z2053⟩,(R u113 Z2928 113)⟩,⟨⟨Z608,(R Z5358 u112 112),Z608,Z608⟩,⟨Z1404,Z6618,Z1404,Z1404⟩,⟨(R u107 Z2239 107),Z7593,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33170 ok33170)
