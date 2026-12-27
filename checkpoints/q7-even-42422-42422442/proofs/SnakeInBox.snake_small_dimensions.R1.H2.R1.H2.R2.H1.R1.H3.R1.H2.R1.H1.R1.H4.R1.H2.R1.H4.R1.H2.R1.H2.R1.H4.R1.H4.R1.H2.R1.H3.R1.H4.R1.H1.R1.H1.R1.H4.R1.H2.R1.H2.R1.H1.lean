import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s37114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 8781478932684030279718) (lf 57349)) (node (lf 26940786663461) (lf 113262784872526) (lf 26940786663461) (lf 26940786663461)) (node (lf 105565801365676) (lf 8264925065921484406828) (lf 105565801365676) (lf 105565801365676)) (node (lf 8120901657) (lf 846767993437601804) (lf 8120901657) (lf 8120901657))) (node (node (lf 92918464454789) (lf 3547567) (lf 8781695107665167712298) (lf 92918464454789)) (node (lf 33538124898317) (lf 7084387473004291375120) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630403) (lf 7527136375461634375738) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 134156257165324) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854089) (lf 3449251) (lf 8560172053591711318066) (lf 26939175854089)) (node (lf 35737416605713) (lf 837769590141796376) (lf 35737416605713) (lf 35737416605713)) (node (lf 15772246155) (lf 16376291376) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 1062930883168043028) (lf 16846250155) (lf 16846250155))) (node (node (lf 14765211796) (lf 89620801847326) (lf 9445804925813288452156) (lf 14765211796)) (node (lf 35737953558553) (lf 7600878300367170224158) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101206735) (lf 7674647250169005228040) (lf 15101206735) (lf 15101206735)) (node (lf 16577781943) (lf 8781451909986754379812) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 3440927) (lf 8781587019075087368230) (lf 1335435)) (node (lf 31339370061833) (lf 927820693310210064) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575611) (lf 7379562415175108132908) (lf 12953575611) (lf 12953575611)) (node (lf 2056413) (lf 134151827439628) (lf 2056413) (lf 2056413))) (node (node (lf 11476885643) (lf 3408207) (lf 855785088431358000) (lf 11476885643)) (node (lf 130304812884133) (lf 7600977371862391160848) (lf 130304812884133) (lf 130304812884133)) (node (lf 8412670172895966150788) (lf 900825486644019264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 8707628892800135020558) (lf 15638241445) (lf 15638241445))) (node (node (lf 114358941237384) (lf 878288798419763216) (lf 8781496956978144444472) (lf 114358941237384)) (node (lf 1089973376620322978) (lf 918839882200645656) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100344827939109294114897932) (lf 134156258009196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958123) (lf 1098982772615659540) (lf 1958123) (lf 1958123))) (node (node (lf 4362330137) (lf 918841537910636588) (lf 9445795929609149972560) (lf 4362330137)) (node (lf 105565532897448) (lf 864777997927317534) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990867) (lf 9445579717244617195528) (lf 1990867) (lf 1990867)) (node (lf 2056427) (lf 1098981674177757220) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 134151827488810) (lf 13221568645)) (node (lf 1044928033423917192) (lf 6346436645261274316816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7084410014100092207262) (lf 8265096202707324796972) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305045) (lf 134152364376076) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789794823) (lf 3490139) (lf 1062953972912341040) (lf 43432789794823)) (node (lf 61026184060943) (lf 900806791724777496) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 1008918474770874444) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 7231970431693979353102) (lf 15638257831) (lf 15638257831))) (node (node (lf 14295408773) (lf 107214061027352) (lf 1098992670636376120) (lf 14295408773)) (node (lf 1387141674337337364) (lf 113257751363608) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 100949364644900102929465414) (lf 6936615357632695353352) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248919785) (lf 7674593222366639472676) (lf 17248919785) (lf 17248919785))) (node (node (lf 1400995) (lf 100066497855542) (lf 1400995) (lf 1400995)) (node (lf 105016045559987) (lf 6862963506918730334248) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002017000365523092) (lf 747675606019325964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248936127) (lf 9445804912619148918820) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 7231970447087142141994) (lf 13355835527)) (node (lf 102815948431499) (lf 7600833256674315042832) (lf 102815948431499) (lf 102815948431499)) (node (lf 8657575993) (lf 1008901982096457774) (lf 8657575993) (lf 8657575993)) (node (lf 140752589619408) (lf 134153035546636) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 96217938911367) (lf 3309929) (lf 134156257165360) (lf 96217938911367)) (node (lf 131404458746023) (lf 819749693805658136) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035209) (lf 950362884998135822) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241449) (lf 738671705970737172) (lf 15638241449) (lf 15638241449))) (node (node (lf 84628054252196339615170568) (lf 10939727896) (lf 8560172059089269456956) (lf 84628054252196339615170568)) (node (lf 105015642841239) (lf 7600833264370896437278) (lf 105015642841239) (lf 105015642841239)) (node (lf 1712209) (lf 7674593206973476683784) (lf 1712209) (lf 1712209)) (node (lf 134706416615636) (lf 9445498667844487168036) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120685952419553314) (lf 927848738507571264) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9224227824150619963546) (lf 7084387486198430908456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023635) (lf 747687700647411724) (lf 2023635) (lf 2023635)) (node (lf 17248821441) (lf 936839987327270950) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548875) (lf 3260685) (lf 7231970444888118886438) (lf 548875)) (node (lf 31339370061863) (lf 116561319755860) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356244511) (lf 7379517379178834346028) (lf 35738356244511) (lf 35738356244511)) (node (lf 123159866671304) (lf 1071947978161569804) (lf 123159866671304) (lf 123159866671304))) (node (node (lf 900799099506311300) (lf 3293509) (lf 9445795908718429044778) (lf 900799099506311300)) (node (lf 26941055082509) (lf 8264979093723850162192) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 864793391090106426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 9445399576558056931342) (lf 1597603) (lf 1597603))) (node (node (lf 44533509398543) (lf 3187075) (lf 9445669812326908952626) (lf 44533509398543)) (node (lf 11215841098488869093392) (lf 927841584031383576) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 59928820162635) (lf 134152767299640) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 7674647256766074994708) (lf 7315497005) (lf 7315497005))) (node (node (lf 14765490324) (lf 927848736896958504) (lf 1099008064202047550) (lf 14765490324)) (node (lf 66524279136281) (lf 7084387480700872769566) (lf 66524279136281) (lf 66524279136281)) (node (lf 114912724066449) (lf 7010591485112017682440) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926621024313) (lf 7010591500505180471332) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 9445777892120896274470) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 6198817656675055681552) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691307167) (lf 8265006130714777223212) (lf 106115691307167) (lf 106115691307167)) (node (lf 1728667) (lf 103358119936012) (lf 1728667) (lf 1728667))) (node (node (lf 42334217707533) (lf 3375445) (lf 1062950674377408560) (lf 42334217707533)) (node (lf 129754989961386) (lf 7822347307946563190800) (lf 129754989961386) (lf 129754989961386)) (node (lf 13893181639) (lf 918839885153534016) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 936826793187737614) (lf 16443547845) (lf 16443547845))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 7674701319752812838968) (lf 3422724115)) (node (lf 4094107699) (lf 105561169854488) (lf 4094107699) (lf 4094107699)) (node (lf 121510062301381) (lf 639585914816921608) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958095) (lf 8781587009179482718228) (lf 1958095) (lf 1958095))) (node (node (lf 6510092319) (lf 107213927415852) (lf 9445795942803289505896) (lf 6510092319)) (node (lf 105565532897448) (lf 900806794946347038) (lf 105565532897448) (lf 105565532897448)) (node (lf 102762089264516544363790356) (lf 1098986070345285640) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8658051133) (lf 7674728330355460833316) (lf 8658051133) (lf 8658051133)))) (node (node (node (lf 1105927) (lf 3326251) (lf 8560090984400371990570) (lf 1105927)) (node (lf 1400875) (lf 7379454313390888255504) (lf 1400875) (lf 1400875)) (node (lf 70922862583869) (lf 7084369475098456277038) (lf 70922862583869) (lf 70922862583869)) (node (lf 1810645) (lf 882806686598234124) (lf 1810645) (lf 1810645))) (node (node (lf 87420906365067) (lf 3440993) (lf 1062957271447273520) (lf 87420906365067)) (node (lf 61027123585067) (lf 1008893184392282136) (lf 61027123585067) (lf 61027123585067)) (node (lf 99135754527527676485877828) (lf 1008922872817385556) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 8781496933888400261134) (lf 15503777959) (lf 15503777959))) (node (node (lf 3691192343) (lf 107214866432024) (lf 9445777902016500924472) (lf 3691192343)) (node (lf 93694038668630720082395158) (lf 6346436652957855711262) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 100949364644899552838074382) (lf 9445372551661757775880) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753462198504) (lf 1098969579549671460) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 6778331173) (lf 900827140340645946) (lf 6778331173) (lf 6778331173)) (node (lf 103916399648923) (lf 7600833269868454576168) (lf 103916399648923) (lf 103916399648923)) (node (lf 680007) (lf 855761998686830604) (lf 680007) (lf 680007)) (node (lf 140754267586798) (lf 6789167522324991524902) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 1122313) (lf 3424567) (lf 8781496949281563050026) (lf 1122313)) (node (lf 8633913991695816810658) (lf 7379481334988652527632) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 141300197744829) (lf 8264979114614571089974) (lf 141300197744829) (lf 141300197744829)) (node (lf 876647) (lf 1044942872669356044) (lf 876647) (lf 876647))) (node (node (lf 6420178585566483398790) (lf 3244397) (lf 140753863966768) (lf 6420178585566483398790)) (node (lf 1071961176664260774) (lf 918828887084204056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8560226109437932765320) (lf 134150351478804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1098968478964285460) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302683) (lf 878296495940796446) (lf 9445615774628938547260) (lf 1302683)) (node (lf 7010591510958326464662) (lf 6715398556030482104350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53331750412361) (lf 6936741458422261956616) (lf 53331750412361) (lf 53331750412361)) (node (lf 134706416615636) (lf 855774093315014692) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 127005338443943) (lf 105564055994432) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362575931) (lf 8265006128515753967656) (lf 4362575931) (lf 4362575931)) (node (lf 2023575) (lf 828752495148040204) (lf 2023575) (lf 2023575)) (node (lf 3195139) (lf 1153012772662280230) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 8781496947082539794470) (lf 1204357)) (node (lf 57728185999399) (lf 756683904919994384) (lf 57728185999399) (lf 57728185999399)) (node (lf 34638576148527) (lf 8264961094718503436332) (lf 34638576148527) (lf 34638576148527)) (node (lf 761883) (lf 801734195516096524) (lf 761883) (lf 761883))) (node (node (lf 900812294115631236) (lf 3408201) (lf 846774590507466800) (lf 900812294115631236)) (node (lf 59926672416781) (lf 7600923328666862616592) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377215173) (lf 8265069188806141919290) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 7010501416418004992014) (lf 7047258181) (lf 7047258181))) (node (node (lf 3288473613) (lf 3416479) (lf 1099008063396741170) (lf 3288473613)) (node (lf 1466419) (lf 864793387331960856) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 1044951124644003900) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 7010591491709087449108) (lf 15906676941) (lf 15906676941))) (node (node (lf 105014032031887) (lf 783720904101576748) (lf 1098992671441682500) (lf 105014032031887)) (node (lf 3825541145) (lf 7822257243650597011486) (lf 3825541145) (lf 3825541145)) (node (lf 15101206729) (lf 1098979473275420680) (lf 15101206729) (lf 15101206729)) (node (lf 13872528070710259417144) (lf 8781478931584518651940) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 801734195516145706) (lf 4630585349)) (node (lf 128105521160359) (lf 6862900443329807499280) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819325111) (lf 7822320301741961707564) (lf 12819325111) (lf 12819325111)) (node (lf 1126020867216195738) (lf 127550328537100) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 9887797121270329483274) (lf 3490133) (lf 855787287454646320) (lf 9887797121270329483274)) (node (lf 34637904994347) (lf 954842293893496848) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893165191) (lf 1008911877701107776) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 9445534684546878291982) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 1008913528579162128) (lf 7674728341350577111096) (lf 12013723795)) (node (lf 4094058517) (lf 1008916274136809496) (lf 4094058517) (lf 4094058517)) (node (lf 8707854109071898132676) (lf 846751500762972168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 1099008061383475220) (lf 16040911023) (lf 16040911023))) (node (node (lf 6510092305) (lf 864791194952532022) (lf 9445804952201567518828) (lf 6510092305)) (node (lf 33539064487979) (lf 7822347315643144585246) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311307415701) (lf 8781587002582412951560) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711438235333132348) (lf 9445669804630327558180) (lf 1711438235333132348) (lf 1711438235333132348)))) (node (node (node (lf 4764852231) (lf 3244337) (lf 6936804527508742930474) (lf 4764852231)) (node (lf 32438747488267) (lf 8264898028930557345808) (lf 32438747488267) (lf 32438747488267)) (node (lf 70922862583857) (lf 7600923345159537033262) (lf 70922862583857) (lf 70922862583857)) (node (lf 778271) (lf 1071957873766367244) (lf 778271) (lf 778271))) (node (node (lf 96216999387271) (lf 3539297) (lf 1062963868517138480) (lf 96216999387271)) (node (lf 91277957943850287122137102) (lf 819747494782369816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147973) (lf 116009482878988) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 8707718964792682594318) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10671546503) (lf 112161125400600) (lf 1099009163311038520) (lf 10671546503)) (node (lf 101717107957911) (lf 7822176178857304195102) (lf 101717107957911) (lf 101717107957911)) (node (lf 113813078204559) (lf 738665108900970504) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753327947984) (lf 6789167521225479897124) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 125905424130181) (lf 1008908582051905594) (lf 125905424130181) (lf 125905424130181)) (node (lf 105015911276715) (lf 7084333443002902364200) (lf 105015911276715) (lf 105015911276715)) (node (lf 581655) (lf 1152999578522468364) (lf 581655) (lf 581655)) (node (lf 137455464202430) (lf 8560054953404329705510) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 40134926082057) (lf 3440955) (lf 1098982774092054570) (lf 40134926082057)) (node (lf 1417261) (lf 783705508053106704) (lf 1417261) (lf 1417261)) (node (lf 1153027620231151800) (lf 864791192066850870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1044949469739221004) (lf 1925349) (lf 1925349))) (node (node (lf 7600842271574581174406) (lf 3211631) (lf 8781478939281100046386) (lf 7600842271574581174406)) (node (lf 26941189365801) (lf 94566053412888) (lf 26941189365801) (lf 26941189365801)) (node (lf 1663051) (lf 950362886608748582) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 765693303735009300) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671579283) (lf 864780749256523806) (lf 8707908141265799938108) (lf 10671579283)) (node (lf 9076653869361651826838) (lf 7527055295275178770462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 44535388905489) (lf 828737101985349640) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147495) (lf 1062939679261065252) (lf 8121147495) (lf 8121147495))) (node (node (lf 127005875364007) (lf 1008916280780783688) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575917) (lf 8265042157312772997160) (lf 4362575917) (lf 4362575917)) (node (lf 5973385289) (lf 936838887815544844) (lf 5973385289) (lf 5973385289)) (node (lf 3293443) (lf 1098976176753754150) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 9445588740936546369574) (lf 1204359)) (node (lf 57727649128485) (lf 837748699420622864) (lf 57727649128485) (lf 57727649128485)) (node (lf 11732417495893935505438) (lf 7527109346167288709164) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1007691) (lf 882798990016725004) (lf 1007691) (lf 1007691))) (node (node (lf 2885804043) (lf 3391821) (lf 1062947375842476080) (lf 2885804043)) (node (lf 59927477723149) (lf 7527172381168909221904) (lf 59927477723149) (lf 59927477723149)) (node (lf 8412670172896167502018) (lf 7527172407557188288576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 6936723447322287325198) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398537) (lf 3383707) (lf 7010609525898806263864) (lf 44533509398537)) (node (lf 92487031319406406267060242) (lf 954865381221548056) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 59929625468941) (lf 134153169952830) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 9445561709443177447444) (lf 1957999) (lf 1957999))) (node (node (lf 104464276209806) (lf 864785697394393132) (lf 1153055658179821636) (lf 104464276209806)) (node (lf 66524816023593) (lf 7527136360068471586846) (lf 66524816023593) (lf 66524816023593)) (node (lf 8265082710607389065360) (lf 8560136001704948105224) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872528070709319761976) (lf 7674692301558441803812) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 882798990016774186) (lf 2483200005)) (node (lf 128104447385737) (lf 7600770206279531741200) (lf 128104447385737) (lf 128104447385737)) (node (lf 105015642808479) (lf 8265060173910305767468) (lf 105015642808479) (lf 105015642808479)) (node (lf 794717) (lf 846774590507466764) (lf 794717) (lf 794717))) (node (node (lf 25840603766799) (lf 3473751) (lf 1062952873400696880) (lf 25840603766799)) (node (lf 26941189316623) (lf 783713199668314136) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259987013) (lf 1008916275747618888) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8560117990604973473806) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704425491) (lf 107213658325016) (lf 1098986073566511160) (lf 5704425491)) (node (lf 3825508373) (lf 1008918473160097816) (lf 3825508373) (lf 3825508373)) (node (lf 1062970472097464516) (lf 5460875831733246869512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960209) (lf 747687701318516772) (lf 16040960209) (lf 16040960209))) (node (node (lf 352291) (lf 927848737836482614) (lf 352291) (lf 352291)) (node (lf 32439015923739) (lf 954849990474891294) (lf 32439015923739) (lf 32439015923739)) (node (lf 134704470204565) (lf 9445777875628221857800) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711438234393477180) (lf 9445777891021384646692) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 11208302727) (lf 3277107) (lf 8707691958588081111082) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 6862963493724590800912) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 70922862567473) (lf 8265069182209072152622) (lf 70922862567473) (lf 70922862567473)) (node (lf 1153045214430691536) (lf 936852081955274764) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 113811198713999) (lf 3342691) (lf 1062977062656868400) (lf 113811198713999)) (node (lf 105015105904783) (lf 954855485616750616) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912455598217) (lf 140746078969868) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757233557544) (lf 9445795893325266255886) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1677893641) (lf 116561319460888) (lf 8781505966376422457404) (lf 1677893641)) (node (lf 135802505339063) (lf 6862963501421172195358) (lf 135802505339063) (lf 135802505339063)) (node (lf 936862535504150670) (lf 9445471630853560107016) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662515) (lf 8560054952304818077732) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026913085091496068) (lf 900825489529700416) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 138001260109995) (lf 7084369471799921393704) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777863) (lf 936830091722391564) (lf 1777863) (lf 1777863)) (node (lf 8657838145) (lf 801731996492890150) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79791760605869320014209028) (lf 3350935) (lf 9445615764733333897258) (lf 79791760605869320014209028)) (node (lf 59926672416811) (lf 7527091316375616405520) (lf 59926672416811) (lf 59926672416811)) (node (lf 140750441906360) (lf 8265069186607118663734) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925351) (lf 1062977062656868364) (lf 1925351) (lf 1925351))) (node (node (lf 1140973581) (lf 3252619) (lf 1098981675117281330) (lf 1140973581)) (node (lf 26941189333009) (lf 927837185984806936) (lf 26941189333009) (lf 26941189333009)) (node (lf 15772262603) (lf 134154579951658) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 9445498659048394145812) (lf 15906726059) (lf 15906726059))) (node (node (lf 12550627467) (lf 927848736225869854) (lf 8781713131959281877052) (lf 12550627467)) (node (lf 3825655849) (lf 6863008537417445982238) (lf 3825655849) (lf 3825655849)) (node (lf 14027448525) (lf 1062924286098276360) (lf 14027448525) (lf 14027448525)) (node (lf 2023667) (lf 6936777502612443775012) (lf 2023667) (lf 2023667))) (node (node (lf 8486285992611741450374) (lf 1008918479804039244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557187757) (lf 7379481350381815316524) (lf 106115557187757) (lf 106115557187757)) (node (lf 8120967257) (lf 1153011673150554124) (lf 8120967257) (lf 8120967257)) (node (lf 3178761) (lf 7231952430489609371686) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 1098979475288686630) (lf 90117)) (node (lf 31338833174565) (lf 1008922875703066708) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 783720901215895596) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 882796790993436684) (lf 15101272277) (lf 15101272277))) (node (node (lf 110510650499205) (lf 3178821) (lf 1099005863836581930) (lf 110510650499205)) (node (lf 59927477723179) (lf 7379535378184181071888) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663171) (lf 7600923351756606799930) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1153051255569743884) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898505) (lf 3473785) (lf 9445615769131380408370) (lf 44531361898505)) (node (lf 35737416572945) (lf 864791188308672536) (lf 35737416572945) (lf 35737416572945)) (node (lf 8634004080183119200394) (lf 134154580017202) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 134150351093780) (lf 15772246187) (lf 15772246187))) (node (node (lf 120958896783508) (lf 107212987891742) (lf 1153055657642950716) (lf 120958896783508)) (node (lf 66524816023607) (lf 7822239229252087496734) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709085573265) (lf 1098976174740488200) (lf 123709085573265) (lf 123709085573265)) (node (lf 70926621139049) (lf 1098976176619536420) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 1597579) (lf 3473695) (lf 9445669805729839185958) (lf 1597579)) (node (lf 57728186064937) (lf 954842291477086224) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691372719) (lf 7527136367765052981292) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810587) (lf 1153014971685486604) (lf 1810587) (lf 1810587))) (node (node (lf 13624500363) (lf 3440975) (lf 882806686598234160) (lf 13624500363)) (node (lf 103365704237220) (lf 7822338300747308433424) (lf 103365704237220) (lf 103365704237220)) (node (lf 5302198343) (lf 7600977398250670227520) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 828740400520232974) (lf 16443613413) (lf 16443613413))) (node (node (lf 13959831694) (lf 878297594512916496) (lf 1098981675519934520) (lf 13959831694)) (node (lf 1089971177395601554) (lf 927847081589604376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912724082885) (lf 140753863966803) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943823) (lf 9445588731040941719572) (lf 16040943823) (lf 16040943823))) (node (node (lf 6509813785) (lf 1008900885470511148) (lf 1099009164921651280) (lf 6509813785)) (node (lf 105565532897448) (lf 7600959365160463040542) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728659) (lf 7674701293364533772296) (lf 1728659) (lf 1728659)) (node (lf 2056379) (lf 9445579732637779984420) (lf 2056379) (lf 2056379)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 1153014971685535786) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 6420223621556246741008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1581121) (lf 954857687056285740) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 1153019369732063244) (lf 15101305037) (lf 15101305037))) (node (node (lf 43433863667727) (lf 3318163) (lf 134153169780784) (lf 43433863667727)) (node (lf 34637770743847) (lf 918821190502694936) (lf 34637770743847) (lf 34637770743847)) (node (lf 48933166948361) (lf 8265096221399022469198) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 7674692289463813898254) (lf 16040911047) (lf 16040911047))) (node (node (lf 116558232961156) (lf 100066497314840) (lf 9445669815625443835960) (lf 116558232961156)) (node (lf 1499191) (lf 1008922871206674456) (lf 1499191) (lf 1499191)) (node (lf 100948774286038799349235726) (lf 7010402333927667777544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906709713) (lf 8560036937906308562980) (lf 15906709713) (lf 15906709713))) (node (node (lf 1466531) (lf 107214598504502) (lf 1466531) (lf 1466531)) (node (lf 105016045559979) (lf 7084324435803647606824) (lf 105016045559979) (lf 105016045559979)) (node (lf 778329) (lf 78068546912268) (lf 778329) (lf 778329)) (node (lf 16846348479) (lf 1153055656032337956) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 11208417415) (lf 3522869) (lf 7674692304856976687146) (lf 11208417415)) (node (lf 129205167038635) (lf 8264916043329066860560) (lf 129205167038635) (lf 129205167038635)) (node (lf 8657575985) (lf 7084387493895012302902) (lf 8657575985) (lf 8657575985)) (node (lf 843877) (lf 1153024867290284044) (lf 843877) (lf 843877))) (node (node (lf 113810124955783) (lf 3342697) (lf 1153051255569743920) (lf 113810124955783)) (node (lf 131403384938639) (lf 837764092583575576) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906121) (lf 134149948727310) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638012073) (lf 7010501419716539875348) (lf 15638012073) (lf 15638012073))) (node (node (lf 1269787) (lf 8053612568) (lf 8707746011679214305340) (lf 1269787)) (node (lf 135802505322675) (lf 7822194193255813709854) (lf 135802505322675) (lf 135802505322675)) (node (lf 44535523156041) (lf 8560036922513145774088) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443654372) (lf 801730896981262372) (lf 16443654372) (lf 16443654372))) (node (node (lf 88859811084653856798556166) (lf 954870336271843392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9224218816401005428890) (lf 8264979106917989695528) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728663) (lf 765702099425329164) (lf 1728663) (lf 1728663)) (node (lf 17248821441) (lf 1044926379994775590) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 7674692302657953431590) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 123156242038880) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356211759) (lf 7527091331768779194412) (lf 35738356211759) (lf 35738356211759)) (node (lf 778333) (lf 134151558971404) (lf 778333) (lf 778333))) (node (node (lf 7379454313395251101828) (lf 3342661) (lf 1099009162371514410) (lf 7379454313395251101828)) (node (lf 59926672416805) (lf 837748703581650960) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 8265042167208377647162) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 6125057700878335901710) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140957193) (lf 3219847) (lf 8781695112063214223410) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 954863182198259736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388921869) (lf 134154580066360) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429720636300764741676) (lf 8707664924895688933396) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1302559) (lf 1008898686447255592) (lf 9445795919713545322558) (lf 1302559)) (node (lf 4362543145) (lf 7379535385880762466334) (lf 4362543145) (lf 4362543145)) (node (lf 15101206733) (lf 7231952413996934955016) (lf 15101206733) (lf 15101206733)) (node (lf 70926620893241) (lf 7674674287159932289060) (lf 70926620893241) (lf 70926620893241)))) (node (node (node (lf 1089541) (lf 3178789) (lf 9445795906519405789222) (lf 1089541)) (node (lf 92919941079177) (lf 6346391609265000529936) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575599) (lf 864785694508711980) (lf 12953575599) (lf 12953575599)) (node (lf 2056395) (lf 104457765781516) (lf 2056395) (lf 2056395))) (node (node (lf 9887652990688889487364) (lf 3391829) (lf 1071957873766367280) (lf 9887652990688889487364)) (node (lf 129754989961380) (lf 8265069165716397735952) (lf 129754989961380) (lf 129754989961380)) (node (lf 15503794375) (lf 8265069192104676802624) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1062927584633159694) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 8707718987882426777656) (lf 10134659219)) (node (lf 3825623077) (lf 918844280247222296) (lf 3825623077) (lf 3825623077)) (node (lf 130306155323589) (lf 765686706262343688) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958063) (lf 1098992668220456980) (lf 1958063) (lf 1958063))) (node (node (lf 4362280977) (lf 878307492130979886) (lf 1099009166532264040) (lf 4362280977)) (node (lf 12886417576) (lf 7600977379558972555294) (lf 12886417576) (lf 12886417576)) (node (lf 12544200349672429731860) (lf 9445615746041636225032) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8657936445) (lf 8560226089090658467876) (lf 8657936445) (lf 8657936445)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 8707664936990316838954) (lf 1006706695)) (node (lf 32438747504683) (lf 7527028265980833103888) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356228145) (lf 8264961095818015064110) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810637) (lf 936849882931986444) (lf 1810637) (lf 1810637))) (node (node (lf 96216999387275) (lf 3473761) (lf 134153572483120) (lf 96216999387275)) (node (lf 61026049810447) (lf 86869471903768) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135164195684672269221896) (lf 950373879711924232) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 9445579720543152078862) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691241495) (lf 105564055535640) (lf 8781713129760258621496) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 6862945487022662680606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858300559) (lf 7674512142180183867400) (lf 114912858300559) (lf 114912858300559)) (node (lf 130857723298000) (lf 9445480653445977653284) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 88255274378863047984037892) (lf 918841538850160698) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138001394393267) (lf 7822194198753371848744) (lf 138001394393267) (lf 138001394393267)) (node (lf 974931) (lf 936826793187459084) (lf 974931) (lf 974931)) (node (lf 140754267586750) (lf 6936741474914936373286) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 1098981674580410410) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 7527055287578597376016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 141300197744825) (lf 837769594302578742) (lf 141300197744825) (lf 141300197744825)) (node (lf 876611) (lf 1062957271447273484) (lf 876611) (lf 876611))) (node (node (lf 7600770206283894702214) (lf 3309933) (lf 7010591508201761865778) (lf 7600770206283894702214)) (node (lf 1071952929991475342) (lf 927836086473162776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8560262138234951729288) (lf 116009482977316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255283307) (lf 9445471637450629873684) (lf 8255283307) (lf 8255283307))) (node (node (lf 1269907) (lf 819744752982736926) (lf 8560226102284798001212) (lf 1269907)) (node (lf 9076653869361651925158) (lf 6862972508620426952734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 44535523123217) (lf 7674611221371986198536) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443539668) (lf 882795691481890852) (lf 16443539668) (lf 16443539668))) (node (node (lf 100616656707719) (lf 107215269593152) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362575931) (lf 864783495485456424) (lf 4362575931) (lf 4362575931)) (node (lf 1108004269683425430) (lf 846766893925957644) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3219847) (lf 6789203551122010554406) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 1098981674311974950) (lf 1335429)) (node (lf 57727112241161) (lf 774698303697911824) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576148511) (lf 819749698234925100) (lf 34638576148511) (lf 34638576148511)) (node (lf 680011) (lf 828755793682972684) (lf 680011) (lf 680011))) (node (node (lf 1138699) (lf 3424585) (lf 855781789896425520) (lf 1138699)) (node (lf 33538124849165) (lf 7822284257551779889168) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111478853765) (lf 8265096210403906191418) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1098968478561632270) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435957261) (lf 3441021) (lf 9445795913116475555890) (lf 5435957261)) (node (lf 3959873587) (lf 900822184887795736) (lf 3959873587) (lf 3959873587)) (node (lf 44535388872717) (lf 1153024867290472508) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 7674674278363839266836) (lf 15906676909) (lf 15906676909))) (node (node (lf 105014031999119) (lf 878297596391964716) (lf 9445669822222513602628) (lf 105014031999119)) (node (lf 8120639529) (lf 8264979101420431556638) (lf 8120639529) (lf 8120639529)) (node (lf 123709085524113) (lf 9445561702846107680776) (lf 123709085524113) (lf 123709085524113)) (node (lf 13872528070710259286072) (lf 1098979475154468900) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 828755793683021866) (lf 1409392645)) (node (lf 128104447402121) (lf 7084261372214724771856) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015911243935) (lf 8265042159511796252716) (lf 105015911243935) (lf 105015911243935)) (node (lf 1810525) (lf 129749620228108) (lf 1810525) (lf 1810525))) (node (node (lf 9887797121270128132100) (lf 3539285) (lf 882808885621522480) (lf 9887797121270128132100)) (node (lf 26941189349391) (lf 1008885489422041104) (lf 26941189349391) (lf 26941189349391)) (node (lf 15503777927) (lf 8265060189303468556360) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 6936804512115580141582) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013756563) (lf 107212048367632) (lf 8560172056890246201400) (lf 12013756563)) (node (lf 3422855189) (lf 109959216431128) (lf 3422855189) (lf 3422855189)) (node (lf 990906280989769924) (lf 936823494652559368) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040714415) (lf 9445795896623801139220) (lf 16040714415) (lf 16040714415))) (node (node (lf 1297071879068254224) (lf 878307492667850806) (lf 1153055660864176236) (lf 1297071879068254224)) (node (lf 33539064487963) (lf 8265069173412979130398) (lf 33539064487963) (lf 33539064487963)) (node (lf 134704738771093) (lf 1098992667415150600) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711438235333001276) (lf 8707908128071660404772) (lf 1711438235333001276) (lf 1711438235333001276)))) (node (node (node (lf 2617434119) (lf 3309873) (lf 7231952432688632627242) (lf 2617434119)) (node (lf 90067113590792198824411146) (lf 756683910288834576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738222010417) (lf 8265006131814288850990) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843297) (lf 134152767078412) (lf 1843297) (lf 1843297))) (node (node (lf 113809185431687) (lf 3162467) (lf 1071971067906097200) (lf 113809185431687)) (node (lf 105015105904807) (lf 864783491727163416) (lf 105015105904807) (lf 105015105904807)) (node (lf 110514274869385) (lf 14160363532) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004648) (lf 1098982772213006350) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12282224791) (lf 112163272884248) (lf 9445804923614265196600) (lf 12282224791)) (node (lf 135802102669491) (lf 8264898036627138740254) (lf 135802102669491) (lf 135802102669491)) (node (lf 131405532717199) (lf 6936714436824497684488) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 6936741473815424745508) (lf 1990771) (lf 1990771))) (node (node (lf 774711505958748292) (lf 1008913531397734458) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015911211163) (lf 7379481348182792060968) (lf 105015911211163) (lf 105015911211163)) (node (lf 974871) (lf 738671705165299724) (lf 974871) (lf 974871)) (node (lf 2105473) (lf 8707628905994274553894) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79790579942186610048679940) (lf 3506491) (lf 9445588743135569625130) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 6863008529720864587792) (lf 26941055131685) (lf 26941055131685)) (node (lf 1153027620231151800) (lf 8265042165009354391606) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 1062963868517138444) (lf 1990885) (lf 1990885))) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 1098979476093993010) (lf 7600842271574514024582)) (node (lf 35737416622125) (lf 864786790262095896) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302231115) (lf 134154579918886) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 7674611227969055965204) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671579275) (lf 878307491057238046) (lf 8781695117560772362300) (lf 10671579275)) (node (lf 9076653868811560468630) (lf 7822203200455068467230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53331750395921) (lf 846751500763267080) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147447) (lf 1071946878650023972) (lf 8121147447) (lf 8121147447))) (node (node (lf 127005875298439) (lf 109964249989192) (lf 127005875298439) (lf 127005875298439)) (node (lf 532541) (lf 8265060171711282511912) (lf 532541) (lf 532541)) (node (lf 8120901717) (lf 1044925280483049484) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 9445534697741017825318) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 8560172046994641551398) (lf 1335431)) (node (lf 31338833158153) (lf 864770297587499024) (lf 31338833158153) (lf 31338833158153)) (node (lf 11732417495893667069982) (lf 7822257251347178405932) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584825608356753915930) (lf 936842186350477324) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5033287691) (lf 3457357) (lf 134152364376112) (lf 5033287691)) (node (lf 103915460059301) (lf 7600959357463881646096) (lf 103915460059301) (lf 103915460059301)) (node (lf 7822338331541218279556) (lf 7600959383852160712768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 6789167509130851991566) (lf 15906709733) (lf 15906709733))) (node (node (lf 5436219409) (lf 89619861536784) (lf 7231970454783723536440) (lf 5436219409)) (node (lf 102816619585683) (lf 1008908577555300376) (lf 102816619585683) (lf 102816619585683)) (node (lf 100344827939109294114947140) (lf 134154580115518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648378493627318318) (lf 7674692292762348781588) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 104464276177038) (lf 878307491996762156) (lf 8781695128555888640080) (lf 104464276177038)) (node (lf 66524816023577) (lf 7600923336363444011038) (lf 66524816023577) (lf 66524816023577)) (node (lf 696403) (lf 8707709954294892953608) (lf 696403) (lf 696403)) (node (lf 2056315) (lf 8560136017098110894116) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 936842186350526506) (lf 4630814725)) (node (lf 128105521160329) (lf 7822131135164449013776) (lf 128105521160329) (lf 128105521160329)) (node (lf 12819292335) (lf 918828890037256236) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 936846584397053964) (lf 6241820749) (lf 6241820749))) (node (node (lf 43432789811215) (lf 3490135) (lf 1071960072789655600) (lf 43432789811215)) (node (lf 61026184060967) (lf 819741997224149016) (lf 61026184060967) (lf 61026184060967)) (node (lf 40136939708425) (lf 8265069198701746569292) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 8707691943194918322190) (lf 16040927463) (lf 16040927463))) (node (node (lf 5704458261) (lf 94568939094040) (lf 9445615772429915291704) (lf 5704458261)) (node (lf 4093943829) (lf 112158239719448) (lf 4093943829) (lf 4093943829)) (node (lf 1062970472298815684) (lf 6051171642093026263048) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 17248936169) (lf 6789149506826970382372) (lf 17248936169) (lf 17248936169))) (node (node (lf 417827) (lf 954870335600754742) (lf 417827) (lf 417827)) (node (lf 67623924949035) (lf 1008893186003435550) (lf 67623924949035) (lf 67623924949035)) (node (lf 9003002018649834406084) (lf 1099008060578168840) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249034479) (lf 1099008062457217060) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 13355786375) (lf 3375413) (lf 1098979475557122090) (lf 13355786375)) (node (lf 102816082665643) (lf 7084324422609508073488) (lf 102816082665643) (lf 102816082665643)) (node (lf 8657575997) (lf 927837188803641390) (lf 8657575997) (lf 8657575997)) (node (lf 123709823844560) (lf 1044938474622779404) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 96217938911371) (lf 3178857) (lf 1071984262045827120) (lf 96217938911371)) (node (lf 131404458746027) (lf 1008898681950502936) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107668906181) (lf 140746079068172) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 1099009160492466190) (lf 15638257865) (lf 15638257865))) (node (node (lf 3825410069) (lf 123156241842200) (lf 1098982775300014140) (lf 3825410069)) (node (lf 101717107859607) (lf 7084324430306089467934) (lf 101717107859607) (lf 101717107859607)) (node (lf 1071971074416656526) (lf 747672308155727880) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880243) (lf 8707628904894762926116) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026915284114751620) (lf 900827140743299136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7010609527555859234970) (lf 7379517376979811090472) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023641) (lf 1062930883167813644) (lf 2023641) (lf 2023641)) (node (lf 70926620958785) (lf 828753594659766310) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 92918464454791) (lf 3408193) (lf 8560226092389193351210) (lf 92918464454791)) (node (lf 33538124898341) (lf 7822239221555506102288) (lf 33538124898341) (lf 33538124898341)) (node (lf 565315) (lf 8265096208204882935862) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1071984262045827084) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854093) (lf 3375481) (lf 9445579740334361378866) (lf 26939175854093)) (node (lf 35737416622097) (lf 954858784151683096) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980235) (lf 1153014971685822506) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 801722100888240148) (lf 16846282987) (lf 16846282987))) (node (node (lf 12684845205) (lf 954870333990141982) (lf 1099008064067829820) (lf 12684845205)) (node (lf 3825655833) (lf 7084369466302363254814) (lf 3825655833) (lf 3825655833)) (node (lf 114912858316945) (lf 134149545787400) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577880247) (lf 7010564478907416199204) (lf 16577880247) (lf 16577880247))) (node (node (lf 8486322021408760414342) (lf 112163273244748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559227) (lf 7527055302971760164908) (lf 12953559227) (lf 12953559227)) (node (lf 6510288921) (lf 765703198936973324) (lf 6510288921) (lf 6510288921)) (node (lf 3211529) (lf 7674674288259443916838) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 9445561719338782097446) (lf 90119)) (node (lf 22542605918217) (lf 1008922877850550356) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356244535) (lf 6863008545114027376684) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368585) (lf 1044926379994693644) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261177481) (lf 3195205) (lf 9445777894319919530026) (lf 110512261177481)) (node (lf 59926403964941) (lf 7527109330774125920272) (lf 59926403964941) (lf 59926403964941)) (node (lf 1613893) (lf 7822284280641524072506) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1153052355081388044) (lf 1990851) (lf 1990851))) (node (node (lf 3288473615) (lf 3506553) (lf 8560226096787239862322) (lf 3288473615)) (node (lf 91880723694654925561987088) (lf 900819985864507416) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1679437) (lf 846777890585935928) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1153002877057630228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14765490330) (lf 774711505823563816) (lf 9445615775728450175038) (lf 14765490330)) (node (lf 31339772715033) (lf 8264961087021922041886) (lf 31339772715033) (lf 31339772715033)) (node (lf 14027448465) (lf 9445534681248343408648) (lf 14027448465) (lf 14027448465)) (node (lf 70926621139001) (lf 9445534696641506197540) (lf 70926621139001) (lf 70926621139001)))) (node (node (node (lf 1335443) (lf 3490079) (lf 8781695105466144456742) (lf 1335443)) (node (lf 57727649128457) (lf 1008885487810838544) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372703) (lf 7600923344060025405484) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 97859890708492) (lf 1728715) (lf 1728715))) (node (node (lf 909820593553129611) (lf 3457359) (lf 936849882931986480) (lf 909820593553129611)) (node (lf 1062952877763674276) (lf 8265060158517142978576) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 4899528711) (lf 7822338327135587500096) (lf 4899528711) (lf 4899528711)) (node (lf 15906676933) (lf 846754799298150414) (lf 15906676933) (lf 15906676933))) (node (node (lf 114358941237384) (lf 878301992559493136) (lf 9445579743632896262200) (lf 114358941237384)) (node (lf 1089973376418857106) (lf 954868679756480536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 130306155323595) (lf 140753864646784) (lf 130306155323595) (lf 130306155323595)) (node (lf 1958119) (lf 9445615752638705991700) (lf 1958119) (lf 1958119))) (node (node (lf 4362330129) (lf 1008913530458210348) (lf 9445804936808404729936) (lf 4362330129)) (node (lf 12886417590) (lf 7822320294045380313118) (lf 12886417590) (lf 12886417590)) (node (lf 1744981) (lf 7674728314962298044424) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 1098982773689401380) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 7010564482205951082538) (lf 13221666949)) (node (lf 1044936279962468488) (lf 6715371526736136437776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 35738356260913) (lf 1008900882584829996) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843421) (lf 846777889042399244) (lf 1843421) (lf 1843421))) (node (node (lf 81604190059559036492267526) (lf 3375457) (lf 1153025966801928240) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 927828389891653656) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 954876378753957966) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 8560136005003482988558) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 107214597963800) (lf 8781695115361749106744) (lf 1237015)) (node (lf 34638441930791) (lf 116556286296088) (lf 34638441930791) (lf 34638441930791)) (node (lf 100949364644900102929465358) (lf 7674485120582419595272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248919761) (lf 8707610890496253411364) (lf 17248919761) (lf 17248919761))) (node (node (lf 1351717) (lf 864793393975787578) (lf 1351717) (lf 1351717)) (node (lf 138001528627387) (lf 7379472340983537303592) (lf 138001528627387) (lf 138001528627387)) (node (lf 974937) (lf 828740400519954444) (lf 974937) (lf 974937)) (node (lf 16846282943) (lf 765703199339659302) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 8560136020396645777450) (lf 13356032135)) (node (lf 129204227498123) (lf 774698308798349328) (lf 129204227498123) (lf 129204227498123)) (node (lf 96718788228421268288241712) (lf 7379535399074901999670) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876645) (lf 134153169780748) (lf 876645) (lf 876645))) (node (node (lf 113811198697607) (lf 3178861) (lf 134156391399472) (lf 113811198697607)) (node (lf 131404458745999) (lf 864785690750451736) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262142083443769540) (lf 134154579722254) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 7674584206371291693076) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3959676955) (lf 13087211544) (lf 8781532987974186729532) (lf 3959676955)) (node (lf 105015642742935) (lf 8264916051025648255006) (lf 105015642742935) (lf 105015642742935)) (node (lf 53331750412365) (lf 9445480638052814864392) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443654356) (lf 828752495148138532) (lf 16443654356) (lf 16443654356))) (node (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9224227823600260169882) (lf 7379562412976084877352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023623) (lf 90163174998028) (lf 2023623) (lf 2023623)) (node (lf 3162371) (lf 1062940778772693030) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 8560136018197622521894) (lf 1106053)) (node (lf 57727649128487) (lf 123158389522528) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356211743) (lf 7600878308063751618604) (lf 35738356211743) (lf 35738356211743)) (node (lf 761939) (lf 1153012772662198284) (lf 761939) (lf 761939))) (node (node (lf 900812293645844612) (lf 3162439) (lf 1153055656434991146) (lf 900812293645844612)) (node (lf 33538393350157) (lf 7379562399781945344016) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681115943859833552900) (lf 7822338323837052616762) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 6272631653468280750094) (lf 1876069) (lf 1876069))) (node (node (lf 26939175837705) (lf 3375485) (lf 1099005864373452850) (lf 26939175837705)) (node (lf 11215908654132681310224) (lf 1008906378532012056) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 59928551710789) (lf 1153022668267216952) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726093) (lf 1098976175545794580) (lf 15906726093) (lf 15906726093))) (node (node (lf 4228112399) (lf 1008913530189774888) (lf 1099009163713691710) (lf 4228112399)) (node (lf 4362543129) (lf 7527109338470707314718) (lf 4362543129) (lf 4362543129)) (node (lf 123709085556881) (lf 7674674271766769500168) (lf 123709085556881) (lf 123709085556881)) (node (lf 66527500640313) (lf 8560118002699601379364) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 872488965) (lf 3195173) (lf 1099009162103078950) (lf 872488965)) (node (lf 128104447402149) (lf 6420178585559972954128) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575583) (lf 7527172396562072010796) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 107756703318028) (lf 1663131) (lf 1663131))) (node (node (lf 9887797105876965343236) (lf 3424597) (lf 134152767078448) (lf 9887797105876965343236)) (node (lf 1433647) (lf 927820696129224720) (lf 1433647) (lf 1433647)) (node (lf 13490512007) (lf 8265096213702441074752) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 134149948440590) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403094675) (lf 900827137522073616) (lf 1098982775031578680) (lf 10403094675)) (node (lf 3825623061) (lf 927851479636181016) (lf 3825623061) (lf 3825623061)) (node (lf 130306960662733) (lf 74770012012552) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040714415) (lf 9445669795834234535956) (lf 16040714415) (lf 16040714415))) (node (node (lf 6509764625) (lf 1008913530592428078) (lf 9445804950002544263272) (lf 6509764625)) (node (lf 1531963) (lf 7822338308443889827870) (lf 1531963) (lf 1531963)) (node (lf 12544182333624451366932) (lf 8560226073697495678984) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8657805373) (lf 8781587017975575740452) (lf 8657805373) (lf 8657805373)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 1098976177022189610) (lf 2617319431)) (node (lf 25841543503883) (lf 7600815242275805528080) (lf 25841543503883) (lf 25841543503883)) (node (lf 4362592313) (lf 7084387489496965791790) (lf 4362592313) (lf 4362592313)) (node (lf 794719) (lf 1044936275599491084) (lf 794719) (lf 794719))) (node (node (lf 113809185431691) (lf 3490145) (lf 1153029265336860720) (lf 113809185431691)) (node (lf 61027123585063) (lf 774711497837576216) (lf 61027123585063) (lf 61027123585063)) (node (lf 99135754527527676485877768) (lf 134149546172424) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 7674701296663068655630) (lf 1908841) (lf 1908841))) (node (node (lf 10671546515) (lf 107215269134360) (lf 1099008063799394360) (lf 10671546515)) (node (lf 105015777091763) (lf 7084306415907579953182) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858267791) (lf 9445399573259522048008) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753462198480) (lf 765702099828031524) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 95119098552453) (lf 927848738104918074) (lf 95119098552453) (lf 95119098552453)) (node (lf 103916399583387) (lf 8264916056523206393896) (lf 103916399583387) (lf 103916399583387)) (node (lf 679959) (lf 1071934784021839884) (lf 679959) (lf 679959)) (node (lf 140754267521214) (lf 7010528451209908797478) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 9445579735936314867754) (lf 40133852274697)) (node (lf 8633913990596238000266) (lf 7822203192758487072784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 141300197728441) (lf 7379562420672666271798) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 134153572483084) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 7674674294856513683506) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 954857684640038936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8560262142083443769480) (lf 1062965521542905892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742795) (lf 1098969578475929620) (lf 7315742795) (lf 7315742795))) (node (node (lf 1269899) (lf 878301993499017246) (lf 8707800054874742849596) (lf 1269899)) (node (lf 9076653869361651925142) (lf 7084333437505344225310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53331750412305) (lf 8707628889501600137224) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 936838887815643172) (lf 2023543) (lf 2023543))) (node (node (lf 127005875314855) (lf 918844288233209928) (lf 127005875314855) (lf 127005875314855)) (node (lf 499771) (lf 7527172394363048755240) (lf 499771) (lf 499771)) (node (lf 1777753) (lf 855774093314916364) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 7010564480006927826982) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 9445579733737291612198) (lf 1597573)) (node (lf 31339370061861) (lf 783705503086870544) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638576082975) (lf 7084387488397454164012) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007699) (lf 846770192460890124) (lf 1007699) (lf 1007699))) (node (node (lf 1006739467) (lf 3457353) (lf 936846584397054000) (lf 1006739467)) (node (lf 59927477723173) (lf 8265006115321614434320) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377247941) (lf 954865383637680186) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 9445471634152094990350) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398541) (lf 3506557) (lf 9445804920315730313266) (lf 44533509398541)) (node (lf 7717969971) (lf 918836583665713176) (lf 7717969971) (lf 7717969971)) (node (lf 59928820162573) (lf 1153037515701092412) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906480301) (lf 8707691946493453205524) (lf 15906480301) (lf 15906480301))) (node (node (lf 87421510402190) (lf 819749701120606252) (lf 9445777908613570691140) (lf 87421510402190)) (node (lf 8120639513) (lf 837756400163045406) (lf 8120639513) (lf 8120639513)) (node (lf 14027399313) (lf 7231970428395444469768) (lf 14027399313) (lf 14027399313)) (node (lf 13872496543862660726840) (lf 9445561718239270469668) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 846770192460939306) (lf 2483134469)) (node (lf 101716168319113) (lf 7379409277394614468624) (lf 101716168319113) (lf 101716168319113)) (node (lf 12819325103) (lf 900814491527741484) (lf 12819325103) (lf 12819325103)) (node (lf 6510321749) (lf 16374956044) (lf 6510321749) (lf 6510321749))) (node (node (lf 9887797121270329483268) (lf 3359063) (lf 936852081955274800) (lf 9887797121270329483268)) (node (lf 61026184060971) (lf 756691601501437976) (lf 61026184060971) (lf 61026184060971)) (node (lf 8486430125394151096454) (lf 918844283200045128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 7231952417295469838350) (lf 7047274567) (lf 7047274567))) (node (node (lf 7748434236364146507923) (lf 89620801110040) (lf 8707746009480191049784) (lf 7748434236364146507923)) (node (lf 4094107685) (lf 927853678659469336) (lf 4094107685) (lf 4094107685)) (node (lf 1062963875027697860) (lf 1062924286097981448) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040960233) (lf 1153055654958596116) (lf 16040960233) (lf 16040960233))) (node (node (lf 303139) (lf 900827140072210486) (lf 1153055660998393966) (lf 303139)) (node (lf 67624059232307) (lf 927828392710619166) (lf 67624059232307) (lf 67624059232307)) (node (lf 134705007206597) (lf 9445669789237164769288) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020102023849020457020) (lf 8781695104366632828964) (lf 14020102023849020457020) (lf 14020102023849020457020)))) (node (node (node (lf 9597689991) (lf 3326257) (lf 7674674290458467172394) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 6420241635954756255760) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362575929) (lf 864786794020339758) (lf 4362575929) (lf 4362575929)) (node (lf 8657838161) (lf 1153022668266995724) (lf 8657838161) (lf 8657838161))) (node (node (lf 96217938927759) (lf 3228003) (lf 134154377887792) (lf 96217938927759)) (node (lf 96218744414351) (lf 918826688060915736) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455614601) (lf 116011093688332) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282128667113555558440) (lf 7674728318260832927758) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12282159239) (lf 113262784528408) (lf 1153055657374515256) (lf 12282159239)) (node (lf 105015777091751) (lf 756691606870229022) (lf 105015777091751) (lf 105015777091751)) (node (lf 131405532684431) (lf 7674584199774221926408) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 7010528450110397169700) (lf 16577896691) (lf 16577896691))) (node (node (lf 1026915284316102818) (lf 102265521111098) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 138001528610987) (lf 7527055300772736909352) (lf 138001528610987) (lf 138001528610987)) (node (lf 103367511432038938879508502) (lf 765693303332175884) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8658034785) (lf 1098971778707177510) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 79791760605864921497911300) (lf 3522875) (lf 8560172049193664806954) (lf 79791760605864921497911300)) (node (lf 33538393350187) (lf 7084369458605781860368) (lf 33538393350187) (lf 33538393350187)) (node (lf 140750441922748) (lf 7822338321638029361206) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876163) (lf 134154377887756) (lf 1876163) (lf 1876163))) (node (node (lf 1187857) (lf 3342703) (lf 9445561725935851864114) (lf 1187857)) (node (lf 26941189365777) (lf 900815587817930776) (lf 26941189365777) (lf 26941189365777)) (node (lf 5167996939) (lf 1153012772662566950) (lf 5167996939) (lf 5167996939)) (node (lf 16846266603) (lf 8707628896098669903892) (lf 16846266603) (lf 16846266603))) (node (node (lf 12550660251) (lf 900827138461597726) (lf 1099005865044541500) (lf 12550660251)) (node (lf 1515577) (lf 8264925058224903012382) (lf 1515577) (lf 1515577)) (node (lf 53331750363153) (lf 936823494652854280) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896951) (lf 134151424835620) (lf 7986896951) (lf 7986896951))) (node (node (lf 6715398561535624495238) (lf 927853686511222860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362575917) (lf 1008898683561574440) (lf 4362575917) (lf 4362575917)) (node (lf 5973385241) (lf 1062939679260966924) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 6936804525309719674918) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 9445615762534310641702) (lf 1597575)) (node (lf 57728185999397) (lf 900799095143333904) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691405495) (lf 8264979109117012951084) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810643) (lf 1044928579017981964) (lf 1810643) (lf 1810643))) (node (node (lf 11476787339) (lf 3490125) (lf 1153019369732063280) (lf 11476787339)) (node (lf 130303739125925) (lf 7822320286348798918672) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412634141899923931268) (lf 7822320312737077985344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 6936741461720796839950) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059465) (lf 107212047581200) (lf 8560136028093227171896) (lf 114908697059465)) (node (lf 133603213631667) (lf 102262634922008) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344237589254090412032012) (lf 1153025966802100286) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648378493627121710) (lf 1098981673104015380) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 855771350710796430) (lf 918828887084204067) (lf 1099005866386718800) (lf 855771350710796430)) (node (lf 66524279021593) (lf 7822284265248361283614) (lf 66524279021593) (lf 66524279021593)) (node (lf 1745107) (lf 8781496930589865377800) (lf 1745107) (lf 1745107)) (node (lf 1007675) (lf 8707709969688055742500) (lf 1007675) (lf 1007675)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 1044928579018031146) (lf 10000343173)) (node (lf 828755251310133384) (lf 8264852992934283558928) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12819292319) (lf 8265069181109560524844) (lf 12819292319) (lf 12819292319)) (node (lf 761941) (lf 1044932977064558604) (lf 761941) (lf 761941))) (node (node (lf 43433863553039) (lf 3359067) (lf 134153035546672) (lf 43433863553039)) (node (lf 34637904994319) (lf 837756396002066456) (lf 34637904994319) (lf 34637904994319)) (node (lf 57729259986953) (lf 8265096220299510841420) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1098979473678073870) (lf 16577798375) (lf 16577798375))) (node (node (lf 5704425477) (lf 107213926793240) (lf 8560226100085774745656) (lf 5704425477)) (node (lf 1387141674337452068) (lf 954876376337989656) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 1695823) (lf 639585917098639368) (lf 1695823) (lf 1695823)) (node (lf 16040927441) (lf 6936723459416915230756) (lf 16040927441) (lf 16040927441))) (node (node (lf 1351843) (lf 1008906383028650038) (lf 1351843) (lf 1351843)) (node (lf 94905178124558541550665754) (lf 6420241649148895789096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8117540287063797563540) (lf 9445795890026731372552) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249034431) (lf 9445795905419894161444) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 9445561721537805353002) (lf 10134610055)) (node (lf 96218878664843) (lf 7379472327789397770256) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362543153) (lf 8265096203806836424750) (lf 4362543153) (lf 4362543153)) (node (lf 140752589652184) (lf 1062952873400696844) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 113810124955787) (lf 3211625) (lf 134155988697136) (lf 113810124955787)) (node (lf 131403384971407) (lf 92367030124568) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 765690007548936206) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257833) (lf 1153055654555942926) (lf 15638257833) (lf 15638257833))) (node (node (lf 31337759285257) (lf 123158389325848) (lf 9445588753031174275132) (lf 31337759285257)) (node (lf 135802102669479) (lf 7379472335485979164702) (lf 135802102669479) (lf 135802102669479)) (node (lf 1071971074416623758) (lf 6789149491433807593480) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16846315699) (lf 8781415881189735350308) (lf 16846315699) (lf 16846315699))) (node (node (lf 30239724216359) (lf 918839888039215168) (lf 30239724216359) (lf 30239724216359)) (node (lf 9224227824150620029098) (lf 8264961092519480180776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777815) (lf 134150350864396) (lf 1777815) (lf 1777815)) (node (lf 2105569) (lf 846767993437683750) (lf 2105569) (lf 2105569)))) (node (node (node (lf 110510650499207) (lf 3440961) (lf 9445669807928862441514) (lf 110510650499207)) (node (lf 24741897609229) (lf 8264961079325340647440) (lf 24741897609229) (lf 24741897609229)) (node (lf 581699) (lf 954863184614424630) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 134155988697100) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898509) (lf 3408249) (lf 1098982774628925490) (lf 44531361898509)) (node (lf 35737416605737) (lf 1008901980485435416) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772278987) (lf 1153014971685920810) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 828743699055116308) (lf 16040943819) (lf 16040943819))) (node (node (lf 14832607381) (lf 1008895937332641822) (lf 9445795918614033694780) (lf 14832607381)) (node (lf 8120639543) (lf 7379517371482252951582) (lf 8120639543) (lf 8120639543)) (node (lf 14027448521) (lf 1152996279987863560) (lf 14027448521) (lf 14027448521)) (node (lf 2023655) (lf 7674647265562168016932) (lf 2023655) (lf 2023655))) (node (node (lf 8486322024707295297670) (lf 954876383787122766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685107373) (lf 7600842279266732589100) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 91262686642188) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 8560118003799113007142) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 7010609516003201613862) (lf 548871)) (node (lf 57727112241189) (lf 116559172272212) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356244527) (lf 7084369473998944649260) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272265) (lf 1062940778772611084) (lf 15101272265) (lf 15101272265))) (node (node (lf 756683911430455428) (lf 3227973) (lf 1099008062859870250) (lf 756683911430455428)) (node (lf 33538393350181) (lf 7822257235954015617040) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734412161093) (lf 8265006138411358617658) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 140753863966732) (lf 1990819) (lf 1990819))) (node (node (lf 5435957263) (lf 3539321) (lf 1098992670233722930) (lf 5435957263)) (node (lf 11215908654132681343016) (lf 918834384642424856) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 44535388921925) (lf 936849883133509688) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 7010564470111323176980) (lf 1941613) (lf 1941613))) (node (node (lf 120958896783508) (lf 878307491728326696) (lf 1098992671039029310) (lf 120958896783508)) (node (lf 66524279136297) (lf 819742001653530654) (lf 66524279136297) (lf 66524279136297)) (node (lf 14027432137) (lf 6936804508817045258248) (lf 14027432137) (lf 14027432137)) (node (lf 66528440295481) (lf 6936804524210208047140) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597587) (lf 3522847) (lf 1099005863568146470) (lf 1597587)) (node (lf 57728185999369) (lf 79172890460176) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575607) (lf 7822284272944942678060) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 101158828245004) (lf 2056403) (lf 2056403))) (node (node (lf 42332338626571) (lf 3539279) (lf 1044936275599491120) (lf 42332338626571)) (node (lf 129753983303844) (lf 918813496874467344) (lf 129753983303844) (lf 129753983303844)) (node (lf 98531217785703672605851654) (lf 8265060184905422045248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 855761998687109134) (lf 15906676901) (lf 15906676901))) (node (node (lf 13959831688) (lf 878304191582781456) (lf 7231979461982978293816) (lf 13959831688)) (node (lf 8929061901273685835922) (lf 1008911876090232856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130305886871749) (lf 140753863966815) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911055) (lf 8560226080294565445652) (lf 16040911055) (lf 16040911055))) (node (node (lf 6509813777) (lf 94568939716652) (lf 1153055658985128016) (lf 6509813777)) (node (lf 12416630952) (lf 8265042151815214858270) (lf 12416630952) (lf 12416630952)) (node (lf 12544200349672429731908) (lf 8560172030501967134728) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846250171) (lf 9445588739837034741796) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 7674647268860702900266) (lf 13221798021)) (node (lf 1044936279962452104) (lf 7084306408210998558736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 4362592317) (lf 6863008546213539004462) (lf 4362592317) (lf 4362592317)) (node (lf 14832804045) (lf 855785088431357964) (lf 14832804045) (lf 14832804045))) (node (node (lf 81605370723237347941498886) (lf 3408225) (lf 1044942872669356080) (lf 81605370723237347941498886)) (node (lf 61026049810471) (lf 954849988058529816) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 1008919574282502222) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 8707709957593427836942) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080579607) (lf 102265520603160) (lf 1099005864776106040) (lf 2080579607)) (node (lf 34638307680295) (lf 123153356161048) (lf 34638307680295) (lf 34638307680295)) (node (lf 100949364644900102929432590) (lf 1098956383530893320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248886993) (lf 8781397866791225835556) (lf 17248886993) (lf 17248886993))) (node (node (lf 3020234789) (lf 878307492936286266) (lf 3020234789) (lf 3020234789)) (node (lf 103916399648939) (lf 7527046293573482151976) (lf 103916399648939) (lf 103916399648939)) (node (lf 729111) (lf 846754799297871884) (lf 729111) (lf 729111)) (node (lf 16577847487) (lf 6567806593440074252326) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 8707709972986590625834) (lf 7305658333200028598407)) (node (lf 6862972516324592599178) (lf 7084333429808762830864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115691421881) (lf 7822257256844736544822) (lf 106115691421881) (lf 106115691421881)) (node (lf 827459) (lf 1153025966801928204) (lf 827459) (lf 827459))) (node (node (lf 113811198828687) (lf 3195245) (lf 1153052355081388080) (lf 113811198828687)) (node (lf 855780147877691534) (lf 900814488306286616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7969930299079227113608) (lf 1152999578523033614) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 8707601874500905631764) (lf 1925227) (lf 1925227))) (node (node (lf 3959644171) (lf 774708756708950046) (lf 1098986073834946620) (lf 3959644171)) (node (lf 135802505322663) (lf 774706005379743774) (lf 135802505322663) (lf 135802505322663)) (node (lf 44535523155985) (lf 765686706665242632) (lf 44535523155985) (lf 44535523155985)) (node (lf 134706416615636) (lf 846766893926055972) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 100617059377319) (lf 1008913531800387648) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548349) (lf 7822284270745919422504) (lf 1548349) (lf 1548349)) (node (lf 1630359) (lf 801730896981164044) (lf 1630359) (lf 1630359)) (node (lf 3187075) (lf 134151559053350) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 8707709970787567370278) (lf 1138821)) (node (lf 31338833174537) (lf 711647907975200784) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356146207) (lf 7822239236948668891180) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007709) (lf 93461709930508) (lf 1007709) (lf 1007709))) (node (node (lf 900812294115631238) (lf 3375433) (lf 828760191729549360) (lf 900812294115631238)) (node (lf 59927477755949) (lf 7527136352371890192400) (lf 59927477755949) (lf 59927477755949)) (node (lf 117111747322053) (lf 8265060181606887161914) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 6936714440123032567822) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3391869) (lf 9445777898717966041138) (lf 44531361882121)) (node (lf 11215908654132547092496) (lf 100063611633688) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 59928551710733) (lf 1153022668267315256) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726061) (lf 9445534687845413175316) (lf 15906726061) (lf 15906726061))) (node (node (lf 86441664369572064459407374) (lf 107213658980392) (lf 1153055657777168446) (lf 86441664369572064459407374)) (node (lf 8120705081) (lf 7600896314765679738910) (lf 8120705081) (lf 8120705081)) (node (lf 14027432081) (lf 8560117987306438590472) (lf 14027432081) (lf 14027432081)) (node (lf 13872528070710259417176) (lf 8707691955289546227748) (lf 13872528070710259417176) (lf 13872528070710259417176)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 1153055656166555686) (lf 2483101701)) (node (lf 101716168335497) (lf 6715326490739862650896) (lf 101716168335497) (lf 101716168335497)) (node (lf 105015911309471) (lf 7600959372857044434988) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056347) (lf 114354578391052) (lf 2056347) (lf 2056347))) (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 1153022668266995760) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 8265096187314162008080) (lf 26941189349415) (lf 26941189349415)) (node (lf 15503843527) (lf 954868682172563520) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 1152999578522746894) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013707411) (lf 918841536031588368) (lf 9445588750832151019576) (lf 12013707411)) (node (lf 4094058533) (lf 954873077803057176) (lf 4094058533) (lf 4094058533)) (node (lf 130306960629957) (lf 828737101985054728) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 9445777882225291624468) (lf 16040943791) (lf 16040943791))) (node (node (lf 6510092313) (lf 878304194132918326) (lf 1153055660595740776) (lf 6510092313)) (node (lf 34638710399027) (lf 8265060166213724373022) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704738771141) (lf 8707800026287440527368) (lf 134704738771141) (lf 134704738771141)) (node (lf 1711438235333132380) (lf 1098992669294198820) (lf 1711438235333132380) (lf 1711438235333132380)))) (node (node (node (lf 2617368583) (lf 3211569) (lf 9445534699940041080874) (lf 2617368583)) (node (lf 58827026571307) (lf 7822176171160722800656) (lf 58827026571307) (lf 58827026571307)) (node (lf 4362592305) (lf 8264979110216524578862) (lf 4362592305) (lf 4362592305)) (node (lf 778319) (lf 1062950674377408524) (lf 778319) (lf 778319))) (node (node (lf 87420906365063) (lf 3514795) (lf 1044949469739221040) (lf 87420906365063)) (node (lf 61026049777679) (lf 783718697226534936) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 1152996279988248584) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 8560145012202737745934) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282159251) (lf 109964249595928) (lf 9445795916415010439224) (lf 12282159251)) (node (lf 101717107957927) (lf 7379454321087469649950) (lf 101717107957927) (lf 101717107957927)) (node (lf 131405666967695) (lf 6125057697579801018376) (lf 131405666967695) (lf 131405666967695)) (node (lf 140753462165712) (lf 6567806592340562624548) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 125905692598437) (lf 954870335869190202) (lf 125905692598437) (lf 125905692598437)) (node (lf 138001394393259) (lf 774711502937882664) (lf 138001394393259) (lf 138001394393259)) (node (lf 974919) (lf 134149948162060) (lf 974919) (lf 974919)) (node (lf 140753999085758) (lf 7674611237864660615206) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 8560145027595900534826) (lf 40134926016521)) (node (lf 8633913991695749628042) (lf 8264925050528321617936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115624304824) (lf 8265006136212335362102) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 1153029265336860684) (lf 1892581) (lf 1892581))) (node (node (lf 7600842271574581174410) (lf 3162479) (lf 8707691962986127622194) (lf 7600842271574581174410)) (node (lf 1071961176664227982) (lf 1008900880973791256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8560262142083443753096) (lf 134154579902500) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 9445480644649884631060) (lf 7315742763) (lf 7315742763))) (node (node (lf 1532059) (lf 878304192522305566) (lf 9445669817824467091516) (lf 1532059)) (node (lf 9076626847213796245654) (lf 7379481342685233922078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53331750395977) (lf 9445498652451324379144) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147507) (lf 1044925280483147812) (lf 8121147507) (lf 8121147507))) (node (node (lf 127004935774343) (lf 927851487487967304) (lf 127004935774343) (lf 127004935774343)) (node (lf 4094124077) (lf 7822320299542938452008) (lf 4094124077) (lf 4094124077)) (node (lf 6510288981) (lf 882795691481792524) (lf 6510288981) (lf 6510288981)) (node (lf 3285391) (lf 8560090982201348735014) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 8707718977986822127654) (lf 1138823)) (node (lf 26940786647049) (lf 819734300642705424) (lf 26940786647049) (lf 26940786647049)) (node (lf 34638307647519) (lf 7379535393577343860780) (lf 34638307647519) (lf 34638307647519)) (node (lf 679963) (lf 855777391849848844) (lf 679963) (lf 679963))) (node (node (lf 2885787659) (lf 3375437) (lf 1044932977064558640) (lf 2885787659)) (node (lf 59926403915789) (lf 864770301345923088) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 1008908579166224442) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 6789149494732342476814) (lf 7315693605) (lf 7315693605))) (node (node (lf 3288473609) (lf 3539325) (lf 1153055656971862066) (lf 3288473609)) (node (lf 3959840787) (lf 927843783054671896) (lf 3959840787) (lf 3959840787)) (node (lf 59928551661581) (lf 1153024867290570812) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 1098979474080727060) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 104464276209814) (lf 837764099630121004) (lf 9445795923012080205892) (lf 104464276209814)) (node (lf 35737953443865) (lf 7379562407478526738462) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101206673) (lf 7674692286165279014920) (lf 15101206673) (lf 15101206673)) (node (lf 113643749955258445145505848) (lf 7231970443788607258660) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 855777391849898026) (lf 4630618117)) (node (lf 128105521160357) (lf 7526983229984559317008) (lf 128105521160357) (lf 128105521160357)) (node (lf 12819325087) (lf 7600977387255553949740) (lf 12819325087) (lf 12819325087)) (node (lf 6510321741) (lf 140746078683148) (lf 6510321741) (lf 6510321741))) (node (node (lf 1171471) (lf 3424599) (lf 1044938474622779440) (lf 1171471)) (node (lf 34637904994343) (lf 774706000279355416) (lf 34637904994343) (lf 34637904994343)) (node (lf 1646665) (lf 8265069196502723313736) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 7674674275065304383502) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 107212987154456) (lf 8781532985775163473976) (lf 1220629)) (node (lf 4094107669) (lf 954875276826345496) (lf 4094107669) (lf 4094107669)) (node (lf 1062970472298815690) (lf 1152996279987568648) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17248936173) (lf 6272640672762163413028) (lf 17248936173) (lf 17248936173))) (node (node (lf 319523) (lf 918841538581725238) (lf 319523) (lf 319523)) (node (lf 34638576115755) (lf 8265096195010743402526) (lf 34638576115755) (lf 34638576115755)) (node (lf 134705007206549) (lf 1099005861554880520) (lf 134705007206549) (lf 134705007206549)) (node (lf 1711434935858593852) (lf 1099005863433928740) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 10134560903) (lf 3195187) (lf 8560118005998136262698) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 6715389541134645952528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4362575921) (lf 8265060175009817395246) (lf 4362575921) (lf 4362575921)) (node (lf 106390194929471084095537232) (lf 882808885621522444) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 113810124972175) (lf 3309923) (lf 1153035862406725680) (lf 113810124972175)) (node (lf 131403384971431) (lf 927833887449874456) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 16376291340) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757367775272) (lf 9445669792535699652622) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 819742003734659206) (lf 116559171977240) (lf 8707718990081450033212) (lf 819742003734659206)) (node (lf 105015777091735) (lf 6715389548831227346974) (lf 105015777091735) (lf 105015777091735)) (node (lf 1071971074416656582) (lf 8560027915313891016712) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16846332147) (lf 7674611236765148987428) (lf 16846332147) (lf 16846332147))) (node (node (lf 8412490009117514285188) (lf 107214866939962) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 102816351084699) (lf 8264925063722461151272) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777875) (lf 81367081844748) (lf 1777875) (lf 1777875)) (node (lf 8658034753) (lf 9445498668943998795814) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 79791760605869320014209030) (lf 3162431) (lf 8707746001783609655338) (lf 79791760605869320014209030)) (node (lf 26941055131661) (lf 7379517363785671557136) (lf 26941055131661) (lf 26941055131661)) (node (lf 140750441922744) (lf 8265060179407863906358) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876131) (lf 1153035862406725644) (lf 1876131) (lf 1876131))) (node (node (lf 9346855575561) (lf 3482023) (lf 8781496953679609561138) (lf 9346855575561)) (node (lf 35737416622121) (lf 918829986595848216) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893214411) (lf 1153012772662665254) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 1098971777499217940) (lf 15906726091) (lf 15906726091))) (node (node (lf 12550627475) (lf 918841536971112478) (lf 9445777904215524180028) (lf 12550627475)) (node (lf 4362543159) (lf 783713204634501150) (lf 4362543159) (lf 4362543159)) (node (lf 123709085573325) (lf 1044909887320358920) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798647) (lf 1153011673150652452) (lf 7986798647) (lf 7986798647))) (node (node (lf 8486322024707362447522) (lf 954875284275494988) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 499757) (lf 6862972516317008347180) (lf 499757) (lf 499757)) (node (lf 6510288969) (lf 134151424737292) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 7010591501604692099110) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 8560226090190170095654) (lf 1204363)) (node (lf 57727112224777) (lf 918813493921251344) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691405471) (lf 837764096744439852) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810635) (lf 1062942977795899404) (lf 1810635) (lf 1810635))) (node (node (lf 13624270987) (lf 3359055) (lf 846777889042399280) (lf 13624270987)) (node (lf 130304812884139) (lf 8265042144118633463824) (lf 130304812884139) (lf 130304812884139)) (node (lf 8412670170696942895236) (lf 8265042170506912530496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 8560054940210190172174) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731948680) (lf 734173610343907344) (lf 8707709980683172020280) (lf 9731948680)) (node (lf 837769598262853778) (lf 900825483422728216) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100344827939109294114947084) (lf 134154580164676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493358686254) (lf 9445579723841686962196) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 2080579601) (lf 918828892922937388) (lf 9445777915210640457808) (lf 2080579601)) (node (lf 106115288719529) (lf 8265006123018195828766) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728707) (lf 1098981672298709000) (lf 1728707) (lf 1728707)) (node (lf 2056435) (lf 8781496945983028166692) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 1062942977795948586) (lf 11074084997)) (node (lf 1044936279962468516) (lf 711647914015047696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12819226783) (lf 927836089292013612) (lf 12819226783) (lf 12819226783)) (node (lf 761933) (lf 1062947375842476044) (lf 761933) (lf 761933))) (node (node (lf 43432789794827) (lf 3391835) (lf 1153024867290284080) (lf 43432789794827)) (node (lf 61027123601455) (lf 864777994168942616) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729796874309) (lf 954875279242330188) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 9445561706144642564110) (lf 15638257863) (lf 15638257863))) (node (node (lf 14295408787) (lf 95660598911000) (lf 8781587028970692018232) (lf 14295408787)) (node (lf 1387141674337452052) (lf 1008919572671741976) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 61028331806735) (lf 6567680476157833232392) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248936145) (lf 7010510435711887654948) (lf 17248936145) (lf 17248936145))) (node (node (lf 1368227) (lf 1008913531129298998) (lf 1368227) (lf 1368227)) (node (lf 94905178124558541550600218) (lf 6715389554328785485864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834406036) (lf 1153055654153289736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249001663) (lf 1099009161968861220) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 7010609518202224869418) (lf 11208351879)) (node (lf 129204361732267) (lf 7527046280379342618640) (lf 129204361732267) (lf 129204361732267)) (node (lf 70922862534705) (lf 954858786567913518) (lf 70922862534705) (lf 70922862534705)) (node (lf 140752589652176) (lf 1071960072789655564) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 113811198697611) (lf 3228009) (lf 1153049056546455600) (lf 113811198697611)) (node (lf 105015105872015) (lf 783720896249823256) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311039013001) (lf 78070896001038) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 6272631656766815633428) (lf 15638241481) (lf 15638241481))) (node (node (lf 3825410057) (lf 8053350424) (lf 7674728343549600366652) (lf 3825410057)) (node (lf 105015642841255) (lf 7527046288075924013086) (lf 105015642841255) (lf 105015642841255)) (node (lf 1071970524325265550) (lf 6936723444023752441864) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9224480056519836713138) (lf 1098971778572959780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88858040197222780681601030) (lf 918841539252813888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9224227824150620029082) (lf 819747499211669544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728711) (lf 1153002877057400844) (lf 1728711) (lf 1728711)) (node (lf 2105537) (lf 882796790993518630) (lf 2105537) (lf 2105537)))) (node (node (node (lf 110512261111943) (lf 3522881) (lf 8707908131370195288106) (lf 110512261111943)) (node (lf 59926403964965) (lf 819734305072136208) (lf 59926403964965) (lf 59926403964965)) (node (lf 1614019) (lf 1008906380142968886) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1153049056546455564) (lf 1990891) (lf 1990891))) (node (node (lf 1140973577) (lf 3424633) (lf 9445588747533616136242) (lf 1140973577)) (node (lf 26941055115281) (lf 95665565057048) (lf 26941055115281) (lf 26941055115281)) (node (lf 13893197963) (lf 116011093688368) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 936830091722620948) (lf 16040943787) (lf 16040943787))) (node (node (lf 12617728148) (lf 1008913529518686238) (lf 1099009163579473980) (lf 12617728148)) (node (lf 35737953558569) (lf 7527091324072197799966) (lf 35737953558569) (lf 35737953558569)) (node (lf 114912858284177) (lf 7010564463514253410312) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023607) (lf 8707664933691781955620) (lf 2023607) (lf 2023607))) (node (node (lf 1384489) (lf 1008919579315667022) (lf 1384489) (lf 1384489)) (node (lf 12953559213) (lf 7822203208151649861676) (lf 12953559213) (lf 12953559213)) (node (lf 5973286937) (lf 828753594659684364) (lf 5973286937) (lf 5973286937)) (node (lf 3293449) (lf 8707691956389057855526) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p37114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6639b8459060d07463f782371b5a08a46b086b7242a16dc6c081ff1aea06f4930800f002200ac02381d1008634cc6d28d4b08f61a441988d971b660c646b5925924a6486c18a88450a0a145c3f68daf11aa19b43738716863304a46d2869108f61adc4ce86f904da1c5c1e185051b460d1c0f08835106e1f9c3f5888310ae123418c85a50ea61d9a4cecda51a6636bc29a8517133949860de927091b31fb441c483ba4da1bbc424866d0fea23623f7cd750fde49846b547ef84e206f4938927d04e208dc6d682291ac21adc90a85b71b0207fc6ba81bd03a2010c6998d4b05220a340948daf1b2e36cc37c826d0786368c1a3876303c21d4c41d87ef063149f61388d75037a003c0ed92199a661a9c1488daea42b16dc6c08d75037a0ab490c827124f6363411492151ac149ee0de832d0d87352c3618db2a43316dc6c081bd243235ac8fa8229045a36346d68329065a365c6a58db300861aac0ed82a11a6636bc04b868f0dde096442087e711ca1c2c93cc5050a2e47a46d25219855a35d40de92191b4649dc6c68229046e358415d82b91b62351437f809d04d60a74479c7c10ea120a64798828a4ef06f4194832d1b2e352c6d9829b0d87010c35581da8aab1dac2d985b90bd613a424080610aaa1b0c25a5219855a35d40de82bf056e0af46d88d611a8a1bfc114809d1b1a09ac194829b1b2d16de0de92191a96010c2db9271a4ce076a90bd2171ad549b637782548b6f48646a581bd0b6e49b46c69257068649c293ac457060d49b690c8d4b037a49b4938d26b23711bde37a86f70c6149b62db8d6b24e249cc42087e7109a49b493a83fd1b2d49d613881ff1aea114c1835273a4aa35d2938cd6b24e235d2936d2191a9604bc0de926ca4e347d4158835f1b4549be0be8630a4af495c6b545b7a432352c09781bd0b6e49b69148db28b6f0a6c0e783d107b20f5c12d826104c616dc935c7591b65497e41a8909109916de6ba8d971b4611146d984b3837a46e46d1812f0086332c25981f3090618c42db876883e71a2c01481f30d1600a43c089ab82aa0dc2259c1bd237204bc0218d75199608a41cf835106a635840a182b70b6626ac2f5868b096600a290cd2191ad6497c9325269803e09841925265a4ca499e3558db2a4cb06f40ed800f00224994192867f04d9499609b83c707ae36cc9058649030d4906699800f1aea06f414682911b2e36bc1e39240a4c309dc6995219a4320d0c92f92611b65498e4268308a4c306f4355875903b60044191445988b236d290cd21924bf073c92ecdb324b71d643b15219a4b2363419b8d97243236ca92cc24924af07fc6ba8229046e35848fa8dad0d6e078441b87eb108649566999253812e09dc129521983fe35d40de86ab0eb2076c00880150056011c9148d331b4a0f0404b82771b460ac4129884110861f9c3f5884d106e48646b082291b1a49462258306a433078435886b924321a2c6d885170de636ba927c837249b242c4214859837a003c0ed47ef8fde2162925c16f07bd49260de81daa48f48f44015211837a4842922c47f008e1ab424e524388fe011c356849ea4831be4136523f837a1a840ea523d9212210229dc01704d514d629d861f0a6948ee27d8536a47347840c35237816648d647592339186202a918c605245f19242df522d900e48ae47c8886a4531d641925227812e0a140595225837a074a911c1bd008e1ab40eb522191d2267e47c882e933b267c19683331b1a35540ed81d51aea08dc114899d1b59487e38180a304d9485e1e38d96a41f1aac3ac83250022076a4ced2171ac21b341068bc70d6e0ab44ce899f002200ac0e88d33241e486c6b582dd0e96487637c8716a437025c90c87e7106a21040f0825306860c4c1d6831f1b01486640180b2a42f35844cf8bfb242b47d415c82bb1a8a36c404e86ff04d5484e385884112122392908c3c1063e0c84008867303b5483e6998d45024203ec52f520d8c82180c32d481d8a2e32a2078c919103903be077801701e1482e3ac8766a41335546cb833b1a950e661cc838307362b42903c1c302d605bc1925205809a1adc0f15203831a28aa900c1c323c200a40978180a3ff05b48fec0a30c6147ee04f8630a3f3027437c826e90fb23fc480887ca3ef2b7c09d8bfe9207240c44ac8f7112947d66b08d75055e35aa8f9c6070b26196a8f8c0cf09b547be10682011aad47b60a1818089b705a40ca44d189b613442f551eb8e0209aa3d2c7a70f4a1a2a8e5d1cb033a13be0b9802889d313bc2ec84e8a3d311fc2dc86a90941479e0de86ad03b51bf615680b923c51bee37e86fb0c6147963aa8762a3c72ae405e8ac4a3c305ac0b68028a3bf231c36cc91111551b5e36c86630dad47760b980a48a3b13cc28e4243837a06fc12147c38bd61f0c31851db895215728ecc7a30f99475e27b8530a3ab1e8c3ae8324a3a7356c6b882111aed474637f826ea39f099c135816f0e024736381863087bb0f34050826c87b70f7431783daa39705340b8819ca3930b8c0fe51c782ea065a8e2c377080a470e189834aa3830c4c1f4833ea37b18041c487928c17182c5d08cb103462ca2305d1bd177606845a345c38b36170c30585aaa37f05a40cb4c71a37e0e341bd8c70a37f2ca41bb8b0ea37b06bc0d48acaa377010c0ed51b9825e0c8a8dbc1b50395) (ReplayFast.packedGroup 6 0x3512129c0071aaa06d49044039800e355413982ad038606d48dc92731a9636c401c82e3039635144158099121221041295271800e355433d86c50d8236c46d6869324e549ae935927086a335d4335844524fa0ab40038d5505a60f1c6d18d97050e0d4293ec3ad069e070c0038d5524d649c40fa81fd04621b146d68db10d2649cc6b583c707a2365c6d18287057e0d42939c1c3000e35540da8273056a1bc412a884511f220bc0e580392372352a938c34f23eb070c00c832280131bc43598008888b19ac1a7927286a30d44222882d0d860c1a335cd750386358433582ad057247d415d82b71a8a36c46d1809d0dfe0f44137466b9aea001c6aa81b50cd62424415927724ba482693881ca86a3001c6aa81b507ce0a1c6d9875906a236bc34b81cb241200ec6d286a90b721d9a1a8c1c30eb20d440038d55036a332c351927b0396482434c8693237236946d6835308fe01142dc84d1093d49ee0038d5524e300d4699466b9ac235d4938866aa4f3025407d80aaa4e3210441a81c3000e35540da834324e20d340ef86630cd21ae46d18001000a013c6d88d4524ee072c12b882d1ad6242c37f82dd013a213c13783c71b2e11141835277800e355490bc2891a6519ae0e1866b24d60c8a335c8411aea070c09792790cd6001c6aa9277050e09cc90b5277875a001c6aa81b504aa49da93cc0071aaa04bc42088351ac235d40da866903c6001493983ad24ea49de6b583c7241149d60da827304a549ce0e1866aa4e3001c6aa81b506860d3c6b0820103c10d461a88131064549b634e925aa4cf18142f5525d8d1a4972932cda524c316e43b55257a4ae369292cc06503f5495e0038d550666352c6d99241808a47a291bc1bf000e35546cb9209065e36046d9834f0eb246e2004c257001219b246fc85102f323e446f417782f205dc014521b896e14149225219822234ca90ac7e70155483e48588048fcb1f9400551bb85aa017c135867903f92f5641a8909109a0c124cec7e9001523b60db82ad03c2078c1a3804f1b460b646a248d58e0218c2443d25f0619220e0de91ba903714bc29386308fef1fdc40d48578c5614da0ecc1bd0d4207623f9c0330fe5202e35387f5837a07623f9c1110155128623f84a08fdf01942f541d18dde06e404b851703a11fb602f81f88fd70c2c3f3c8050d87242c427431983ea07dc00b867904dd076e0b7817e83ab1aac0e9c1bd03a907469098256800f06f40e98007075a076c18c827124ce07640088db303a248a414e82a11b0235ac1d88d96896700dc04b8517246e1c2a18cc1db1aea06f40ea86a71b5e1fb418c41db83a6001c1d684b303b6363493d8d811b6606f490741db8966074c00383ad037a36cc35581db0022010c9148d4b1b020cc46cb86c31ad60edc6d1846708011b0e0de81d3000e0eb435581db002248a46c080431a9634cc023800f1aea09b437c8daf05222672335d26b064115560979228896736cc2598d81039e496a259c4b31ad609c40e9800706260ec46cb82a11a6636bc04b86ef0cd636346d9832d1a96074c13884b3000e0c4c6b583b11b2e34cc04b82a11b5e1bbc1db8da3039a073c6ba81bd199649e4361822d1b5a1a3c38588e50fce210412b82b3056a35146d8805f0d8a47241b283670aa91b0e6b586ef03fe35848fa82571082210c3f387eb11ca20dc0f086630e1519ae6b581ff045208dc6b091f51b5a1adc0f0924f04ad12ce0e9800705360fb46cb44538fea23b21ebc9091069074e6ba81bd036e06e40dd8d611ad636040e982291b1a19ac0e7829b1b2e0cdc2298d4b1b6604bc914875904c2098c12d83d107b20f5c259466b837636040dc8d6b037a499436141d3837235ac0de81d306321a9c14e81d483a706ec6c081b91ad606f4138924103a5001e6ba81bd000e19ac138921903a91fb61488d328cd7001c0de866b0d4e07540ec82a10086365c6a583311b66496c6c0466b800e0c622dbc1bd008e1ab40ec43199b6607466d78d75037a1aac0ea81d9002200540158047008634cc6d285351a96145c0e886e70dd21bbc6d88d6b0536365c19b83311b1a36043ac922906461a2c1e8825b069e1aec6d18d611b5a083415b8bd483a336bc34a851708f61aac38588e911d61fb43f98887101612342d280b3012e35ac14d8d970662482c6c040079aea07fc2db8d81242a001c6c68329065a49dc93d8d971a9636cc6b58271039a0a849398d331b5e210442186ef0fce1fac42688e5106e49e4183870b06ee198c34781e11b5a08b46b04007a42a16dc6c081ff1aea08a411b8d611b5a1adc3f781d1039a0c6414d829d1b2e36bc198868f1a9636cc42b8883000e11ec33581e31b4a20d48f487e70a0a23943854857862a215a441cd75046e36b46cb82291ac21adc0ff888310af078441a87e710ad220e6ba82371b5a36bc3478d970452358435b81ff068e368c42b87e711a619b43748db1046e23ca42bc84d24e90c663f782371b5a08a46b086b7242a16dc6c081ff1ad6495c939831510861fac41b81e3000e0c646d7868f10750c661148d61046e36b435b81ff242a07446b5927310861fac41b81e3000e001400088450fda235442087e7100616dc6c09257062a07343f78d750542365c69983311a9636cc18c8da523d214140594319909a1a4433686f1063236c222cc111015d)) (q (ReplayFast.packedGroup 6 0x2f2c95ac63f254b166c24385a69793166c2f9863d0b55219648c886497830c7c5a48bbd83462b324c2c7df08e90c7e950927b0bba0c7c5e686450fc2197218fcbbf179e4a8493d8acd071205a42168199016e05342f48985035a290406b80d517922ef495283fb074e2f0418f841125670c4c87552a58c9a4a940c289190c42192c44f87d1178e1c642b284f30a894a969568bcf177e1dcc952472f8e5e4aba958c4a3116b246445a85d4a55f1de43be868aa55b1f4c95092ad179a191432f865d0bba2b342cb927b1482067c5a452ad8faa2f3a955d27b085a17a43e5522f8b3a48ba954c591254f181c32c487f910221fa951c6450b2e196a950d2a1179a1f7495148a591ee2292952c8fb23794a8e9508bcd0c8a2f0c32f8acd0356165c52052a1978606bc566529f80da364a8e1c77306fa470a94ec5970cbd471e21b91c6884b05a4212529b81b600a294cc5850ab94a562f49293883e471a942c59d2509209e440882690d3240443448179202205a948c13f00514a363948556a50710b4940c7cb0c5e065a93dc42d237d49de3d0879f0d1549962d0879f0ebd498616590baa4b31e8c21b87d0a4af035c2ac45bf8b3a16fa2ddc48f0b7548de325857b09ee14ca90cc59d0b75233646788cca42f10fc048c72b0f9d023e047800d01211cc639787310d15480e3ce83eb0f6547c639087250d1510962128153032d36ce0b481849b6305448f84daf82e603240ca4da58df209aa6d1c175238e0f7c0a68153064535d6488890e915b22b43d98901122535ae189833e9ac322ac6aac9111121352e18983bc9a672404456442f885e054c8e34ccb8d761f22412c8cf104923b646688cf1209072e01d81ca90ef181432485bc9087191c24785bc906b01d441a89090ff1206636486c70bd520163d187e98efe1f2a341c1bf0d924962333c1bf07460d742f586c92501106633f868302660c9218bc6830cf201640fc41c9800e35546ba921703910c2e4828253919e20620e4c1c9243235d20e4cd7504a6368c22783171aea094c6d182ad001236040038d55036a10646a281c91ac20b8c16a8db11ad61bc412a88431216213c18541c9868e0804182885111f20724476441b8d52498220cc31704a6368c156818d0836213448488770831106e6ba82ad06150c5e6ba82531b460ab40048d81000e35541db8d6b062e0b546a28d33051203ec3338443061621340c68909062621dc20d466784a6368c0048d81076e35ac18b82d51aea001c6aa8d330512351407d8035055a199c185884f1216201493c4667800e355412983171b4600246c083b71ad60b540908d751a660a246a280fb0cce07fc10a8d8d043236b436087e905ae10241d18daf0d8234cc665835b06ba13446d285350a2e352c51b44d18d3e13443724d4b8fa220e6317819c8fd335146d180091b020edc6b581c1075e365c1d686f9053e0f74136801703f60d6c0ce92028ccf35d41298da3001236041db8d6b062e0b546a28d3301f6001c6aa8035051204841d78d97036a199c0e586970d260cac6d78dad1b1a0a7c1188a408ccf35d41298da3001236041db8d6b062e0b546a28d3301f6001c6aa8289055a20b4485884f06110c5e1298da3001236041db8d6b1aea0ab40038d55036a35841a38201062e351416e8db10d72078441a8909105634cc0038d55040200246c081b5051200d40e583330d1a1a646a592651b650c5e6ba80071aaa358410080091b02094c6d18347055a06d402781df106a20dc484890b10561fa493b83171a6600d404a81cb0cce002a0e4c663036a20e40e481e0908319ec3b1482f8cfe1d8a129c25303fe001c6aa8d75042a08046c68d6106aa48dc23383a284a700246c080071aaa06d44208d6105a60b8416f8d751ad636c46a28273251e211447c882f0666352c6d982530d1a1a6493248ed836a20bc41c81cb0002077a420c8ed1ad60ab40038d55036a495c6ba927b1a66025c08880ab100e200c47c8909105e21040e5866504ad495e4768d6b000e35541398d7491db00246c080071aaa0b6c6ba8db10d7223b441a890911ca20ac90b8db1001236040038d55036a0cbc1958d971b1a0f0c233881b1b5e1a5c374870b0396141401d925690370a7c200400980124a42361c6c3105900260048d8d000e355440d92951ad54956360929290374a349418da31aea0ac41d683cb079235d40038d5504e600246c68215036a0ce46a58db324f6206c0e5882b1212210492a52978d461c5a40dc0071aaa332c40d5283801236340038d5507824a0a8f4c0a10c61206e34c86971b4a36bc022881b23d14a561e392828a771b1437f853b03f94a4e02f81fca52300246c680071aaa0ce46a58db30aab070c2aa528f8de20b2c04c8256a51b00246c6800725063552945c05d0bd54a26097928783860c7a942c6410b7d4a0e19a8d96a50301940fc527f828649f63248184a4eb1aa43b152738cd21c2a246c47b0a2e1232938d23d105549ae0e1875d064522264618888a4bb03d405552098ce619fc38b48d38d461d8a335c69d0ec5111635e868a86a312b40144039812e02ca004cd75000e355400482011ac207fc1a783a6801335d40e180071aaa06d4335834f088a0eb493e82ad06a235ac139926b24e207ec118925d1b5a00e43a982531056242442088d324ea002404c8db105c6) (q (ReplayFast.packedGroup 6 0x1f549838657184e232497592d9118204fc60a91bd180d4b0696084daa62b16a436c88c70cad4b7e31d848725be16a2989c169030135562648d550a354c460a68028982b36c40a98c14a6071aa424e52ef95ca4bbc1ca8c2aa5df4bbc322876b8fba197a3b2c76b0ce61d92977cae51332266c614930d261e4c0c5ad81691b624bbc61392d925d604fc01480c902454bbe2fd86350b5622cc3fb92ef02c14c3e5728c29026e068c5ad92d90276309a361d1b70d860c3a986c069024d4c2e2798542a6131a4c8db53078c6a1f54982c65723be16aa981c1a315c94b660b492d58c92060209ac14d02694b466b084caa59722d445452c38d8a07f2960c0b70a850ed61da88baa57f002c33649ab83d626aa95cc6ff04d949a63ea91bca3cf011c8f3525389e61502902c045093947be27b8558a39f079c1b451c98a4a18c28e0c831246602d28ddc08d133b00f402085bc92330554488c05b0bd5196632086589217053c014483b837220ea484c63925b1240696592d091ff07048e741d1850a074247cc377238123de2be92c283971a640e5431983820c6247ac1c12375123634a848c8a77070429d48ef841647ba473c02124d1238e1099204919f06e492941df836e077a440c1bf2391078e0db81e283c306dc0f042578372095a12cc1b904b109560dc8254891311ec244448b88f6122a2d6c59b0b59150e32785428b4f166c2d346578c9a195a0c7c651031d152632785488a8f193c2a345418c9e15022a2c64f0a8921d6440887490c72204431461b919e186a446c8cf11191ff647c87fc91af242c4ce488592162212416c90b1059230e48588e6913723dc44d48b7920222da460c90111fd217e480885e9173244445c48999222226242ec91110b922ee48c88ba90db2464436487990f223d245fc87911c5222e43c888a9023230c40847ff91861ffa253c909094d1f9648487e4917b2424477480f9212203a336c8d70cd9186e460861a917722f430d48b9917e186a2eac8b90ba922de45b85d4911b22ec2ea44a7911a129a947c6b703cb06dc0f2526587a209a433f826724ab007c19245bb8c0a191c2dd51bd8ee646f2914c57d25a921de2ce8876a43f06fc92a51f983724a3a3f6c1bf0fd947ae0e091f8a3ab070c91451d1838247aa8dcc1c323a936060e091d0893311fc24c449f88fe127a3afc5a10ebd0f760e083dc826b168c09a41d7837a075a0fdc1bf03f507f60df81fc84cf070413341f9837e07e20fbc1bf03ed07d60df81f48b8316742e045bd8b3a16f2281c4830a05126e23f849a893b11fc24e44b5890212d2137c1c104dd09a60e0826884db0704136426b838209aa004c0091b010c960e18324864f070c193432383860c8a190c1c3064129060e191b8913f1de493247f18382487a1cec31f148219141ce87d318564aa4610929d14b6197432f85dd0ac21fc42c0858b2572223c6128c2316b6246432784a309e6136c44f80b70a854a76322929c999f1914954439d8c8a2b9418f8c2b073a296c03593011842023c3ee8ccf0cbe15843f885810b16223c6128c232582246425184f3020a4afa980c645159b181c2c8865a873b18041ce864523e6165c610920d0d9e309c2cd863d0f322b3447e52ff808214ca97ec13703014bee3108182a5df051c0a492ef16b54be624384caa5ef192c0c052f5807a0234979c01902854bc60d18b5a982b36bc014443381aa05d4219819894830c7c5728c2b073a30a431c8a41184e167432481a3035a2d6c52d81691b6249f497583e7182a4b643b98bcb180d30564cc899b0f361e743188c15238e10dc0a68199013e00a2520c39d0b36068c5ad87d50c7217ec520891111fa1e4c3b992ef979e301a665c77d19954bb63a38126a5d719240a08180a5d312a42f552e79a6238041098e5a913b233c44e52e591622452971c4a30a3a132c6aacd5511314b860ee9014a5bf358426448ab9156174c488881502c14b7606480cf00514b662fc87d525b115de32185770a614b6e3518750a5b3243c3d9478f91fa1e3a43ec87d08c94b5e43f84649127240444952d58e5a4b1a969c56318714b4639487c90f9a17943bf844101b24a6292bc4a90afe495a967c3870ee61e5a966c43d0fd14b2e39480d70f92179494c52c9a57a223a963c0e723b516a62cd85a8a58b128c26652b98ac2194495485810b161fc46108c251846223c05d84a309e6246495f47f1a552160461092b91849002e00588c30fe135661138d58a58712a494648b1919e22c2960c31f011e4aec6be52bf913e150a95ec919113d4aee035806f15cd36960e08da48b7716742dd48438b3a210a95cc6cf0bfa01bc251856b0999474e7f1822723a5212e47b884a921f1e4c1b5c36b121d21ee6ba887aa5434a843c952b786161e4a1b5c91111f90da61b485e906d52f363ce83ed0f652f0e3ef84728b57166c2d54805886220125dec54f01dd2d2605b811e959b2444520c8ab027616aa18fc31f16922b340d18bcd177a067c52081a117864ab63f1929ca5431b6447e52318ac2049a5dec31f169219145de8bcc863f0c7c5e7c1691797054c21e8196978f0e3c3c94bc58b3a48c25e0c34b177f0ef4433886f922221ba18fcbc1179a191418f8b49255a4a845e78bbf0ee62b34300819f148247cc5e291bd11fa244445587e10cbe19742c68603178e) (ReplayFast.packedGroup 6 0x4f4409b839f06ea160c6358b0f18fa17d431e83ed266622cc699886312260d045e687d314fe4aac3108db307fe42446094a7f961e2e1c0d1819f18fe502453f4583a7a204dc1ba8583192a2c7431e85f50b5622cc43193b9172a068c0cf93fd1516502632292aca77304dc9e88583192a18f458e85f50b5634cc48988b310c61d949f78375085a05a493d81990bd205340a1804327f6307c1fb8341212236cc7308621052e1f2c3e987b8a12311b4955879b0f421edc136827f051641022c1c3130b05331638487b49773092c7aa90370512385a2c1c79d0eca0e7c9e89289026e0dd484893f107da50245a28bb902ca104c0d183bd199221c443987e110d20d2c2e586451772194432f93b90b1a160c9ef8cbf198a13cc30d540987da0dd431e8d6b21f2218423388b121fa16ac20985f5159542469e8842d02d249ec0cc85e9029a050c021909127f70ffc15182ab030a47ac31082dd0fa1424609b837527f62bc48488c42a7f70fb493d814d0286010c21693ef073e4f44944813706ea38e4133940318be2bfc848c5f527f53de69d78d6a9c73501c71c909105123de2a03d27b0bd250162369216a80710441259044a8031b8c9ffc59509d14ff66b58c96a7f735ac9d7933284f74fec9fe827b206a0a4c70753fd84e60a241438e1484f709ec13e8e28a7f74fec7b38de505023d329fdd3fb1bc60a347a953fb84ee09d46f553f984e60a2471053f7a17a38d41409040a5e7003497953f580864fce3559248a7df003c00f8142a6ff068c5ca44bd8bf24fba25dc59b097622a445986d9116a1fdc47e8161097a1e52409c0f1023e02dc0c745c396fe067c53c45ad808a128225dc59b0b8616b425d816110261fdc45a890726fd12ee25d84c5116a23ec3ca53f18296052456553ef8be618045a146bf8c7616aa35ec6bf0d7a17aa9f6c6350b554fae5a285fb19911d9e3558766a7732d149dc8ab0980f18ec28f8c070b554fa65b381a315e106e60dc827303954f9e5868b85033e29f29f2cb931636067c54453cb8c6a1daa9e4d3cb27914f8e0978142a7c318ec3b545a9890e16a29efc63d0c7e32fa9eecb0b033e29ea9edcb451992068c5dc53d99616068c5c153d7919a195a9eac79311db23b432b53d38be61daa9e8c3fb073e4f3e21087a3273e29043ad93cd8fbe1f2a9e5d3cb1596069c5a353cb835a067c5dd53c9944e28fc0d18ab2a3a30fec23a43df87be47441ed53c7801e09aa9e2c3f70be618f42d588b31a66218c489834105161eda6a3cead022e351a9e1c48726b94f062c0865ea77f05bc9dec3fb03094eee12d83e0a773067c5dc53b78c9606129dac5f3276718f43b553b19ad616ac9d7c8b110c14eb62c5865e9ad70fb46b552fb8c5e4bea9d5c4bd26cd4ea64878bcca74f43f423390f8a74b493442753a38c5e18840c053a191fa35d43d983e703054e7e0b793728927124c0a08876a73b114c38553858e561f3220ec41d27094e6e1c48b56a7331b040fe53978b1e04829cac00f01114c3e2f8930ea727027401448f5813a23d29c8c41d08e14e3e073855ea71b1bfc16b826aa64b4c942a3538b8af2156a9c4c5730aea30b29c3c4830c614e161cf8470a70710849c0c72b23b14dfe25c8794a6fb1214299537b8e521f3a9bcc42b0e661f3a9bbc5e903394dd693b87c8a6e71e8c1ef5371a45a12229b7c64b0c614db621392770f954dae4458832a6d31a9424e53678ee60df43ca5365896a17aa9b1c6450cb94d8648687aea6bf02ec5ad45218b4e301c290535d8c76147460385a6a6b71e7445d5359911a24129abc3bd10eb21d448b5355904e241a9a9c7570ec54d461be8792a69f1e8c3e8534d8952155a9a5c6190a3d4d2639487c8a68f163c29b53458c5a14da9a1c4a324a54c5631a85ef0ade121c98a534181a600a299fc49f0d4a14da967c0db01c200a2440c05f1101477e36792cea3af15bc24391df0cad30a63259312984f15e48eb4c238e7e1f42610c6ad09412b9630e8182919722944654a5b80b208fa3b5d2a10b5504960928a5b15ca06b46148645184215843b54c21824a296c57281ad1852191461185ed0bfe196c2c88c2098472b940928a5b035a30a432293011842308c6138603267b1f7432e4c2395ca049452d806d035a30a431e8c230ed54cee0a4837b02c14ce697287aea5a31cac3e84c258c8a0612611c58b0b02308c612848709464b442d353378bd2065a376c6ed257d4cd60228180a66718f409d85aaa663054c3bf843d06d94cbe0f687810d954cb63bf843d0fa14cae02a8088a65310dc993c7a30f954c964528822a64717ec09d8c14a643174c3c946598c06196298fc68b263b13f43918556a63705d40ce5319807a0222977cd610b4d1bee95787c88aa71bec2a98502a3e713ec2994b5b8946150a4cdc0410935049609289998fba4a72485c64523e50e760aa890a824b2d6c2b0839d15ca30a44cc8c230ade15946108c25010a4bbc0924999873a30a45ad85611332266c98c8c210ad23094948c12700f602049485319873a2d6c98bc56125e3021409351dfa3be169a948c4f70c9648dc8f085370246060438880cd2522127a977c0d725e12d6e977859716b54c3e24385a91857146c603c89b115d2d6e5728c2903462d6c9878c0718554c1643291c2982b18d49824c0782d217ec4cc899b0c72)))) (q (q (ReplayFast.packedGroup 6 0x2bfca0290f8867f33342c1839f06ea0cfc63f8b47199250942fa813b26664ebc9fe433f999a160c1cf84bd067e33a40b4942302d231ec3b98c93283a4e9e0b48d47a7720602674cccd073e0cfc63d8583176e5094a188c928ed70fdc25dc709283d0cfe2c18765282e04ec25d83e7073e33343b58d47097a0dd499988b310c60cfc18883fb17264e9c63444bb873e160c66694170ed6351c25d81db18d112eea0b813b0eca160c1cf8ccd0ed6351c67484bd06ea1dcc0a484bb26664ed445987f7267601a4a1693e5191650be2ca8126a85b1f4c9e2c42108e9351e3b2813b097a50b41d6837508ce3c0c79093c50826351a9e2c3ff0f3a4f123b5d417027633342c1839f06ea1dac3b2877118d20fb43ce8f1d07fe3c0c9e2d3c518211dc60b494228ed750bc3b994170276333425e85830eca0dd4781876b08da0fec1ff92ab183a1e6c9e2476b8ee2107c23a87d30ed618cc3b7477182d2060c31e87710c421f4c955542fa82e04ec2c1839f075a0c4c3b28f0d250e04c40b8819708ce50b61f68f1c826b05c409a5417999a0e7c58694271636505ca168a2528662b24216942f237e03540a68afd250e10443b290fca8672c6c586943182ca0fb43ce8bbea85b3334a138b1b073e2c34a16942f1592104c41280b9020a2bf42158765218550be0b4842d033150b63b2839f284e33345868b1b016e209456484bd0ee610b48df85e9282e0dd4a15841115fa18f49d487d3242d50ae8df90fd029a4a1a412c413104950a60b4817e904b052c3bb816510d620940c754278b0650960b7942387f605faa10c14d2525507e3c9836b0f7150761ba87d308da060c31993a8a83705a40c154198d261b0aa0bcb0d06262c6aa0ac6d500ea504e3ff88e0a52b1e8c94a87caa8234af42b2854589e61512a07c2f51c5150360e792aea817160439485570c561f32988c1512621501e20f83f908e9500e06a819892bf190c4af4bbf8626104c5df8776a7f717cc2fe8b2ea7bb1f849ee53f1885203540cd53dda7721974941c5db0bba4a0a9acd3590f2d4f4615591eb05454ee63118621085a4cdc9d6c42d0f954eae44784caa563193c95853258e561d2296fc6432759258e30385930cc1257e2c6865e90d3039c0cc477782964b7a3bac16b0a0618c2376c0c306934c940c7433d82d6060a04dc59b27e2258c4af8b1d15960c4c0b284130ca218f43ce83ed077a21c4439886d10be21a4412861b121a35ac19e83490696063c3db813d02721dd43bb809b009e1a5c3764ccd8fc2160c32281890c8a19742ed8467107618bc3e5483b8c8a06023b7c16f07f6060a290c63b090e14822e1c37516f22aec3ce83ed02763c741ff8ccd1e05160e2e1876f0b064f441cf84bd107642449d58b7915762e1431e87d526664b945e653ab873e4f442c1876f1076424425e8765026e0dd49d58c69161a18f43ce83ed266622cc699886312260d043db81c50e0e4ee460883ff05554ee69e293b1852e38d29d5c6350b5634cc48986350faa2f340d18b00a1234f6463d483b8b0612f43b78765073e4f44944813706ea1dcc84893a710761f5431c93a914ef068c58c483b992620ec1f68a76a74f052c328889f06ea1dcc31e85ab0db223f43ca86cd11661fdc43193b50faa1f4c6b58b1b13a2274c25d933b19164f9403485950e9e1d4427486a523e14b7e20991c2a1231dcc25e8d471b072edc5c88d7b8faa18e49d44d478ee618f49da85ab0faa22cc6a38b928b87191495685c29a8f218c6b54a738c3624522e1c5830fc2191432e85ed25521dbc3b292f3073e4f44944813706ea4c642e18a7316f22aec5178b7d17061e741f6806d1b3e0ffc6bd8ccda78a2d5a539c3750ee629cc5c58abd172228c40a484bb00da3332539c375062635ac8488d8310c2045c4588a3b2666283a2e1c6450fc24aa42c1865d0bda1dbc3b2839f27a24a2409b83751a8e170c53983ed062629de20993a694e729cc0cf8a8694e71dcc0a386510976067c54145c3a7ba170c0cf8a728b87051c328865d0bda197c2b092a90c7a4ccc699819f122629dc5e684bb0b9e1e0c96f93ad0b85351e32887e10c8a19742f693d1026e0e7c6a38b0b1602166c31e879d02ca16ac45488bb27824eb458484f3160d351e32887e10c8a19742f693d1026e0dd40a58d471446286431e93b09a8f4bcc32287e125524c642c1865d0bda1dbc3b293ef073e4f44944813727564f046bd80eb020a351a9d5c773022e424458c8b130b3618f42d588a90db222d447e93aaa1230c4c84d4e398ee64ed2635d2ab0c4236ca633c26704da0b743d087d098bb16ac9d7833e970f38d413e90408edf10b493d85e90ede18849e64a7f933e201a3b7d3d1085a05a40cc927b0bd205340a1804327f601142ee85830eca4fbc1cf9289026e0dd46d983e708da4aac32e879b0f4212f4136876f14fe18e431e8c9318f6310441d8e392806317253fc7b7122a244c458885f0b560cfc41d87d51212463c8468773076e319a41dcc93062631ea3b7c46d255618ac3cd927b0bba19741f3842d02d206642f493fb073e4a241ba87070a721dbc53f883b062643f47208f83280e104414b8c009077323c3848c1c8ee34ed49d48c928edf1f544849117231e3a1c8748fc3233242343b78771052e1a5c23d83b7056220ea53fcc110e1231da2c1c76527de) (ReplayFast.packedGroup 6 0x2746c0548b8daa522645f883ea90f0264159946fa8de0c12a42c6c50fd9520e0889476a31b017c0794337866e0ce47d050c3a31a430c82082c921c952067c99147043242b28c6d481231a0ad4838548185620afc845547f8432087c6b8547d813a0b54135547b806e122491680aca8f300bc8db52218d2e51d4910870aa8ef025ca385475806a46daa39c4d9248951c637882b5061251be9d28256a8d3013ca34546d85ba09aaa35c3090fce02baa34c6b705720c24a33d25f03c549ce3319272a8cb025c1578256a8c710a4a015461834606a45924f138bd21f243e586c505c20d940fe4f099e123c4c7c5833321d93df619c832d1ec53c26a308f0906723df2a30c32b065a3b92877d0ef06720cb47bf50ef9f1e0ccc877545f80ae5122a2ec727095e155a984c64709ee15e438884950a61137626e869f0082127a290c5f10a413c6e1388eff1e363c9c1508ee51bb200d410c9308a8b717dc2b48656a8b317dca2bc6390cad51562c2874aa8a738a47b382972171424e1558268a08b010434f84dd09393f6614e94289f8f0e4c1be839515a1356e6ad8b4706f631fa6adc37d072a2c326abcd5b1f1a3d0c1078d569ab7356c101821b1ac5356e6c782051ff935460e081bf03863f648228fc7056e40c26a7cd51043208341128d4e9aa3354410f82071ab535468498d50a8a33ddc1498e36a89f3dd41498e34a89b51347cd8e5b051242daa26d44d1c620a1c6f9544d85260a347b7544b8e5216643a85449807a02327a9d4491ea6385413f8dea9ea70a147a954499cba3e7413e9066a88f081c1068f66a88b0b5c0fb4995932a0c4c4cb53e5a7ca11ae23581ad034628c27cccf991cb20a2485a4f53852e3d4aa21c051074d5106189837b163950fe459886306813eee7af8fbb04f23dd2a1ecdf71f760a447ba543b9eee37e41488fbca87344bc1958fa691db41cc86282771ccd1e5e4768796a86f1bfc134509384263ce27a7cf4f212642641398f7ea12709e413f8f629e9f412c818828b1e9d3f6684982b105863f62849d093055e3fb2a1ad0f31f060ce4786542fa22e44343c490f2a85b50b46f382731c4950b613e82771ec550ae708903105123d3aa14c6a703a522063628880a84f29fc8db54238c82180c32e541d8f9a1f3c3be9276a82f05a49758db118f6119c63e54058c6e195aa00c6770d0e1d8a9ffc6750d0a1d8a309c42d18f5038e30988b681bb038c06e8028a7fb1d442a78748a7b7010c02385bca7b3020409353cd80f6049a9d7c64924314e9e39485850e9d20962bc8824a6ff19243b753679046229441086510176128c45b86130a854d2e0b78184a5bb1d64469529b82e24b648df8169033205040a8929aa1231d8c35485bc9b07188431183e09aff165437184ec9a8f20640fe4ce989fe00a2666c55d0ab6179c316819c9087181442141898c9205040c44cc98c9236ca63dc17118f532562a188a50ba931f68f0927c98f74b74277c171033606640a884ee98cb4abc3e74c5f819603440144a7782da05ac503c08100f600a20bfc17f0c46062249fc4171da522363ce87b290d7162409348258e5213dc3a785570dba1b842f293748e5f1f2c39787cc8fcb15f4394874e8eef1ebc054934a8d6b10848e845c3810a50ba2c1c673064111f62c2847c894f1e8c21093cc88fb035c091433f82d2060e325818283b7107c23a419782ea066204dc4b101a61562028d4270136065c0ed813b067e333425e86350b561b6447e80510b060e7c3b29269097a18d409d85ab11661fdc1ba81a30db211f40b0806911fa170c8df85dd0bce129c99187991e6a158436684c708da13b478e83ed18c9129e0b487d31a8d11f60a28149237e170a0edc7df03b511ae55e81a71431076e19f809b0faa0cfc04d8ccd097a065ca13876500a2160c0ed876d06974e8c3e541db8c6a0dd49d4847506ea0f9c1ff941f21d22b8c09ec2911d0d0146210839f0b06333419f809b097a065c233846b03b6100c216842b00a22c043b287d502730fb48c140518c6a0dd43b9813900a21f549e541398ee62af43ea93a880a31dcc31a859b0c9a0dd40ff814b034e014450c813d06960cc419984a7116a04e42d386d911fa11f209cc1390faa3e8c11b917689730214a0044a78ee623ec23ec7d50f2504f63b986350b361934433886b10ca1b6444688fb0b4e4d9c09cc48509721b34589808527fd01460a58139027a1dcc31a859b0c9a1ddc412886710d6219436c888d11f6169c23e805126ce1a4425c86b50daa236c25380c3017e24fc3f241db82761d943ea8f34832f0cfc04d8ccd0b060e7c1ba81972852076c9ec87730c721f5425e8d8303462c2c58c87718ee64ea20cbc33f0c72026c3ea8ccd097a0e7c1ba83fb032e42443b993a914ee360a0cbc58308da4e9a04dc09b073e160c63e8b45140e282419f819702d21dc464a8313035a2ac46d8842d02e2066494380d50192317c014841101023c1c0ac8d7e832f026c66693da82e305c40a681968137160ca12833f0c6a17bc2c1839f0eca026c09d9333116634cc431891318f64dfc0b481ad15163c0c0bf816906ea0f9c23383ff0682065c0cc8c1f04e617a40648c671ded31ee1ba83ed0f3a35ac78e83410f6e0ffc781828b1825026e1ba8b0f013610b40b48b1d07da2c3c1898197285617a40a68411250e)) (q (ReplayFast.packedGroup 6 0x567e9d4846aab3b56742ca8765084e1f7c3bf87cf0e52469c79a856502762ec2acec765084e1f7c3bf87cf01221ca40778f351dba04ec51d8b73017a2ec2acdc3952b362f1443b937f09222de42fc863727522f349a9876d122a23349a494050aca2e02acdc39528862e0c09d87651e2d563eacc958ea7af24542b293d6aadb1dec343956cab33109c3ef877f069523b620a88ecab2f0fdc7d0558fab1e2f1443b937f0922068cacacb010bf218dc5e6876326a624543aa88cd280a159458493498fbe4d22ac7c5f90c6e1934a1281a31616563c5805593978a21dc23f84912b231d8c3bd86870cf61f7c9b6558f979a05943ce859b121a245445d88cd1162501428385a6ab1b1f7c4024875849621d2a8fc637160a2c04570856f2a3e33163ce8cc4ab171c9493b55898e1e1a2a52dca5b0111512ea258748ab0f1f7c21087a323b21ebc31887210e52140aac0c1a72b0121d643a83beab0b109c5e14cc587de3312ac1c6df0e9a13f438b55818346285aabfc1a7035a2aeaabec421264d55ee38480a90a3d55e63ef842108e155de21680d7033155d646488c12add55ce2ed9326a6a31dcc2fc9350aae312a4a79556f8ee64d423ccc487232514366ba86d90c7e17cc2d3850d0f3155b625492e929e60e7244cc6ab0ec51ebe3d191fd07c1143628687ae8eef35d444c863f0e121ddaab5c13702fd55a692285c0aacf092c1df556582de0ff40c2556387e61eca43dc46510f6183aab0c13f028200a2aafc6dd0dc249daaaec72b08760bbaaadca8d163e067c5cb555996f62c0c0cf8a74a77710d43d1816f07fa4eeaaabc16d030955560cf8b9aaaa709b433892488eeb007c2d18774aaa3286c0e58a92aa9f2c445c4819f150150fe89d914f0a2e39527ddcfbb287e0a2c1399086a87f438413f9040a26b50fc35f50779c9244c4aa591330a2a1d0489a5039a0720a4413b9076a07343241429038aa9b19c433c86e4aa9744ec72a8513228555260b684ff0149551e6ed8dd30516375aaa2c1c3037e0dbaaa1c1230e7e0bb2aa0c44d08aa117485f444da15e115c8924447888e1154226845d2161111e22390a108ae4462223c44f088e427aa9fc4350e564d3aa9ec68523c14bbe2f987928f33166c31d88b8899317f431f848700f34bbc264407780ee000403c47918f2217143cc535b82ca4d6aa9dc77f0ef20c8a9f0c60102764f82972d2e50b4d16a631d85a8a9e353c40d281a9144953c656481b1141d51fe068807b023d488614b9220a8d30834a34544186fa51025dfc165177d319e04e8c668aa7187c2a94c158bf230523cac6010f29519613b9464a88b0874a3f540b8fba502a94ac43725294fae25e93eaa68f192c9a353fb8c6a53c2999c6c528893c4e0318f12a3e718049fd4ce98c9647ca0e5c5f5266506d60da81ca891b00dc246453b85ae14ea3d8c6030f6115762ae855b096233a2a9cc77d0ef249dc8f887cca4cf167493352a1a542169a2a0c56909461502a9bc59d0c9254d63188553813e154a3cac77307121e52a99c175032954c623f86850cea1924a89552f8fb21f544f5552da23e391428b911aa80705a4a01552b82d2518aa94c681004609b44e989a5135a2ee620a8bb8aa4f18840c2552587fe11e2a91c0f30245548623f84830c96163c299551fa7ae2452a8ec5ef0c7a1f54456c8ad0b55546e3a281268f7318fc3dc83e702fd546634286750ed115de23f84830aed190630186412431545e23f86850cea180c3209512aa2b10ac23b55138ec64862a88d4592a1f231c6ba8bccaa1b162429954f7a86a3c5c1958ee89a9f353c498819f12b9353e0d181a7123923be6a794f711de3d0c10b8d6287a70f4c318550b8ae21482a84d50720b20a2c819550784e609fc854550580a211e2a81c13b1e2d54068598ec1056641824fac9f50aca15bc4f749f593ea15a44f654ff8b0a53eaa7ece271c9e09e470954fb8906120494654f98b2a021aa7bcd4f1aee3dbc1028fe2a1ef19242de50f1834e24aa7cfc3c106493e067c08f9f1f220cbc8904f9f86560ca47cf4f819f0243c419a90f6a9eb277c24389e2a9e7033427f8558a9e317bc32b53398c7a4ce42d54d579a9e355a3d8c6410b79183e3d8860f0f7153be05e8a2aa9db53b45fe80b914c153b606180bb14a94c1e2fc9306a8db027437f946ca9d7068c0d38a12a9d306b451554e78d3a1b92a72c571193d538e54a819f164d53860d38a1aa9bf0b6403354dd83462c8aa6dc00d001e03caa6cc1a315a5535e0e181c107c51d7e3af868a91c71c1434541b7836e238aa6ac059010d534e33c826aa9a3068456d54cf835e2ad2a66c1c104da1a0401454cb835e2adaa64c1a103522bbaa63c355298b1b040fb54c384320a2418f54c18d4208e401f81d6a96f08cca5b54bf8ffe20c2a3bc27728ed52f636281faa977016402a82eaa9732e742438b9683a31a540e854b78d8201640fd54b58dde095aa59c6c503ed52c602f81f498a3314405d8a66a95f1ba438554ad80b207e2a55c05903e952a636081f8876b03dc025807287670ecc1da54a794fe02aaa52d2330155528e0269490a9431b140fc4345868a0782a4fc04d03c9527626386d4a937015407954998de2095aa4bc6b30da916b62dc85aca92b013c1679490a8cf0014a33549382be01caa48c6b903c5523e378946ea91b) (q (ReplayFast.packedGroup 6 0x1dcc31b8b81026e24124b5c6f904d124162fc91bd120a233412994052676158498645d195761744ac693ce8ba317e431b85d112d625b25c0c5f9072a567a4b6cb79072a4ea24b5c3950fbe109c3bf89850f960f9c3cd89088ba317e431b85d112d625b45bc8b830fbe2f3437d891517022334a8f45d1930a04dc1f383ff072a1db42fc86370a0a1f7c21387cb08ee1e6c1cf95850f651426564850907121dcc30081370a0a18fc9da8bb70b3a19249d492db172514265c2958d15922e4c31f8b85026e18041ca93a9179a0fb42e989151226094c42f88c10fbe109c0b083410f2211dc10f839f16a511ae25d850908d61742a8fc565280911ae235881386864f3a235c81308d5243e3ef86fa88d750c4235481386fa068c3ef85f902961dcc1a1890f07fe11d4a92840328860e9c32494312aae06144a489470f2655840b188fb00f6204a487c5f90c6e243c8c545d18a12174425d53cf87f64f3aa61c6a7249117462e895ad2b254e0e25e85ab16851746ad685d09f8f1f7c9c145d18ba250c49f24b498fbe11e22e8d5a10ee604dc1c493b502960d0ca1889d313a2324c8de8649028231f43ef88fb030a11d423c80f102c6100c1d3818f00f62d22284c4bb0ba256740d195ad0a123f1cac0450996021e740b285f90c6e19442828bcd07da24543ef88cd1a26460ca02861b2482565435185090a0e458a7e3c5f90c6e04dc28283e707fe547c8c585951226049c42f88c10fbe02147e394c2ab3b12ec2e8958d2b3946161c983f7230a31e2ad7c42708e923b6a1b88ecab3b068ca94839f130a0dd42fc8637026e14141f383ff08da462cac2c9151226233442f88c1280a1584a61c3410f221b343a787510de61c5c35190e929863a1a9a0c0cd268155b606c8122aa53109c68e518b979a31e45715185838e244c42f83409a3b1f7c23b46b584c20f822e8c6510d6a2c343ef958d084e1dfc58d80910f9e1f2c0b28afd0e321ca43cd863f082a2cfc68e84f3018622e440f88a1031e17442a446b5897656b435a4c798e120fdc3074be38d561fd243ac74502451ad631f8147026e1ad443a863f072a2f8c9f28395028e18045e683ed122a244c129885f118205841a0879127ce067c10f839f14a12f8e3ef9585224a0fb463448758fbe11d44c28479080626fc4de8c6928860e9c0b28bcd028231f403d881312191ad630083e707fe1f7c31f86b50856024423b876d0efe0dd49d48c688d6b1f7c31f86b508ee2f8c31f86b50fbe04dc2828875218a463c733924127ea4614a948fa70a2e0a248c58c110d4656425f1c00f0282010c133959c90eb0dd443a8c4f189630045e6839f12262f5c42f81c7068121d620a8c69183a0e7c5f192252ad91ad6201842718d2304462581650f3a21d45e644bb8d6a31e425d8ac92b5a2e4c1c486010ee64dfe31f93a8897731e435a937f097556b61fd95ab8fbe4f12ad4c5850ab555a63248bc52ad1569e3518760a6ff0d0c3ef83fb26fe510c23c55a58eca455237dc7290df5566e5e2849d0b8112eea1895a32b3612eaad0c3e707fe12ee25d9593a8622c6a25dc3890c021dcc31f94310976307263cc6b518f2564c5c255998c9218c2ac9cac92b2656345c95593872a180431f8bcd2752243448a876d0b9e4af445884270fbe072c3e78bb70e321ca4ac98bb3174e158c9294c798d6a31e4586863f0ca2109c3ef877f2b1a1f3c3e5809116361ca43cd8afd02ca2f3459f8415121a13cc68e88ba98f31ad463c556d838e0bc47bb4c79ab3231e293ac59d0c0a2f1443b84932ada49d2acec765231e43a47e1908d056209cc600559b87ee3072ac3c4a924cd26162138984aaeb0e549f05091a12248ba662c18d1db931e631f86010ca20e549f395a318220fdc384941f0c1e1db42e5890d12261f7c460957d0f2231a436681650f3a22ec27993a718f12f0e48a85cb0c352e3e0f580288f730274177476b81ca00a235ac7b90ee61ad45c7837d0bf218dcad1876b156d2e3e5c783890ee617e431b93e1275246f448288cd280a15bc5c5937f17492e3e5e195a30b2a0e243b985f90c6e2e3c9f0876b16c52e3e9bf8b8e97870e243b985f90c6e4ea4a12846a8d6b1ee40d186b52b461dcc2fc86372b0e50142b78ae706fa1daa35acbc32b4616542fc85052aea50142b294310fbe331435a8b16978717e4ac394050ae650c450c83fb1785561e46488c126a1560e2b7857314391bee47b87e50c5613f436f86faa7af10848ec4b8f8bf218dc28291bd11fa24146ba88cd280a15945c78cc58fbe1ca447b95830fc92e3e5c78cc516c12f0e2fc87df084247643948bc3280a15cc2b28a2097871dcc46488c10f260dd45e147b98f724f5cacc8b838bf218dc2828b7d0ade563c32b8b83118e16743248d75179a2de496dc3fb02de561a3dcd3d70346566cad086490bf218dc3b792db0ade195c4638d750f722f3438495a315c54b6e2fc8637129e2c4c5e68915119a1f7cace94052b22158434e92da94b7296c12355a387fe05faad0c5f90c6e1d94ace856f2b1e195c4638d75179a509458c559d884e1f7c3bf958d231e0244589841515e9566e2fc8637160a15bc32b88c71aea563c58586490ede2f34580558f8bf218dc8eb53d7ab1e566c55dcabb0bf218dc21387df0efe56343e78abd0e522f349eb8ac4ab37563cacd95932b39) (ReplayFast.packedGroup 6 0x1f4403493532b3a430a877c77f0e56079caae87d105d2027406891b903820dcc0148f818bba54c2682c4bb29c607fc083813f028204dc324859d0976267431f80f521de100c21d954502ca1e745e6890d122a244c48b886d04a6217c460887f0f221b349e683ed077e0ef41a091251a0a427c18881c504e61f0455d8f8109ea51c29e6c99d0f3a059409b83e7080205ec1df834104920714abd82a7047e091c38981bf03da01a4ace8b2712ba2bf4232927700520acc318809f279a3afaaa2cc872a7b068458d53cdaaf60a9c0148745013e048a877c50521de13448978e47225a490489385130a2e44a43a2912aa1df1dfc39581e70fa21e7c877518b8d564d4a78acb2708122c6a5e1cfc31e6a0ccc88b44d189a2103c2048c4e89a30d2c64341078922041c0bf434b882a314a083c4bb020e0eac324818b0a0a10041a595690b82134421d94e3030205b4480849d001a0204093811f0b0a03ca480c6710e262402268c6490efe0eac0c584d129c5240613782a689a34e8c3e587d12a461cfc9e6434b8976041c1d584010c92062c41793ff0696100c21d94e31e2a4e8c0c0890102da09bc26887630d0e2f0c006808101e6047a78ad3ff105e19240c0816d04de13443b186872b8e2f0e324818102c618fc25d899d0a0a4c0c8f085bd00f617b4093811f0b0a02dc5e181a116362cfc9d48bcd09e6172c55d890c978718fc4ce8651164e321c6558f150f3a2f342798bc286971dfc1a593ff07561004324877f1aae4e8c0c087d102da1cdc3958d81054e06f40e691e09aaf00640f5815523aa0dca268c7130d560a9a083c4bb133a19242ce85050922041c6ab922f2ad2170478b85db0bba3e4c19994d1286a462c24e81810082481c6c8867b043e13448a3518b8ce63c2690381809aaf141425d899d092205fc6ab8f190efe462c7844d5789761dfc4208491020e1924a688d570b7a1774a9e800d002247541b6836f087607e2420c66f108154f625d877f2a8a10049ff882f17c654f421d94e3030205ac0b691e123aa09bc1b780592a35538ea71818b034253c2a9ec77f27fe0db48ea8019003e48026abc505248a1aa498180410ec60034008867b29ce54f421d81f91aad5346a688be8aa7b4d4c3bf87d10e56567a248c60510ee2f1424895310ec61a1c3aa849325aa05b48f09357873a5652083c6490976267428281071e3245548c585bd0bb612ec4ce8f08a31749143548f950ec60ccc3ac90f49e134e8ca1f95bd2a95041e25d8107133b0e3c1ca8b26820f041c0bf4243a2460cec7c94107897618fc282818b048610ec201877f07ce1004ae481072ad23c5c7c993e5066605943ce93571799041e28284bb0efe062c121843b080257241f387c10806192441793ff2a7a00340078011039a03a413791d503020a9c0b1862d0e0e1d143a0855b1e12091c08385ed1339041e0c5863f0c1e507c48685d30b9603c40c793e5020e462c2798aaaaa7b192496a816b02da4754a9e55c98c9206040b5816d2b9248bcab485c10bba55ec23f954523c20204ae5d2ed048d572641791d504de4ffca9e95c7839a0204a8dd51b054d54f69818b8f0b79090e0bf877f2a7a26ac32484012a46090aa9ec73b1139090e32482432ad21704123804114b5090e4d58649048600440e691d5048e0db42ee899c8487022452d82430d561d8ca9e8180aa474e8c0c087d102da1cfc39587292a4557160fe84af0d8a157aae1c23d243e091a286c65102ca1e742864ad995b201bc5114c21808e3082ae0c49b008a05faadfc6f904dd56f639c87c8ab770be469e55b980861fd2adbc2d923d556d602194c2ab6704bc19255b18512397295bc601256e5672ad0c1f503ee018c40c559fa3aa1d8c1b4867b0eaa07e4031836cab3b18040a38160ab37028c1375595895a499aac9c6f904d955ee03d81eb04790c6e0de81c1054507ce0e1831b03e555ce5c0959aa79f1f8421095730cb94efe3178184998b19149df45d18be616aa25dc5d1279e564cabd818b097619143f19301255a4f0466283ff2aae11d4028808f031636fc874811700a24bcca2180eb06aa108c76e902f04160ae45214cc5831612ec32287e30cba175c9e79593255a4f04abd8cc52306062c9f792f3288603ac76e818d231e108c87488ff29da09d48464cc58316119c9f792f3231e03ac6625593a79e55ec0c584bb0c8a04dc31f87e326024ab49e091f308f20f9c1fd93ef25e63a1c98c80eb22aa3b746df80f902be286451195858f3a22b2abdd3cf0ec954962ed85dd06d92e3e2ee85db06de55145c7482f8ce220ba9e7c18b09764d863f19422a6b702ec2a1535580aa021a99dc7e1084e1fa2986c39507262b6a861d0c315f943be1b48371029e0c9278ac601028e1e4c9aa818e9e1743bc78a8ee706563c2a1b1c36306c217aa96dc77f0f9d462e3ce8abb26c12e0e3ac889897031a8c35285c088d7062c235489da7461f422e8c17f031612ec3f194230eca4c0432292ad27821dbc32f85610cba176c1ff85d108ce463c0c68edd012203ba2e8c76523e618fc6918f3522aa056c8c5890d122a227445885d109e62aec571957b14312aee328935a8ba32cf49528b2c8a131f7c1be9154897712ec23585d10a1124160b783fb24f9204e02a80cb2ac117462e888130bf218dc4828abd12db1dcc1be93a8920b))))) (q (q (q (ReplayFast.packedGroup 6 0x62ca7881a90342573468d860d286523ee97b817f0c5a5722306d54f03520684ae68b390b1e191c2ce8d1b0ca21e8ca90816f25d64bdc318813f09f613dc586895b00522cfc0a5860d16620d46247860506a201f4273460d8ee617f425185cf11f623f445a8d750c1957463e091508c2b2c1ca188b148c1b18543069562ab9f163c32595c9024613eca4d8126a183163c325862b0c5e57249db4f1581863b4a68dd5cd07e60e3c0d081a9034a553c221865116722894325858f1e2a1d945a184bd0b3618f468d8b1b02ca1e745e688ad121a04dc45d817f09e2572268dc77f034206a4218953f21822bf42078d1a9e2b06840d4954f16720694512858f0c96256c4ae877f08861674860927d1e2a5346247884319d24d5a93ec58f0c96049c040807b23c249f497b956109f6572278ac1a903422cc42218f15034a2894a6886cf0f2223f44838d7510fe183c232870705ee14d4093812315fa125c068808ca18306a40d0877f0f4610c4402953f02de55943e88afd29921ebc39b840f05e640dc715828521815736aae81a1034a553c4cc8a1e8b27164c906535789264d5cab055a98eca18ac3109353092a56a2ae4c4012b8f1c5429b55a98d4614c2acfc63927ab17e49ea557b8e563992aaec7dd25bd4c862e39320aab3143c3da55518b2a1d42060c5c70181553e0d480beaa971cdc9a744d189a2548aaa2c37d14e9548e2f9863b0b4d3166394872b18b13abe71b8d7d01ee3abaa71c3fd030d507e3bf8431269d4f860b78180a79b1a9424c53838ee6507a9c0c3fd02fd4ad631f920281a702e406944bb8bfa4ad2069c0bb15f102fe25d80bf01a54d7e46c8806a5a31dfc21d8d088a1b1c0c28144c98ace147205fd3010a1a069405f40c191824c8205fc63f133a339c43d91f31332288c50e8a21090e13cc251856326ba169c26488a9115e1b3c95e88951136150c265851b017e0304016870901563a840394ce78c8a3412579d2e50c1d1436980899d1332143458891fd15e532562b884f326bd2bce4ce8a1b163e15c42fe850d16221914328818b15e602e43ee8d05100a2c8c0778b0309e6128c673877302963252286d301133a286c3228b1f0ae21f746828b2309e602ec251854311421434942d423164947f621a87dd270146263229564a30f10d49c050ef8c064a121a8c48106a1430e6ba860e933b06844ce4eab8e0e183a4cec99d1d563b460b78c249d570e544ce899907fa04941f38eaa9d9b1f744024eab8c02062c31f87090fba507c40287732ab13a8690787fa933b06844ce4e658efe10ec3e84d198efe10ec0484d098fba0242682c7dd2781324e3bf87c8977f22e440f499d8c7e062c0cf89992a9e26745e64adb827622b24cec9151162554443dc7dd28451ebe8fe88fe8b9f1dcc1c187928a1706dc026883480cf019c01440d381a6173c58684bb164e10343b98d5b074a041c0c5863f07e653c44ce8aef18f21c243d78913283e21ec57e88c10bda17f417e953f0f222cc456d85e50d9a1654285499d87fa559489186490ec91ebe38482f310f5173e08380d31ab6068430084bb18de1dcc9f08793195a23f43248d7518f2559409240d3820e12ec0698b2702de0fcc218877f100a1e8c9a7953f0e521cdc39f8afd167e103c06185cf0eca46248ad870907fa2bba069c1a101a5174e3bf953e81a712ec4ce810702de12ec06984310efe20143d1934f2a7e1cdc39f872918a632ac06185cf0eca46248c385151cc9173e28295371da23b3428a8dc881a712ec201877f100a4d3ca9f87370e321c843948c53195613cc06180d3195a4f840e585cf11524af42a440d38f46100c0b785050b3a1924a9b86310a061ebc05183fd024a1c2475582b11d41019e1ce81eb00f6034c25880668ba33604acd816d0c61142e04284ec89a3229445741078976355c08395450f3a2efc63781a11619041e25d899d1aae18fc28583ab29a21344aa28bcd122a244c48b825310be230443f87910ba2041c09b83410432087c232959d164d17464ce863f2a8a2f3448988c10f221b346ab81650f3a243443683bd122a22c4a7187650ba244b48aa8d0922460ccc3e08abb08023e4c27982a128aa3462268c4bb0efe355c31f840309a2174c3d9879b25a1174e25d8f15028e18044ce8d570a16534448a891304a622c442f88c103961e446498107026e058410f83408ba317442e9450b8a1604dc25d8d570c7e55143ce8bcd1a0a245425e88b1115a174e9c181a11959142e25d899d0c7e041c25e850b0806538caa28165179a4ea448685d30b9603c455d818f09e213cc05b8d190e5256a268ccb3f034232aa285c4bb29c6041c3b284bb0efe18fc8619545231e34645e6890d15764e8c732850b0fa21cfc8c350c38976430c2684c93995a102464950c383ce062c3bf80910e5655743e880d10c42548a6abc3f307da321a682c107026e12ec4ce863f1a0a355c20183550876538caa2816507da1e745e685c3121a2454489891701e221b4129885f118221fc1df83410f220714366824100d256745938b3115fa11942fe82b32752174c0c74d57a9c604fc0a081370efe267487784d12a8a05941f6879d179a243448a891310da094c42f83bf068209240e290c322b64ffc6ab940118f9430e2688137133a1004153871321861f2c9a9918ea1870a9c38987372a36) (ReplayFast.packedGroup 6 0xaaa04dc4f7261251743d28631013605da2e5c4a30ac6132a2ddc6a50d46486224bc60107121dcc9ac40679332019a24ac57b23dd11ae0d18b2088d30fecabc40cd82de033209ec7df22a9041e46688b10cae169c2b0937c80fb0e4c68d40678c1a041c0b78067017e01f45938b39019b0fec9db407d820e56b43068067017e041c0b78ca70c964edc97b83952aca0f9c09b812500fa1d9465681cb116634cc43189130682183c14593b080fb041c0b7860d00ce02fc65393b707ce0e5497b89e713ca163c09b8127024601a402a959d2ac2205427d8d751d564d1a033c1072b5a068c083860d027a04dc4a686390bf205bc0338b210c964edc2c7956507ce01f459293ef25e62f2445686d91a661e6c47e89132ade183c58187072bc610c4abd85350c4a23fc022920107c901f69db83e70b1e4bac09f894d129618e4093812300fa015458f956109f60334af189071645019e09b86390bf2019c59291d71792305458f8d330aca244c5918c79024a559430f88f680cf04dc4a6894b0c7217e40b7864925d604fcab2812518f2245448988cd1182195cab785610ade15945818b1f164612a4a798067230a2b4a09ec94d0c7217e40b7938125ee04945908c79122a244c46688b11182195c2b0856f0aca2c7c591956f160649d43b28b252a46121428984b907562b4c1c98e52820f125c09e81071672163c24b813d16360fb43ce81071672256c4ae846b024e048c02a85bb276e4bdc09b8469097a2d0c248c63d115911a61ff8aef00aa256c4ae88132ac22bf4674809d082a092c20d908d08d241c209ec49708d6041c24884950eca18e42fc858f2a42049c0918055027a1e741f694310b9604dca8e8b0b084e1dfc3ef918f0122105457d45cba5ee4b944ab85ba827b163c093812300aa54844a38b190b764edc97b8137027a0ffc571413d979234cc48983f70fbe183c09e90e88b77192c31692ff23c112562358497020e124424a85ca80fb1624247886b00fa33a40144495827e050432586390b1e5484093812300aa2424a188bcd122a23342dd849507fe1c540c28a038c5a4d1a2ddc5bb091e33a429a95610e2256444a144958b1e049c0918055289212544a1839f2a5125462138476892b163c093812300aa5124a90813f028200a4409929119d2027424a92491406516c5758b0912a22be2501cb0515ce2bd44a8c42717712426a90858f0c72251c0148c7d19d213ec06683e7091e4d1c58b8b130e0e241e861945a8b974bdc0b5816d0c5a5484421864b0b1e4d1c2e581271702006c0e180130d0e251c0468763286248bc484894291f718b40c245cb8b9623b6093861580aa048a248c6390bf22c545e68615122a233445884270efe195c2b088ed165612443b28b370b4e2f2424281372b462ba43ef84b9012243a456a82f115ed12463bf842712a62544248849326ae005c63e83ff15d2124c4a98951162a049c09180851026319c9128bb915ed23b6a2d8b350fbe4dea24bc49708d6068c083860111da23ec1ca81370b1e049c034803d2b3a050c40a87f7025a35d448393b70f220f9c3668ada91f74bdc0bf952107ce18b4325858f268e049c09185330e0e0154020860f23c2245450188b1039523b66478cbd0f3a0fb44b64497834611ac08388ed11f6125a634c5b70a712e3e38394fd050a0a4481948fb827e050409b83950b1e5484093812300d20154ace92b7102a1fdc3b687731aea241c3c886cd11f60fb456dc60f0e0e1f7c3a848fb93a231a401484270fbe33a43e787cb092a562a24bc10708d6068c47692f702d605b43169521108619242c79347024e048c2998b8100aa23ec24b9201011a1a1c4e88763286248bc4de8909873e2e3a476cc8f286231dc3bf8427191e26143ef83ff01221f3c61c88ed18ad23ee08e80550b97192c31691e1092e14ca235c1070c1a23ec5888b2716420fb43ce85f908d62c9499c95df163d11ae306894d129611ac1c98ada88d718345888639179a244c460890d0c961e741f6894d129624243c885cb157613c42358b1f0d9e2b6e93e8ad291f7183430081a3190e1e746ab88fb195a25b631e8ada91f7183408381a3190e50c46378d57072a329c0c589e713ca49f41d58be911f605044b6880b0e2a100409281c71f0d25b6860858f0c9614dc31684f7276e55ecae748fb8b1e192c47d446b8b12123c299410788d6041c2fc863f0c1a579caf28b1112da2c0aaf3c1070bf218fc30695e5162205945e6890d122a1dfc07888cd0cae15bc2b28b1f164612a447b872909e218ac3e892991576100c05b85cd8b9a063aaf2c1a3020d4a2e030928aabc71c1c9a355e18aca2c8aaefc6390bf254743d98137122a4b94466856128b14ce65888b2716422c943ce86390c96162497281372a3a4ce41f38707268a4eda972c64b02fe4bdc1f3862d0a661ecc24292e4abbb048c09380cb00aa00a28efc5fd23bd576e2c78126a67f4cfc29955d98b1a4832aebd2350e15311e33a8028881f103c62355d58b1e048aae9c4f70af614da861d0c3118d573602f80e889a3121c2689342a867160430f86210aae17943e453438ac64d0a68dc6cf0f211836ae68d1b034206a43069432aa9f163c29a460d8c1a573468d838f034206a4aa7864b02de060409b8b0d168612f43b993b2aa9f57340d081a92a9e2ce2306d5cd0342)) (q (ReplayFast.packedGroup 6 0x2abc9c2940b27ba29b455480ef1476030c49f52c1953a1f7c5494f158fc6333a376c4a30dd92a1e3f192de94474b045438a9d1526559c51d8a230fa61d9421392db1a321ca45368aa901de105478a4a23aace28ec96095290346288aa94caaf1562288c1ca8a9d15261f8499d87650c42455402892a9149e54a2ab3d2c1153a109454952c1950e4b0451d8a7b28622ac2960ca8714f6288c54e8a9306f64f74b238aae978f1e741f7956695474b343178bca953b2a74b208aae953b2a7451d833b1561185e32888a3114e22dc4138616953b2f1c9808a9d0c8a1f74aae8d0526c6197c5518aa90bba158425184f325812f1e55887d726022a742fe8bcf14f61dcc45188c1178d592603281f8ac8f2ac4b22c7731af5590e9f792f301d959060d78a229357241c3d1877f07c226ac0bb563f8f46100256cc2d50d821fb2471c59f0b42189431388e2949f2b64527807100d62a7256ccad9165d58f626b8498ac7717741ad868284b3025c3778258ac731c5429a46838d0607ec03185eaac6f54bca72c9e70fae283262acc5518c21f5c6294c558fb21f5462a460da9ca2a5219dc7d70c190cc614e94c0865f0cc419d9637065e3c32198cee91f420cc47c156379e3a0cee19d833321f158d600b800f010d138e271808ea97f00c4a5f8074ac6720fc424963183c6001412b4ccd82a620e4af64843887e1ccc0738ccc8b131ca4957937486a316242498843091e33a409f83512ac158be3f193c0ac5710a44344b5595ba58bc52981ab17d658ac5fa819f27ba2d52b17d62b13322fd2ac2c63d2b0958b62c6840f276e05fc31680450a65103eaec840eac572b740d78beb03462d54212842d074e3472a87c6392a1d4d269d19348ac131b64b04562988da119c3e5562788ce0e92b12c34d250d3c6678c8339066643d278ccf1906563c3aa78c125035606bc53154e1a9e22afca708b269e3f3c7cb128eeb06623e12b12c33b065e3c3a78fcfa31e3e0ccc87d56239b4213148b456218032007c0764ea987da3aa2acfc7d52b3d587e4e989bf141a50c44bf54bfa97e06d23cbc5f90f2d58763ea87732b3d586e04e826eac33091c11f961780b207f2b0ac43702ea4c9c8ec85e928da0672010c0230042005c63e561390160aa49125611922a23349fd4c47837a311c3fa560f807e0762b06c09d04cd582e3ac8320ac134bf42d4560782ca052c209818eab8f192c27b85792b8d477606686490b3a05a46d88db32a564bdcab083ff019213ec8ee95f30c615816025802d01ee01d2b01d603055656dc15156038086202c3fa82a90ce2027416c826ea9e70154044800f01d90a5614a94f2a6ef54d49bb47b984d21ee4136434584120d127f5c70104d90ca61948f8321f20cd4879432986523e84195912286530ca41978f928ab705a49ac437986f207741898fea8963155c2ad84b101d1580610c9474abff025405755fd809e0ae40f155fb80b208ac04655b19eca3e341068f3aa8a705a40cc4295852a514c14395b0a8a70a54719829328a50a5614a8297051638a2a79d5fb29e6379414c9452a9e70a3ca7955fb9ee237d41468f9cabf320649b255f788da0eaa072c01d0036006400680e518be1662afac443071e31c2af9c70104d157c679a915506723f0aaf7c59d0b421da29dec169277957b63bf87d0abd720143bf826f0e021f22af4c69b0dc9562e3ef958a8c2f185c0c755e78f461f2246bc69d10821b92053c47b106e20f444288d70ffe12240538074abcb004400783c7053609b433f8324abc705bc93f55df898a1222ae7c3d11b0156f614e94c2ab3b4a1c19080190cf607f2acdc71909a15646381826a9af717e46bd53cb86fa4f2a239c7e108e5510ea2183a48aa718b42a9538588564e129f6c5ef27d94bfe2f792fe8b5317c42d452918e06566a2bdc57b25214d9e2b5936698fb062463e53cb8be64f2a9b6c77f26d94b8e2b192e29b47241c6d1558b88564e1439580910f421d3438892ae9a97104c6a555718e9e14ac3a4553989f21c12a94c08f1b7d316e05d80b918b5548e3a387410a69547638a85870a6d10d621a934ea9e70a446f54ea98c7217bc4564bef804e00540a14a4f949e01b45f7431d8d42220a0f9c31d03e5372e6e5810d1d514e163ef9384a9c70e541be8b02a8bb44ec26291488aff15fcab8537d8dbe4df29d8c5dd06e54e2e20a8c62a70f18e45e6537d8db61a2a9bdc58f2b914d662cf9386a6af0a0482147b58c721ed23b5c7290ed54d1e7b08fbd050a37e299fc7452b794ce627b855aa61305bca7152ff8c6a169a972c4f70af214da95bc1f105d14a6630284e4a51b1b8c272476b89ee4e2a06fc0df0ed549f636a848924eb221446e5201a456122a8f7c77f084e1f3a8c2c5bb2a71430e3bf842726f5205627b8579251912a62548814a18318b40c05071895e17aa755c4f315f1232e46586569aaf227c8f84d1baa721f2a633c6a509412fce1ca839315a5103e485840e8f5f1ebc050826a978b48942db81410b812ee61c1839b1619103e2c693b70c5a4cfa206c40d081d2e06184925f03bd2c5e43c883e8b7b16f498185be961702fc5f94b098086489257dc1c3037e0dca57cc11f024e02dc2b0854295b702fc59549578416528a484d5611789241e0e181c107b521ae0218be290c70d543e5481581b21cb494c47a58e2a) (q (ReplayFast.packedGroup 6 0x508c605863300f2303a1a4c8670fa650cc68240e38e321ca443386530e5629541a4878b0f0a1e249ee82d10fa6508c23b8ccf150e100c210842701c61346606838915d5038e2688c2d16be302c60c80c30296038cb0344d189a22efc5b18b5d182f18fc03c4bbf89e6193c061814b186a30c460b863f0b361e740b28bbf2c0d30d625186172685134660484d1181d0d2643393dd05a21f4c5b38c3f018611dc6678a87080610842138c351876307c60984a30ac605940a58348a0df0dec5784ecfaa2a295274fce9f05660af48374e9f9d9e0ac474f4817902e4e6a601cc0310cd599e5788ae715d213445755663a7b64fca9cdcb6727362ada75ccffd1d720b1482b4f139e2657e63f795f8a9df118484f40798be2121c2b184a300f14e269c48a5f0ade29728e6d1cd07c91c163108704a38b47148528ffb04023e2a8e2d1c51eda08247a051c5840608547f0486590ca4712a75c095278153a6a7594e9156d52263bc8320a5a700c4a4449518e421c12433c86725a6049416887d312a253bc5b24951a5a6049416887d32cc625440c59670acc74b4c09282d108d156ee21392db0e4a4db2433c8670faa4b4cb34812505a21f4ca77c42d08ed3de609d81cb06f63de2a0bc19f16c94eb67fe82191fb54cee05e8b60a5c73f7475282c520694aee24392e29f9b07742088fcd0762401a4d3c1dd134d474649d81a312cd470e1aa94b2a30b00f40a150c388524a6a7f6c42d270a485c31793369e7f066c0cc85e90c5e4eb26a1c1f7296207d433e800d09dd269e2088fec90df15f49a6486795de1f54578484b95c2052c55b42d185a2219c1d34817833e295a1dec19f14450b464d3812505a2194c1de853da60a29521dec2d1134e0494433831f0fa60ab41de842727ba4cec96d8ab70c421ca495692a901de53b4509808f257656ea1dec3bd0a7a269c09287d3084a205c3bf84270f9e1ca40cf8a60902f1f4c8618b60877b0ef429ecc0305a10ef616889a7024a10941de80c329dd0ef629e82ad10ce0c7c3e980ef077a109c99d8621102e28ac03582f92552023c69e4817863e067c52c92a9082a023c52e80711a850ef63e9880485a3269c09287d30efe109c3e5862f0f36188496d8719100a219c18f8375179646146228aef183a2d9430093050e520fb40a3816514aa30f420a80c3031e207c410882310de1b6440b884b077e0ef40e58c4105a23cfc5e2c1d517893cfe7488f69290a0abc79f42d186660584102821705a146163e9877f084e1f2c3178bcb0faa4fa2601c7d32539269e43384430755219e4d3839f024a1f5c57888670fa64a74b3349a790ce1f4ca11944290cf598c3e989a7188a26944d187d7024a0e7c0288aef182205248e89295183a219c2088c03270a1cac04886212abe1d242ed918490cf0dd48e1886710ba4b6409b8d6aa3a3269c62287d7024a0e7cb3187d323a259c24d3c7d30fb21f540928af1134e068c94a8b66934f1f543ec812515e20e7c02889a9134e505cb3856638fa6598c1cf96652ce5505ea0b81ad14c959ce210842d2ce359c49f48c44ace31f546088b652cdf50c460e566da67e197ab31c3a5024a1f5cb3146ed82ca051c376566b8c8a197ab31c12515e210f4b3152d38fb21f5c62245a9827616a2619cc330ad24b4a619cc330aca30b2b34c1a316cd599e0d58a64accb508c028566383422d9a601ca550faa300ab30c04b098a01d4a0986d6acbf0f0419046d18d2212fc24492750da112c625880eeacbb2f443ec8bd6acb71acc36a88db07ae0b1c0db565984261adc26286952917522c0db41e5809a1adc10981e4acaf015c0434f09ab663c22b2ac04126d1594e289810f153159464178716ac8f56d4ab4536b8a262a6241dc1691075122e34c848b26d606d298cd319030116a6b2385a8ac9f2f2c317932cac9b4c442f5564b99961b92755c4a31d5534762158d1cac8f22a495e9342a78717f49e156418c7a17c44565631a8465692aefcf891fee080485055678c965592ab1c64b11f614e2a94c1c3037e0da2a44c6912bbd502e0ba87a3086e0f829e0c10b01554ea635c86f1058e58c276ac1e329121b4a6a2cd45098a3b5299ec43f01ce1f44315862f0abe179c0ce53058fbe3462071c823114a208432884a30186038c2a452c1a59e0b640b84c4d80be0b540fa4c49872a4f4a5e0c7f10df247a41364b6b86564442438c6ef012e02cc92382568c23168419240c18f3a0fcc1c783130ee603043089563275224342e3930481831dcc1de8bc1018221c25b4ca33017e2a3a204c40916d62de42038b6896d710142058b6a980348b40594bfd81fe03e46964bfb898a51ea206c16912e625c48f04409881210325fcc51728f52ac61428f4c955f135402d84b4955334f40858dc2953b31345b68413189129566008661aaba1f74601942317fe2fec6678bf9090e2b7c2fa84bb115222bc95e8895153a188452a86610bb61f2438c872926862ff252ac58114a92a76a118bff17f6333c5fc848715be17d432f93c114ab165c5fe8a5500da172a549c645267929ee40295f3286e1f22536d1830f1245d2121c2431e2d1ad601481770d691c8e391934c8ccf56841ad866694771a5c14b94749447288c55892c1100a29ec3b2837d127e510c8aa493f95622a745498a2308421d94960957d0bca201453d87a30faa) (ReplayFast.packedGroup 6 0x24c42b184f30bfa128c4d98bf7099a223c95e93430a864d6c38c80b7017a25fc4d68c35087e0724a5b82ee97ef27fc49849b3926226cc4ffc06d12b926ce00a801d011236b2071c56309e628342fe84a300ce25fc07184db016e150c45188c1179e173c4df40e3941a17f432785dd028a054c4df877301c654c45024987929a261ca978a0c930f1f6ca72495f810e139a4a6c95f13ce25344b9c9ff1255257e4a68c0b125525365fb897313ce1f744c389eb08fe005433e8675003a258c4af9423129a276c372808d29ea1b3c0388da692e72fdc09e89eb136625cca978066936730644a689db13d654bc4d989e318631814a9849b3aa422f3c4ef89b30aca30c260cc98713d615a4a979459119223048ef8bcf13652fde60c892b027a11fc25c89db17ee279c61d952113bd30ee2cb847f0d0a19d42828563241a53d43b0919097ef54844ef847f0972276c31b856917ed1ec63d893f50c8130d621e8ccc98634fec46488c124d11e3e3d98d750f1d304e23f8481182530664ff8c0b13cd304e30385912519302e3ee894d01ea0054011801d1816067c4b993630bb6177490b80ed0329302e0cf840c97ef27ac3ea9510940310f49668153107127fe0d6894c93c317bc8eb49cd88fe120c325950c93732fdc7b48f5504ee37b24c4c17b24dd25e631f859b090e17c455d89559152169a44ac0ed09b514c644a85ca894f11fc241864b0a6104f650084a7027a27844aa8979131227345e789b9080a03024c4c98913fb1e8c322816f26b125564aa813d034227824f7c5f507e625b24c4c955027a27840d789fe894f04f44f087d7140111a60ba9358827b28044c489ff0faa04f4234837513de27f46058137276a1db42534c0ba84a04f24f7c98913fe04f4a9889550bba068c949897888d311a409e4989998a04f64e68c0b13fa1a1433a8c1313721d8c500847f0c8227fc2fc87d5270e18e448a8913119a230432b8561131204f41ca8954827b28043ea813c9313280423f848106ea0e7c3c889890d9a1b3c94c89ee98274ffc500837d0ee611fc3208d7b13fd302e0138685064a273450080150cfa19d400e85a52a32302c4dc837d062643cc028898903f61fd47f88f830402426a605c5a5004e1a1419289cd07da302c5f785a52a32005433a8c0d24920ffc8918f1d065a43e2606d43529ee0cb41998f92981727340138685064a1694a8c80150d02008c33a80510fea25540a1832f0276119c7868f21076e4c141378ef6981308e4b074c038106049a5fbcbf7051209f481b4bf79c5609cc70b471f8df251f238ec71d0cd21c7a5e9c1c71ec92efe9ed81d896cf394c3c48e7c95eb1c4cac444cb82b2132a56fc5171cc5297614d83c72aa5269e08a830e934308d45f149978dde51924c9c6392c222f3249fc1ad144522de2f9956e89a3193c27988bb09a122b6322962e90cf35cc341c1051a8117567138de904e6384a2c1c4a3090e13cc2e592c90a8510a62148acf00da2f4a214c06b00de2bd2071c4a30b36121c45a85d5111e229407143df8b061fd21c2c169276d05ce2168429070a0d0c0b9899318f61f7c94a93b917ee1e7452a863915be17ec03c816925d636cc5ff91f707ce22b2173c3df04d619fc191417381aa10cca3193f105ce18a40b985dd0bd21a0c33c86c504da0bb2173c0d50866518c17382ef02e64ae2214c7df063e10b41a18385055a350c0ee807920320ab494a8f3f2c1a3f5c1588fe8876300fc0464385885a10a44c8831f12760e140e081bd037e070c03c8867132e0ec44d348678382070c0ba884b8f460f921d8c3b108223f3423695de885307040df80d508520b9a1d8c1dd082240147f98fd720320ec42339014904308f49cc82468407080c8534817817e26823c5c7732795147e05f8a6489a3225c28f414ba6022b9c0a58125133213423c2c43f280513460d58a5c869317cc9c1414ba6022b9c322814b255a29720a5c19f27ba2d72071c5cb00d23aaa03cc8670fa601e494e80e280f301e40a5812485a310f496d414b835601e409287d715e1038e03c81250fae299203cc0e3029601e2071c0e310ce1f4c667929d14b901e616880e30692219c9ee87d300f228ac4af92ad2546508c5af86210bb62d8cacd87c880f30b4432884a3069217f407188670fa6508c5438c03142624fc52f81470b3618ec03c84bb0f064b2a168c0e310ce1f4c94e8a6081c70d24071886727ba194c07a814b09a217f43c5872b14aa03bc40b878501ea052c3c5872b10ce4f7407187d3199e13441a485fd0ca62954077881729da1c64168856b1d6e067c2c594232cce2bb240bc71910ce0b445b08ab7094615ac05e806d0a8e3adc451858b0e72224c5af8ebb1b8a145c2e5478b829613441a4886727ba1f4c8f7878b16c22d5c55b864f09461dcc0a485fd10ce1f4ca118a8716c62d7c2cd88b5115212ea3c5c7d323de4f5c1a4814b09a217f443393dd0f0a02ec0cf8ae115c6212c3b993672c0d1e160cf8aea89a3219c9ee87d3199e2d740cf8ae68693300c532886727ba2d9c0cf8af082971ca41a440e382961f4c07191ef20de304a0a5c7d310ce194c1688ecf01c61e2c3c287d323de4f5c43393dd199e4e6c3288349102e13440a5838901862b9c57196070946208445b859b28462bb240bc7d310ce333c3c48ae11812303440b895f255a)))) (q (q (ReplayFast.packedGroup 6 0x1924250479b85c652123b7c697236d0f261598099296904ce1e4813323a919f633e876f1eda08347d5476f840e0804867467da03e3f8410c8f408c673e3c1488de88b93172431991d3044608846b146338b9235747ed82251ff917262e48633041608346c746338b9235c410990a68b930824108820f1aed080e2e482032b6208241088f6e8b9317249d68215043a3f8a2e4cf3b1e72088c7a142038402081c101459f8382003c011809d09dd156e0e992250ce2003c136415982b23c5a2a4d583144a15c459845478d2e51e2266c4cd05760ae46e644cd9c120b046e044cb85ba5232234c30724be078219fc4c50d22480442843238e664cf209ec43f10d1038e09e95ad01c5063e05f89f8827b038c191813d13fa279a09ec13d0676063a191c18f2a5e04f403381a921e1038e0718323027a19f44e3432381c60c8c4e9813d03462522191d409027a038c493819f129104f60c780e306462524300813d13a6167c0b486450ab61e6c19f89c707362f2ca8b89af0fae273c3b993b30c7a4bbc09b93a0867f167c071813d06464f744e94323827a167c0c7832312ba0cfc2129293137e17743b983892a6228142348137276a1f4c94a44698b3e0cfc1fd841f0d0a1dbc3108da2867f0c8c09e859f031e257430089e729ca0e6c19f89bf0ee611a4502813b276511a632487a308d10cfe217859e8647167ca8b8175002a009c32291ec827b167c26584cd027a0cfc0718323139215a42518949102e063c2fc864f139e166c9fd88c50a8e11be3b9814911690c8e20f842f002a1a1401386750b925464191944317de11bc1fc85488b933e04949433f986217240c7813d07f618cc4ac833f12a61594ab59306867f548419f891d026e15b49834633884a205c0c7813d0c6626ec3b983890c724f542b68565144654844fb46338b92063c1fd8425102e04f431a85f9035a55ac2d586d911fa231c8de951f124a54844db45c9902e063c071813d129218e461889cf02d210944d7877307124f549e98565026e4bdc4e54547884a26ba265c59f01c6151c26589c68a8f05d440b847f090210dc3d184690c66471c0cc85dd0bd202dc99492590e321cfc39d84e50b92063c2fc854713ea232a40fc81f24b1151e09e89f50a8a151c25189ec90474ca440fc5e9238d205e3ea818e8b3f063c40b80e312de04f44bf89371242207c9ff8823026e4c1c2cf897a903f1f54324881e904725fc3ea893708fe170440fd32312f5167e0b784830b3e19243d18630902f038c4fe896e8cfb06844a444cb835e25220c7c4cb2a42063a2e4c7a30906167c0b7936e899704f407189d7031e132c506896501c6275c0d181af130627ac20f8425237e1774a9886850cea1d8450489c312ca510c5f7813b06f63c5a265c96513f613cc0b786452312242ca8b89a913e64f7c50487090946158c2ff84872c124c3c44884ca831f038c4eb85c9198a063a2e4c965126606ac4f5418f92ca24cc0d68a0c81c7063c07185c911a2260a2e4c18f12ca063c2e481a3141917260c7896501c6063c3f1867d253a27fa266c47f0d0a19d43ef93b92506544a0c7c0e3075a24b4266818f2a2e2a1c00a80270b92050c0bf45c98d0a19d43b080150d02008c1ff826d0e2e49247dd8079102d15269248c0c882710ac684418f899a24b40b2818b01c60eb409e895d028e1e7449c89f909e618fc209818f260a587a0c7c18b027a193c3408023003a09bc07989ad0186063c40f8823117222942e48cdd19be0ad42a444cd8bf2194c496813d0346353c266894e927354846a74413882a104c4d69305137d24862b68565124254844bb492d925a038c09e89370c0224e449081ad12fe2a1c4bb8921126e11fc00a86850cea00744af951712ea02244bd8761090e01b46d44939933254844bf8977099b1f54266492d81c62346212927b085a1f7c2ee84772a62510a3edd0ab055e40023cbc2372b7119f69ee80e2876706bc3cb40e3929a0ecc33e80e28f2f06c448e467d835e06a45e7893681c70ecc071894d0cfa25740d08bcf12fd0ece49680e3129a0ecc33e89bf12ba2ee43b981ab126254844fc94e50c7e0dac6188a0486d70dac901467d9216257a1d9c92d01c6253409e83b3035e251225cc605275d0ece20283830ee617e43ed83ad004e1a14193864f08fe19f400e81af0362247425c8595129e07ec1d4893909e618dc2b2951f21da1e5c7fd8d07118a234410683b325ad1e3e1f5863d0be61e743eb878e92bf11fc00a8481003a181c609859112bd0dae1b592ee925b25344968987141924b64b2894d01c6242c5fb44978292125a44acfbd1d0609f484440e3929a04f4011801d01c624b44cc889501d61f7434286752a2e1d84605891d12ca24dc3eb80bb1db9302e34286752a2e1d844ff8015003a02243ee87d7034224840368dbe912b1f74011801d26c6176c2ee921711292fde0d5893293ff24cc0cf8982929f54844a9492d81c6253c4cc892c929f25340d5894e81c7253407189f1035e253a4c3c1af12c91336a87951e81c704f44c384cd01c526ce83690bf04f245f2266c5690c725442071c0e313f25484266488f887e035417645438b1e58e2266c94d039324c40d5895c81c704f44c3894d01c624c44ff813d141a14142cc8563099a24c423f80150046007404481c9135a03b405e8d44899b) (q (ReplayFast.packedGroup 6 0xa348544c37a13e3914148911e986708d423c45598aae51b4396891d0ab1270e31d89c2985f30cc61e8c370ade30ba775c4811dd6038a773cee728a20a1c1468df89dcf398c7d18289217d1cc639680e30e6127d69fb89f51cc209dc83549f5851a09d4710428385063b9c833827713e9419e7739067051a387a773c28f052209e470a4ee1a1de43e47738ee0a3e30ae47e551eda44a00fc08f4eeb8b0a15624f0ceeb13c1477e01f94c2a1e34b3c27749e1a1e23d924aec9e112b9475e13b8f02a3a70a448184ef7a0b63bdc196904ca11f410471090878522421a780c2791d01376e6ed8277050a3c026edcdd704f2376a42cc26904ce19c442c4ee3a98627aa4f6cee32bca49224f5c9ed13d53df6b3192189e3309cc1448e2295633ddc821827d1c6d25764ae8f19052e2ac278ccde504fe383a775d5091dd53bf66fb82771ebd3bae7a882791f1d3b9e87782791dcd3ade78c8eb71dd53bee7be8efb1dfa0ccc8474efb86720cac77d4f7d9eca3df477051c39bf23ddc13b8f60a1f3092413990f88c6718cc7b24f0785223e3a771c6710ce649541364e2b9dc638ac7834ee386560cb477151a1845a48fa8c8c03f2449456e19092870cfe007c13650f9a1e20ce4778827f1e0143c6a839032a1df3bd4778828b1dbd43b613b8ddea0df04640808dcaa06f50ec14582891d052d3e0368b4ea0031e7c3aa87d087c3508c0a143db87b649ac1f04c698c5a188c6344fed86fa4aca7e6c621277d3ef631587c50abd3eee7dd821b04423dba7ddd0a7042e3e327bdcc7b161f05a4975495d93c23dc481f827d1c6510261958fc2873353847bd8399035a067c5cf4399a9c206ac7bd4397881225741cb8411082e2e221cbd38b16f50dfe4ff8399072e0dfc5874f9f8bc24dda7c2d0ad21360cac7ba4f838eb21c8a7c0c641240a43ba7bdd4e11ef606bc0d08a3c9ef72a540d18a32928310dc4a04f6985ba01542a7811d15a53d6e34a803709112b4e04e80ec93ff27fc569839915b927fe4ff8bd907122faa4ffc38107322f7a3fdc9ff0ff525ee37882c704ad081604b820504fa25ea285c02d0a1524960d78ab88ebf0704492875e9eab08b43cd48838d4e0a844414f5384f2040415983c9274a0c2225ed3eb097a17bc2fa8b469e830a947a980789e7f0b5408f4f3b95c23c764a48af09e2f1e7c3d0873118c93b3e8ae8ecf21f53c360df81c105d13b563cf87a123e23192767c3b720d93ade7ca832d1f0903a624080e311a203a4394855e9ad735d44a6437b86f635aa755d18f225a11b48ad4e77872a540a724c5bb0e921a7c34e92189c570ce47bd4e178bca1f3a704c011011537d6151827b00f137b602786b705723b526f1c8812029375602181d89b9b35cc10990b6833b054c06a819c8c23168c3084dc185b258326d6c2d52c1936a608680b49a0b0aec6824da78d3e58f24cdc4d91335368e16083088fcf1f9c1844d7f8d2a358a6bdd233022202d26b1c6e90a2e1c2a6aec20d181524de1148936868b0adc1a24d4f802e36026a2c68f0e15350e1aa82df29610b8636282e103f9342611594ac9a0f19a4a324d058d72078267cc6f1199a1acc43cc84910f21c6a676d247015d337ea52884699bb0ad4a474ccd856a526222cc2b50de2095c423923308b11d9e2d0859d0ecd30fe445880d016930ee93a86d498630f5c4ab4bd592ae0aec1058bd4983308dc0ec4c13845e5352605c6b72bf92fde34982070d6e1b52572c62915c92fce03a8b8f800a02aa4abc2bb12ad2cc61568308953b16742d19184950f16743b28cf894f7012c080807494bb1a74af74a098b42168c7cf49ffa41e02b24fec53f13f7525441e8811018d27de260851314961b8c54c49f584ea39724f9c27104f2220c6ea428393e627d470782831c5127d614c8285206927ce719903f050242e24f6cb8f29fa09dc82c49eb971e42a24f0c9e105120a4413b8f5a93c3275c6fa82731c3d275e13c828b1bc5274e144829119d9273646d88dd07ae483c94780010165272e35195ee938f1674acc40e9803a008c07449c38be24a924dfc5e50f8e155a4dbc77d0ef22bd219bc3371cde464c28a9196935f1304b2945518bbe15443184337866e46842898e82866f144428b8e76866b392c4d78e4e8487090c19a83371e3926be2888e48866b090c19b83351dd126b625b936893431dfc220498387a6132a4bdc6f1058e528c927825687a70f541e94975805a043c03a44458ef611124b2c35f05be56722eac5d512ca3d9413b8f5092cb0a2413e9032928305d49b9492381c6259448589ad0b0a2504491496599ce038a4a0c1ad1281257e2f4963a92bb102454e40c18fae03024acc90b2b15229631e88a4876b00b41da455b8536156a4a8c7a112a1254e3ef8fec891710b479f403b8076122a4a7c77f14f525363ea938692930df4b224643851258021a8c9cd06a1103e321840e928b18dc4f043c984f20f2249cd5e514b924de17091c28e470d34b2f44fd89fa1c8a271c23b09c524ce01f95fa925b08c4a6349278eaa19aa492c2db2b9d154e3128552924300fc4d0450d8146143248ec0a32b21242ea7d80e291a353fc07145778aee038a465c2fb05ea0492083c5ef020d174637f85d08af754842bd48a58be64a82448c63b261d21a60428d7e902f0e3c5f947ef83fa018c3f744a18c96) (ReplayFast.packedGroup 6 0x16a62d4896295b72b6c5994b4f969e2b040378ab497232b0c2b88ac096df02e42144b4f80d62d3a585d1e3141d2bfe57f8c510172030c5484aff94662e6c05e8b6c86ff0dfc1d4912492c72bfc94e9301284657048b4896317224f7a4b1d4232b8245a44b194c7035650b257fcaff2866182a57fcb9f17762bfc5c98bbb173e50d45ba840722ba2b241cd912506aa40549ed90be95ff34649d98b848ee353840888e628c372c2c5aa45a98c3616a4673929d26c6176c20980ef1d961dc40cf8873017e4a4a439ca6b01862a823b8d4a30dfa2bfa2d4cce7199e4a749b193612b82176c8b48413285a03bc76590bf020a288c51a8a39146e1dc416085a88ee32dbc2438b728c37344c68b877129320594ad78475217e100c2158c7718c23304a42863f0f3a0efc439886d0c362434aac8e628ee32b245c98baf177618fc30095af170a0e243b84caf96ea2ecc0778caf147931de05f8c76a9c32acc05f8aa4995f02f476549638342258a5c8d4b9033e2e446578a96972302fc0338a8e971b2e345c854c7a806288c2438a34a9732c8405f8b2892c70694a51806712c5528e51380bf143d4b5e96b8cac8d7f04ec2fa86bea933323c05f8c96a91f019c305548d874a449257fcaf7017e2bfaa42c2af05660ad46f154798df24a44a28d1e904dd513eaab826ea86b0e5c220915ca86702fc033943298ef50c463b5433954a0694653542d95862b1c2438ac095bf2b7c8be542b994e505605f8cb0a80728dc0d58ac2a7ff06840d29359a6b2289a5a2cb21033e2a3a4b1c963284657048b48b331676121c5a24caf92c6508cae09169194232a42438cae91ab4a4446a53f7a48e33329f8cc8900ce2e229f5c067157d4f7ea5c8b989e0f0a2478344cf899e499a9edc2b9055e0aec765906d09964602956c00d039a4ab27c3ce45213e0a247c353d3852e438a9e5c39d2b0d4f0ea568120a77f073c9464de3a302378c76553b9845a1d2a9d9c0c117254eb607193a581ae3baa9d0c6f1009a1ae41638b1783c62c5c38d539ba71e29f29ccd36905554e3e0608a8886070c0c53782fb05ee29429c5c73f02414e1e9c38a1890fb0e0c43e85cea70f1dcc1c1836aa7071e745398bcc934f0a444d3436b8c7a0daa9bbc38f2a89157661e855c95bb110c56e4f5b8d1e52ba1bfc44306fd275e14889d692bf178c4af473189021cc242dc7a310b510e628b8f5a833b10e40ce46438d26190a27ec57d09f926ae39287210e52038c34540a7805a029a31ac4311355041e31a810686d71f5c1b543498c7a0d229b9c2132cb511be300846ea6df1a8cb2853678fbe56ea9adc56327854b060e092c092db17d44b64c49827631229acc33b141d4c7e3c085e50ef64c7a6a4c0fb1a914d0e8f387b098b710fc3974b7798b62ddc05e8bb4a477163c91d50718f0241c24dbc7290b0a579c4db874c96b713cc5ad47318cea1a14398488f8e56223a78bd2af267d31d6240848318e91cbe78b872ea67b123c29a41eba846288a0aac15503d60dba991cabd080e2ae298dc743024d4c3e071858518792d6e2b18b5aa617023c6d05093a1263d022c1c5f10ac6160a982c38d15954bbe0718c5ea5af121c8b452cb88be4462398c73109064e3c071430386060bec5eb52c98dae504c03b52b9802e07f2959d2ab06dd4ab60408820971b2e2c2438b8ca55717ac40c9648a54b204406252a38946158c95e930aa5431b8caa852998fb22eea949ca71147e1f7467380ef155a030c765528d8cde1b84b0c440598fe101464b50f1a2ba112c8924ad380aa2b4a191c43f064605c407190f0864710fc19180e70bd2066a941c29f12d54a062ed85dd250149d683990bea4c33a949309034a1d710dc8ec48398f9e1f342f4883891f310fc1764865a65210dc2f4931a90b710dc0ba83e48da31acc36845c786ee2c32074c48301d1171618988f918ba216c2e385c510c9125606b84949dab10dc0cb4bd385e22f4a68dc7130dbe1d4265fc05108e132f676a8d1a994b47548c14c8d887a3b549664c758abe038a5d6c7d90faa32ba59bd0eb197a31d45d681a3166d31d659b8ca521d632f465f9275191a10944a48c74a4eb2cdc3d18ca50fbe4aaa652d0eb197a06bc65250eb8fba43aa060c40501813e7e3d18f9ea1d743ac94e8a22a1d743ac5d6927527ba329293ac1ab166d49be395843f0f9943ae59b90eb194a067ca048a229f3f05d421b93291f3e4762875c33b197d41ae16f87ec9f9314341e94f8986ca0d9cafc4f11807e202a197c1c3037a0cba75ccf111f120ccc8754e979d720b1474d8fc928d240ca162ce971d460b147ed4e97855e0acc74b4add902e0e341c58adc9eff205c6384f63ab2e3d8c14382891cc13d8ea2790bc9e9f09cc8354b6b9e9e379c1458b6a9e9f0caca1e44098812445a6f3cde71ec60a447bf49e193c23d3a204c40922a93b86a16942a93c327841968ee0a4d7175492f8f84a4d352c4a55811ea4bf0cac77e5259841a302e15c88871815495602686b72829493e83482c11d39480e01896609dd7120c77552018c3e188c05248df91be0c328fbcd6920d2255c7e550f99a62397c4ab8e00a0e741cc836828d1c4541ce13b82751cc54066839901905623f5a839c2af056e41ca877c73105d1419e4088852987b1204241855701c530de61b8c3d1c4e0a3c7274c3d8532))) (q (ReplayFast.packedGroup 6 0x13a428980b5100e200c915923d091219943b6906d0fdb1b8c7ec476d812e519412b9015055a0acc360822d0fda3b2a375c0370522145c61f84388bef398c85f810d006e3e8c7738217036a52fc418800529490f56021817e833b398c85f83d5033a45a49228041208a3e8c7739177006a190c418923324f21bac765916f023a4caa0cec3d5217e398c2fb819d007e1db447dc27129851db601f876d22de1d0c39c9177230223ec4019233247a214c08888ff1d96015452a8afd823a022a52ac1ff045650cc18448ff8d4e47e4160906d06120a740ff81d691f71acc01f803724f23b2c02a811d011607fc115901505760444055946706111db601b876d0dd6201c401922b247a23ec8bb8691097e122247dc735066246043b8d06d0a97025c666419d8bee398c01b83d5217e06743298d151f463b9c34c8727106220cc4169233117e213c93c86eb1d9645bc08e87430e7216648bb91810a960864a4b8111016a0c24a3b8487055a0afc8368a2323d6457432483d28e4f3e8c0da864303fe08048bb90150d361b0437246eb822a1db405a45f79cc600dc1ea90bf033a45f414886950a2e1dc48b788fb0e4e03d408e80b51d9605fc403880d012a04dc915845328f6123438585f70dd51c9e8be8695217e0a4401b819d0ca6166447f8ecb01f649e440684531ac6460439e87270e5a45dc684848a91ff00fc02a93fd0472022a47dce6322fa145c34a90bf052200dc0ce82ab185a17dc47d80f5016a05fc403880d026e48ac229848d0e161bae375849091f745f428b90bf0522044452f47719cc645f428b8695217e0a4401b83d5033a194c08a8869016a4604403899f245610e425f91770d76302473190bf22fa0a447d182ab036a30bc0ff82010e5a52b480a43d591f645a43b88da1217e23ec8b492451f46085c773847f07aa398c016810d1a2a45f41558547106248cc93c80ab1d96024c04b906d02fe57040e080450c9204fc62f88fe91f723ec8b78da1217e398c52a917d15f71d0c39c91771402460256dce63005a42fc0868fa31dce085c34c9427016929568b7802d021a0a4434a8517016a201c406922b08a64b4c6b191770e7a460247dd23107ab42fc7318da1021a067468a83d511f645bc3a1873922ee4604112947720da28048b49245279a1a947d18ee70c92481432192fb030e20b40b7884f166251e2500c225021a51dc83686f9005a1314348949724aa23744709015105a1ffc32196051f463b2c14e947c91f742fc731810d11f645a492293cd0d4a4da47738649240a00449c49309194a3c7a47dc4c126d50f567318da1005a42fc086819d0ca634548be829107aa45bc2cc88fb22d249147d182ab042e151c418882d2466213c93c80ab06123b2c0498097055a4ff48368da70c9223fa47dcda1052200b408684850a2e1a5454c80b52c4620348bb84530e7a358c8c043d59cc642fc8be8291021a14549c48a99055613041ea48a58c3e23ea41cc4bf107121a605a9235295d20e6289869128f51e3e347851717f51dc69e6818926d11db628a851322fa59548b445c78a2a145c8b785a989b245a220ed1811ed23b2a202c6a10dc90f56922916886930e3c982419d833a3b441a4438395b62b021bfcc6f18a607745f44349869206742178349033a4a541bf8cb118de2c9c1c4948c86ff0dfca464349833a0f541a4437f871a171a1a4d1870692523c1bf4349900a2e7c5ba8baf12fa25fc1bf816f170a1e8c85f82f3290a2d94836826104c626dc7318503138e2edc5dd83830ee60d2428b88a487ab56b40ce437fa30e42fc1ea84052856538417d837e880b28f45ba82fb173d0f561ea8771217d0f5685f8a3d16ea0be45a9841d16ea42fc1ea915d057a0adc15f8de287ab2dd485f948520da28f417c8b53195e05bc1ea9505020a046c4e38ecb0a9645ba1bfcc57017e31820cec5a902d230940ce42a587ae498a0cec5a9054a0dfca9580d5080a55040ce8ecb217e03d408f8235047608bc7739177091751a480a419daa560354202954102d206741d044059b6231dc2ca812286ff16a455185a9054a0dfc22183a52a810dfe5518db106fe31ac63b85c327b50dfe6d884db091617742f38c5318ee31bc43492e117d10b463489496854b16a41bf8153084a346421e8a0105a24b343bf915d0e52132c3cf8afb18a241b44d584050eda45bc39c90bf13660c0c17d8a55039e0a923b6c76d080e323c2b38c908edb315c2b38c58880b314c15890be86ff16a40b4878f242e1cac21f926f027a176c2f485e522ba20e4071927b01b61db41bf840517723c348928c5b2abe1d243a787130d4a16647f584eb045e0ba23b6d2170eda2c9c6538c8718de32c41c4860126fd258e6a782e08f1f16a40b48c6b286a42fc181844f22ba5264a63896305f65214544906d252247ac265929328961f244e386cd15fa1db43c78a22a98f42fc3718963290a41b48f584cb0e91526676584db12c6054416082b923020b8480a52e183ea4b82a1acc53152a42fca428117020a41b46d08ecb2c36132c02a8679230207f4a19c2bb20294f6e6378c5329624b845f452d78c46188421f92d6a767588c8bb52d7a66e1f2a56fcadf22d14a4e380961aa3c703540914c77994e27944f38c9f18fa570496b4c51952a2a242038a6e95fb2acc0d58b4692c7314c53781ab15f9) (q (ReplayFast.packedGroup 6 0x2b402485051cc60a442d485c723021db480a820d0d6e0e048368f691d961dbe07d94688edb00fc02c822b0b1e022a2e3d17d009202b405985231cc616a485f829122ee141437486b31eb6239447588bd2466171c80a82bb0e35171e01f80490a0a016411582b701163b2c07a8095016116a605690bf0b8e16a22a3c2712449148e0598c0901590ade02a8afc816745f485f80490a0a3e8c14580b322de0adc285d177083b398c08a80352382190a1c0c6ef055e4e74b1942b7a2fa42fc059916f1f460a2c34b80ad0092141473182ab0a6a045401a84dd016a21a43238807101a460429b899f08a613ec51d870b04021bbc80a938d20d906763779213079102ce8be90bf1f460a2c02485051cc60aac01a819d202a0adc8bb82190c86488441886e90dde48cc8c0906d0166024c9c6419d806a42fc1458697015a012428282010ede20ac4188833247a48cc229899703390ade05684e11f4642fc1458059296e08cc18f8215224a0d3ca248f1e833b49e4a57841d20d902b685f80490a0a368415b852304e20e048b781191cc641cc37c80ad22ee0894263819d1d9651b4a3e9181202a0aec285419d805a02543fd9604815b368485f819d056e148c138838122de41cc8d0901517f2082c02680491cc600b408c850512ae0aec41b883d07ae483c3ff884d015a25d41868093012a13046d28ecb22d20b64911823721e10e0659880491cc614ac8b48a010701148e15b819d1b4242fc02485050a4645bc08c8e63005a02d44038803246605e446c87fd247a214c3b6877122ee089426386d7061e25d42a38077073601347659125202a269e114879a93070abc0f14771856e01240ce90bf1b42148c731802d0a0a45bc08c80b5100e2364401923d0e6a1db67318da1217e46044ab90150ee2460485f8da122de046414e871f1d96048499c853f14c114a60f182af20d9148e02485050a5645a47318031021a02d4403922b25a60e063a19176856f06746d090bf009214148be8e63005a0a4408680b5100e200c406923302f2236491587fd247a114c429852320da0adc8b7853524e60e048bb868f044a52721c0ce63052200b40248505021a02d440684531006201c0bc88d924561ff49198853247a148c83682b722de49cc0238529202a0134105949f134e01cc1c08c19224914a611685b68a470a44377876d1a8a45da15bc50505222b6c8c0810d1a2a1cf48bb868f044a4b4c9398309061e45a436985230a522fec80a95fd056e3b2c4c1915c97f72fcc76583b5057a0e6c8ae893722492fce265880511012b6ea5789571eb61a5480a917722d2460c116804717c511c685f90f108e204920cecda1217e01242828fa3005e085c5f98e631dce2b6c0869169016a14bc29388072466267c429864322ee06745fcc73523010676086947720da34540ce83091d960ab415f91eb07a645725f9cda1217e3e8c10b802f009214148be828b0ede20c49198da91cc52bee91e8ccc94f71a545fc4a5584320abc34986b717ee236c46e83d7105a078c00091b68cd300c43488a7b2826525a242c35d0bd50cc615786b70daa22fcb19419d8202368a024ce63033a12dc1989169090a012426c8041208a45bc8bb8a552b7a41b404b90bf022a2bec93a947123022ee41848851109a05e491e82570cca19a436a4bb985660abc765901504561e6a024c33122d2121452a8047217e56f48398e63033a121419891690d4a295402395bd20da025c6d090bf15f6043425081bd005a11fc25b80ab100e1ff403a80492306490491c4afb83fe202a52ac33122d21214352918324823c7c3ac9207030e19243b44547805a53ac7508a7a890b0cc48b4819d090a13648228750890b45f4198916908fe067425b8e631b4200b424281bd008e1ab461084a1217e043414885471d9629548b784d722ee08943479255202a017c91c9561013a0aa48f34a559b42398c0ce833122d245f424290bf0522151c765810d0d5a011c2508c21037a00b423f84b70a2a02d440387fd0fea479c0ff82a912ea0274024956124711fb613891e68a8f0cc48b486ad008e398c016819d096e53ac40387fd2c0a07fc3fa44859b4200b425b8fa3052e42fc08682170a8e20c491987ff17e50cc60ce8e63090a1fb401f90bf0b8e45f447d819d090a12dc3f68e63217e171c8be833109c245dc2fb906d012e1ce48c08889856a33e22fbc6a70df20a7438b4331a17e398c8b78115066209c493a94c122ee1d3c41c946d012a3b2a198c513022a00dc47f80b50cca1a444019177247a0cc43b6906c8b8f12dc2e3869508720a44375888911fe222c07d88eb22de025c76585f720d91fb62428e63033a12dc7d186990fda45f485f8ee711fe45bc27091770c86086441988bf177123fe01b81150a264dc405a488b806e300424447ed9f4600dc25b85c708720a5c444888b11d6203405a80b3012e02548368ecb0bee044c8b745f789c23da48bb8f5b23011216242819d096e398c6d090bf021a17dc375917d11fe49d457d87ed09d123fe731819d096e42fc6d0810d0dd645f42fb803711fe29548bb82250d222fec403927901563b2c002809700ea41b4400829d28da22fca4b918097f708940bc8bb9a92e2cc639c918094ab398c0ce90bf096e36842fb88ff021a1bac3a1917c91ff12dc6d0810d0dd645f401b848522de) (ReplayFast.packedGroup 6 0xfc11a94730456207432292a918ae02240e7801704d520763938c5505f630b47628ec71b8e3acc7608789103931ae39587290e421ec462981bd0d0631ac393864518ae073c4a783a498af1ca407187250e56315a635c72b0e521c843d88c530d061dc40718725037a0914393864518be073c62bc9ab24ee32f42d08c5698bf253c29d4c598e52038c392872113564abc93b85a11e25315e7e485d098a7038c0de946d281a31423b8c72901c61c8439581bd0e7a1a8411c955f13564abc2d087b118a2122439386451da21742393c7710e4d31460779329099527fe4ff8e9d055e3a62616c0fb057238024ffc2b323e124b66a082b31ad11aee08c810d1cb1101635d840490ef271c3b244898912365c0848d4087b308fc3629618864f0f643ae83268f871f0c17b892c8f871c9c17c8b168abf17cc9ae4461807e535221cc39d06dd031e06385c70e92157c107c23708f1031e3a4874d018e42e485d86e90b8e083c2bc858f185a038c32586a1217633fc0de81ff047208b46b98fdd009a32f4aaf80b527421f2415682cf206a176c2f485e5255e3a9438180ef02d21f0a107c5c70e92031c024820f046e0eaa107c7490d421d3485c909f10ee4a742c8924521661184372808f0d621b046b98fdd041e27fc1a1949f106e2214714851708722b540368a4a90ef427c23087490d421d34b1b88770dca1b047ee8c091ae6083c61fc92d162f2fa449687d517d521de35081bd0db6135c93b87c90ef242f443588770ec111863a490b9047235cc37192452166427c714815f08c2145c59040b58d722c5a058c0470a71000e0588003016930de2f086270f9113e63d187a124ee31940f681e90881031e2e387490d42031c11b8afc818f01243d8874d018e15e407187490b8e11e427c4c2f94e21f5453744f9985a08e427c4c2d8b6e558a27cc6a10c9606f41168cbd2abe1f2464985e90bc2179495784f90a7218c41e9804702d24784a6f844098034bcc0434bfb805a01d25fcc22908f1031e063874897eb10ec96d4b318d964dd2245c09d0915031e2e380c70abf37540bf40c78b8e08dc23c874d018e165c98785c7045a1a8402487b1037a557c3e492af0ef21d8c2af917f202601e415d825f18a9031e2e386a1018e2bf6adc817e88a311446988d9b1b0e365422f8517151d1146598845f08a254b457e82d314960bdc5354bb99c8a447c375911a9663291c54782212a592bf67fa952d0416292a56dca4d144201c454d4a3b9a62045400340c78b8e031c02447b185520a0c03c40c7846e1a8437186dd08f2031a380c10d1cb9031e922874d037a1c040e68079050630dc22f80c70f621d942af4701837a28ea2afce61052245ea063c0c72c6e166439387010e0632f43e488cb0bca315416c855e94771d3451d864502fe0614a118a6182d6050a228c451259528ee063882f08c61c9c0888e609403333c04749b391b214924bac2250416403249bc7790f9124b63eb87d917e9233e6b48d9d1abe0abc183886990a2213446c87fba47a4ea23f3d3530f911dc63eb87d915651c9e54b87d515291c7638e8d990442447238ec2250446361a341c1170d0519a692782b505663b222e3c471009116a616984748b1316246a982251f35162610c82171b3114be169892c8a53046c8b64527845e11e2292c2bb2921148e25b849c89c31314334448b85aa573220ec02f0839122608c81011d8511c614a82ab00f1107608b84630d8506760808308818f1664b1b85888167012c08180c6807300e453f9474815b131c9b94039806a00e2024c0490a0a345485f80ad016611c48b7819d083a00fc35384e122ee122c13881d703fe08ac11a9015091245a429785271cc641cc08a946d1d96357415c83d7109a0c3487882db07a625aa244c6b70d2212fc36a88db11ba0f5c4428d5d09123b2c000946d0a51122e85f847122de13848bb841d033a02cc05680490a0a398c08a848b20da2ee404b80b1100648cc91e8853119e0c240ff820d044640548928059297a24dc1a78ece89171a9c01f829d28da075c765822b091510767738fa3217e13848bb847122de0124282841c8a171994a3244e1833a1cd4059419d816602b40ce827123be3b9a0cec47122de42fc8c080490a0a06748368e63022a025c2708ccc833b067405980ad007e56f2270c5c7108d0676238916f217e01242828fa30a163e8c0ce9181217e3b2c160847122de14fc08480490a0a398c04a80b1100622f438e419d88e245bc85f9181009214140ce901504020aec7318035022a1f9c05a419da30202b485f80490a0a06748368e63006a1162238c0ad09c202cc01f88fb01662cc405984e10d4e02b401f80491cc614ac8b480370a5a149485f85051a2a116483686f9053a075c0ff822b046a405423882bb07a609b46e080931d9603eca354459812e1162270c0b300923b9c7d18e630a5645a401b90bf0a0a13848bb85230c85138605980491dce398c2959169006e02b485f850509c21c9c291cd7b106106761198ad8816702b485f80490a0a45f405981bd007e148c8bb868f0b5245bc73185350522045423f876d2302067480a820d0d6e51a41c08ecb20da01542658177276d1db63478f5b10d223ac00185c7a46602c20ced17d217e08ac3cd86c51d9652b416b906d136606722d4d17d0a4645dc34790bf0166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2246fa870d01d20b24619874f007e1a9c0de81d70e2a1c3c04582b70a9a1f94071408b98ea32f49578b310f92135404542c9807e30dc35381bd0e8608e4a608c3d0e1e4abc3e4927709c611e2074c70d1e82110c4878e151b4627d4074810d1ad209dc46740e98e1a3d040448df5121e38544fa8a3b0e9e110c617830d059201e421680e90a9938566cc8e5f20223f2c7ee82b5185d28ee4ff80ff185d243e3868f41011237d435381bd0e8630f451d8cbd1c2a30bc21689ff01de243c7e4862b2c953d6e0448c578d4e2bf2186cc57061a214446c90f904ee47da72fcd9925ce357c0868fdc947728ec6b98e29021e42d2386c0891bea1a9c0de8fcd03fe3e7c386930f1c2a1d3c08e858f1f7a02d66d189f500f21c5c62b82770dce02d270ac1ff0d4e06f411c886713ea1b9c387807918ae368c13b80b59f9641a405a8d689b47397c7008e15274234c24facf5b1fb91c367cf8fcd011237d4b1b87271b461d3c386854d8d4e06f438a870f255e2cc43e4854d24ee12ac2cc470d811237d4b1b86a7037a27d438692af0f9256d497d49f580f202243538717105e27d26d1c1ff04721d0c51d8f5b1b453f360448df50d4e06f4b1b8fbd1f993fae32a8fa29f9b37d4a1480889f7b1c3c789d2af1f9a1f2262bcf1318ae09dc7de4fd9822e34c27e4c557137e12bc9ba4fbd9f960aec8344fa3993e158c6554f9f93fe0bac62a4b31a55e2cc27add03521764e846b94f4188560ba2537ca670fb229ba433d2af10cd3c7e00980250285300601e8c009e273f7481a82c7217534266848fdd288e42da4b1c2d312c53b463aa88989af735ec3e64ecf85da0b326b1d4b30cd10c666b193d723de0c626b1c2d71ac519a633492608e3b1c7485b909f044e35ca2c4c5891ece35cc10f90b69d9300c40168e569d8308c423c492d9ae63a9484f90b3216e1e249014489925a35ca202c489080a35ca759c0ff0e4d3a8656c8c750d8206fc93b8cbd19260b4ca624e9d8ea23da43a448878576221c4ab4867aabe1f2207fc0ff10cd37366e68d72816b013405a4e998f9254e495746838e563152202c405216903fe34180ff1d491af6080948680af015c48844e389c6595c35e49ff93fe4b8a730c03f17c537360858e2894a729443ea8a529b333734106820b1b312fee0268bfa9bc7074c9128671278d215e31088569b53188c9a24da7994e1f546544da39c02357c087900a9a9f4d2c6a74d878c96574a6bdc6c72572099a6b1c6c5266607e400b88051b01353eaab8d8094db29b46384bed86460e6256aca4b17da01b456a4cb5996a45842638d949a8b025c4454cb5897e13046cc4caf902e2b741c88b2898d707dc0fa866f001a075a62bce5f1c020b1c70a4c538ec60ca240ec1f503ee005ca6947cd8f92579caf94511a3b257cc3e643278a221f3400f83268f6357140fe862b0d8e1f22045c5990116016c7de42c98f620b2480882c320d11ec682f9159058e401a166cc3725b61f3c2ed95a085930b341648fca8b8f12bc2cc4511a30e3fac3e644b9858e3152238c2db0e5d083e35b86d2818f4d4c4e34089818e0224024847115fa1aac85e40c7818e1cac107440582063a92107c0c7009214442388405041e32bc3d844058b8e1ec2107c20f08e2512c3d88721080a1ab435581cf097209a40289578841f1ca407187211a9e1b84957957d041e3512288c08919fe01246a780c70a221d4423890bd0d56314caa887b10b1e1c943948c57103a188c324803f155e1824635817e98a71c9c23887b10e521c84629875f9c5203e47524511a1721cf437190b508e208e46b985110ebe1ec2288d245216614442608cb30faa32d26a7c1bd03823d026a2cf410dfe424a6a0c017001e023268ac50d1f92514251dc6bb147534266848201041a3e6a684cf3d0432403267cd063055e402a657c479046a047c23a8ca58842132a63bc27104d130b68f39562977b0f4c2e84bb9a2c23b04a349008962f395c07d8ec08ee34c4426d44518eba0c82044c0c70092022423887b10ebe11442e3c7210e56192c23a8421289d11462c5858f0e56171c22880788ebf06f432587510a6a14dc350862b0c5a13ec0c3841b0ebd171e0de872901c61c94395864b0b161f0c0e789ab24ee1684ab385d088a31c9c17a8c548113031c024872b011256b43d8817f1b0200849f744058e52038c39287210e5606f4957936d18ae55f43248d81003e1d949438d568113031c392872b0b8e01240448451253a31545de80790552101461f8771295a05fc4359013041a45d23b8c11f253a132c40283a30e3a118c58b475f8e52038c3928721255e1d7c65e440588a2012406385c701124a743958c55177a01e415480f50e4a06f4350840518ae12dc3248c210ee252b46168bb908be2c5c1048e01201e1bac80447718ee2031a5dec2f305e22c5a228c049018e171c044872b0f8619145669245080a023c3a887b1177a1a0c1d58450977b2ef47cf84ca8f871f0c62a40898e52038c39287210e5606f4044929d25421ec440e803f00f629dc25a817f18fa0614304861d18d6073c9f7826a98d71ca40718721037a4abc2f5812b24fd20763b8881d023d30b639480e3037a32f462b86490e52038c1d28765069a355a40ec4cb17e620141d282448ee31cf409340898e421ca439581bd0ee21d443d88c5318d6) (ReplayFast.packedGroup 6 0x19a43e192910df235ec137874f0e261c5414e8017003e32f495782472b8a07f421680510b321b240ab926681d303fc05a872701fe079c05a808b011230bc19f807918be03a219fc72901c61cd422186c50de603fc0ff81bf04e21c4c57a8cbd255e4d9c2d084210fde258cace8df509c612246ab82290eca16942d7892d2a023b2419f830e89c7138c85b47c38d8208b40fe8df5002e56fa2d4d1bf0731079e04581bf016a16a439381e701fe0164b1b8d1903f619bc65e82d308c237d22d4c08b0f86079c2d4448586b6121251dc0fb1d1d243e72d80fb1d891f0e0f387c3016a022c0df808901fe294c395842b0b1231d43538cbc8b53368c2d446838e261c3c51d41e781161f0c0f3890f055a1a0c537822f045658dc0df80891bea1be41698c650d461c4c03c8a6d1f0d29be05a8eb2947706fc27c8f16921f022c0df872b270a10ac63a87cf283a188465f881d8bb639223e1c0b50116022439a87430f861c9c2028bf5296d1f0e04487350f861a6c0458ea108563b3a3e1c0b50116022411987c30e86101439347c39d82022a186c1af17c902d63e180b501160224186890f0e9e163c51d8a6f1bea253c40e4a6f8d4e31ac38b86f519250c363e18c75016a022c0df80891a3228ec1868cbd05a637d40eb800d007e07ec9cb89758cf21c5a186c66f0d4e07ec6fa80170619243e3608743278516a62d48df491bf315c6fa47c3816a022c04486c50e720484a5682d71e2237d2193d0bd1e9e3e8205ac327016a022a2dacfa30ade159464d4327947601e42da808b01121f0c115823304f61d3c37c858f0e2e1a8c193894f25190c9e0f382d3064e0ca23e1c0890b6a28ec03c81ff01ea04849cb87430b2a091c92286a7243a24b433489750f86243c3c4845f11be1a4436b86d3098a1acc6ce47c38f86395a51dc5b51dd6022c0df80890e263ef2487d1211c8a51dc82847c3a2ca51dc83045b599c20222271cec505664192134cbf9011503a65fc827a816b08bc08f408b921e022c394872b016a138c6fa8ad30112022c2718df5121e1ce439586f305fe03a413493c50e4d03a604580890e6a138c6848df50e720bfc61981c1121e242c39287290e561bcc13887130e2a335493b92af197a34543938df50382242c65e823f05fe342439584432afa01440748d810b6a007cb128d5689c7243c044808b0e72242c394872b037a1a9c65e8a3b01de10b427187270f8638a408990b489c706f4044808b0e72242c3538cbd14761cac487872901de06443798afd0112022c394890f0e5606f439c890b0d4e32f451d80b5046a138c37992af01de10b4628871514de1a0c6d38ca50ace15cc6554a3b811602243538739016a00fc487872b05fe28ec0eb829d13fe30ba51dc08901161ce417f86a7016a00fc487872b046a11e46789248816b022404587390e6a0adc05a8a3b048230ce4878a52947702240458739121e28ec15b8a6f837a1ce448586a7197a1cac39480ef085a1c9a51dc08b01121ce415b890f0e5628ec6788a6f186627fa678c29d13fe29ba51dc08b011206f4379873912161a9c957890f0e5655f451d829d286d243e6cb808b0e521cac6788055121e36646fa490f9b2e243c6d1cf110111243e04587290e56022439a8cf1121e09046fa807b1b33132c04e882301e5243e48780891b2e021404082352986022404584e30e521ce438a829d0d06369c7f58ca49b2f02240458d118e72049a487c08901161ce44874cf18112022c670c739024533566788ce119fe33543b78d1099f316843cf8c0b0f9511c639980e3038211c2652ccf9216930de01f8126921f243c6fa8475194a048a605c7c517791aee098928681d303a435d4bb9a2d6365c262915e921f11e411a81268a9b37ac0da8e5681d303a41878bb910a2267c0da8f3d1f36302c74742ff85fe1534487498f807e1fd235dce291c021aec72d498d84ee39624bad06504ee396a3f2c0a9281d0bfe3f28dc68117022c04486f905fe4f5c61b829d0e2636644ba91eb01c630f421593790e86176c684898d2a6232fa4c6c98d0faa263a6ccc08901161be417f93d7186e1c4c0e08c751e2530de3dc842b04d10bfe045808905fe0a74619c30d09ab003cade42ff8116022417f809d13ea1c4c18642ff85fe022404586f9038231d4433874f09aa163c61987131e2530ce03c88cf0e2d1356044808b03821be463a886704821d3c61987130e2a4abc3e484d524ed30ce37c8079061a02844678afda76e1c5a433c69b10cd0bfe04482ff0e26022c4fa8c7503821be478949f5ac6e25d637c81c1255e5074af395b685ff0224045830d013a0bfc61f8d090e86048a186cda5230e564a17fc079011230fc3938d0905fe0c343a1890f9d4a03f485a48cf8d463d8a3f2ce2902123962164cdcd05923f62386c0172729171e008928689ab1b2c26a85c68d77302c6e340e99ece03a475290b3006a06d453f95fe8a9b045407d8ec289c7118ca77430d9c5238041008dea856f0adc18690b50d76365a186c10f022a35ca164c1111b990ade71486bb1a6102d66cc80b51fb903a68598513216902d66cc82b6811702246fa86a70e1a022c23c823515f9022e6fa81bd01121a9c045930f0e1a03a43a7858f059207fc1228051023e02d43878b3100c231f2164cf5b1be90ade4ba8d5e81d302243a181270117)) (q (ReplayFast.packedGroup 6 0x20760d4881c892b035c24a85e72a6525d60d494ca92b340dca1d93d31c6d22ae5588f192385229e71182971ec121ce2ca8c02903b06bc55e47b7834e24a2399c1c30382216c4e244f783824e4c8e540bd89ee02f2290c1650a411976453865d01c515d62ba85731931198605c83988abf10fc99b9216817b1ca405e89bf2bcd148620a8bc68a3f495c57544d18e5610ac78680918fbe1cac9c2842b01221cbc310881c863310ac4ac872b1e1902f63948e17102902ee72a90af0522453a05cc31926c21d943ee93630bb64f741ff955d0ca62664673841301de02ec03c86610a3e3b7405c933a81770c643ee93630bb6104c67389992cd615849b0876527ba0fec667955d07ce02ec51180bd09a2288450c8a0f11562872268c709144618ec09d86bf1a66244c3db86190f3a224454140bd81de287c51b8a85154e21cc53583951d7a10542338ed28177339c4cc831927ba1f749b185db082603bcb35856126c21d941fd8ccf2aba1ccc05480bd0abe0b8c384852116322cf43ce81650176338c26845218fba0c6466793612cd6158405483fb0e12557417193dd0abe166c2908b13165a1e740b284d0817b1ccc673899906324f743ee93630bb6104cb35856126c217b4667819f015203bc3b2870912ea2ec45b980bd1b9d25d609d8521180e13cc5d1473399ce266418c93dd0fba4d8c2ed841301de4d843b283fb2aba1ccc59d8ac3162a2cd457b94310176105458384271da51cceaae87dd06324f744cc8ce726c24d8c2ed841301de067c3b28bab16e20bd405e8eac8abf2b2c5628ac7172250b42af465d8e662fd22e5cd3b1a720ccc69f43198fba21ec94e865d063203a407f43198cba1f7432292a919ce1d94aae8319074a25d43b685cd147647f42e54a3b81de2bfc75e4979833e2a324bac7dd14750c6632e87dd0c8a4aa4673955d07ce201496883190b9a172eaad85cb12ea2afa2e5c5cb033e25e22e5ca3300da172a18ccce701de1d943298a530fae02fc76e8b0b03560c62529d3ff2805197667386450fba4d8c32e85dd09b6590c9894a3babea1f5cad24a2b8fae02fa30bc4170c2d243e71b890f21c527d60d58ac092f3288c54088ab152125d65888b2311562c92288d4370a21197621f92d72502197244bd2a3112d146e27984a30ac622d444b851a864f17c419345cb8bfe4f7c5cd8b9d0b9635840e549639a9234da496cdab1a6e145c6de490f8a2e433246fc1a1146d22e60d28ac2915713cc4bc40f989764d6c45492bd01f22d6a293c5ff00da15c497c431994460c6429348a788761cba38ec71d10c62dea171c63d05c5209e300863d104d1ece0b487b309b51dd633c877490c70524300816106170c2cab748278276072c4558c488fdf016404647c384ba552213eccd304fa33aa3d9c181029a46123d8cee30ba91c360b4870d003a4c62386c16926321c34006801b00aa1dc238fc71f14351db6a718c708ebf2fac0338b4c8e3f0e5454b471d872a2e8237ad3eb16511bce0cf8ba08d9302fc59b46c7a62246fa34dc69b17fa2aa234dc117020a04446944683813a0b548c642ff85fe044408b8d2e8cd32da454b45cd968a2e62182c853060916be6ec83331c75162e19991048b13207c21b885b0aff51b40cb45778afe4f2a0acc1591b21153658e833b1579149e545833b1461147e52f851f1455138e57c811f1142229c05b88b9104e1732244c58b0aee101639b8c3c864f18ec95d43198f3a25b217fcd710216389a171c63f166d0b362cb81268593042408a8d2884d3043c6e14233a9722afa0edc63d0f6503fe54b8ba1033e2ca2074c0e90356069456540e9944e068451f40b5a946283a045c5150ed901260248089811602d404480e903b603fc788826883b7022c05a80e90f36017c11994a92962076c16683550e3a30fa119c08b016a03a404482d511bd076e04580b501d203fe23c8d4308e903a604580b5011203a4115822f08f209a2074c08b016a022407f8269046603fc074808b016a02246fa91eb03b6122a119c0ff01d202d40458089046609a66fa871f0e262fcc4fa42339bea017c38f91eb013a501c0798585046608c41cf88810e9d08ce9c895c283231dfc43140ff81fe09a4164872681ff022c11680890d4e03a405a805f04d258dc07f874f0b1e064438b86790dea324c0fe4191837e1a9c65e870f0d064abc0c89527267d079e65a8bb881ff344404440e9816a022c16a80ff011602d416f82d5037e022407481e7045258dc39786a30e260c9c03c41e7816a022c17182df01d206fc04481e7048e1a6c3a18c3d0e5d079e04581bf01121a9c0abd637197903a604580e9016903fe1158df481d30b7c23a40b581d2079c05a808b01fe52b4a5586c502ae315433496352bd5055e04580e903ce03fca5686c523de52aa07fc0e903ce02d404580890466055c63a874f01fe1c9c62a866905fe253c61a868285ff0224119874f045e08ac0ff80592c321ec435886c70f9a09c438a8599096e13643af890f162e1a4436a88dd105a15340da8a3a82af02d4044873901fe0bfc39340ff81d2149c04540e981fe02d40f3815701d2022c3938c2f063219a219fc66f12e9055e07481e7016a022c0df80890d8a52cc0fc801d0e6a1ce42028a530e4e1624353936681d3079c05a808b037e022407f80e918ea1c9c61791ef27ae) (q (ReplayFast.packedGroup 6 0x110c0d78cc9127a24ec20084371ef5035e066863900f20ef42f78107024a06bc0d483f302e62adc0b48bcf15c20c2c09b92f715d2035c2008ae32836264c30f85650a3d035e0668079086e207c0cb8719016e035c5758b0b2a3d0c2e1bb80cd035206bc55b85ef07d2317457183110b1105ce0668107024a06bc57383bd019a041c09281af03520fcc03c8945156e2ba40b492f7276e04dc20093ed2c82207c24a88a90c321c6457592bd0a81041e3b283bd020e510c185817303863c7c3d6430b877a24f45f78e771351041e066859b0c72193403c842512ce0c2c55b95ad15c625344c9879d02ca243448a88bb116213c497f8507020e2ba2185c425019a068cad6830a82e70ef40668079288605cc57081a30b8e2d5c602837b87f62a9a0b9c07902e6184c284896682e701e4066837b27f6158431c817312ce25243b9878b189204dca128ae282e74f640b9437b80f2231c46486d91182072c1bd41078c96041a4b3d3e9019924fe8e880cc916f158406688270ad22d8242ec7c3023d209e4b3896916be53445ae435195d20d44573457f82d258ac07190c28a7b049406681af0362284a1bdc8b715e104e6a7480cd819a1f7409c414b8172309209cc13902960332185c0790b8e2d620a5c125017201e4a11876507e6460a09cc0cd0c8a4d843f093cf077a052c05c80790eca04e45718c1f104e0e5403896312cca0c7a066cc4506162d94a64812500f202fc61c80cd183a15fc608837b082a14f21bdcc450afe3044577830b16ca5324092837b14c601e405f8c39019a30741ca877f084e0fb475587df0b1e56a43e5457f86162d94a64812500f202fc61c80cd2cdd0c2e2bf8aef072a217449f8069026e180403c814502a605841858c10927f15fc0a98c1115de0e5442e813700f224fc71c83bc927f268c4d2837b14c621746d895610192047a42ec16915de01e497b8c390afe054c60892d50ee655d41de457f979e49ec8e38c11024a030460e437b86f603d4a788aee86f715fc60e807915de24fc6088c450c023de4a18956f077a2d9447e92d910ba0dea49fcaef084a505a2bfcaef01ea53c41fd8421033e15fc5b246c99b6231f2208c645017236ca1dec411188224fc09293dd16c62bb436483bc927f2c0460d893f16c62f3c62180c1181d2c062088c4108662d8c49fc33b188510ce05c8aa68823104459e812488232bb449f841116022d8c20f819707f65084212816908660324173441196022d8c60d8b1d14462f3c3c28c0f17fe104459e812524f610b40b986bb00a23fb46214b3d835e2bb258ec1ad15d92c060d18aec8d9301e462082110d92310a108c645017258b205ec5790179083e108820e8697321c1a58b9e890b019424247818f0219ec1b8836f078256ca57bc29921c5281e8f3954e92df0a14821496da3ce3df24a1d3ad1285258e80190ad0402082c1068f931b2230248a3495b8d8a1e6ca56811e928f17eca2b49439b6231f49f78af72892580c041877088730044013812f08711f0e06c92ee829f2dbc5a740dfab0e053c249894301be1f0a4a1c493279523563ce8ea88f5b06f4a008c0c87ff3abc4b18101021a3742010c3ff00422d223d4c0b908f1194646a826e89c70ca4944824289bf161c99e421b9f72452410d8db887f3137c30443a78c6e4f52010c3ff00422f1c6648050867b250c4a3895b12922582010c33d2b460ffc18d940907f20dd446887df130a11d42018bc700a22ef43248189004204fc0c28a0702c6047c0938049268216541f683a716f22e543b9896e874f0fb409385610ca20e9c6488c8b1746323c27984a30f521eb427143a783462c74b0e8b00867b2ee41ff83f9074e01444b686490fbe4d8419e8be5167a2e4c5c283ed14762e4259ed3e507da28ec5c8957e92db0e9c02893610fbe19241ff83f9067a2fcc59e819f12d92fce9f283ed14762e44ac04bbd8fbe0ffc23a842b00a219242ce93b70e2a18b431782ab2ac60aa45de82372ae12f965188a0f145e0fb41898f79147643ec511864906792cf659e8ab2978f0e9c5dcc3ff13092e8e64b8b93017e323a5c8c31307da43ea5b9d423158d171e3ce85c692df2e4c4b7959f140e48c24b6c96d16350cf6944833d250d25b65648b0d28622d1a2e3c3ed12d90f7e2e383de86f704dc1bd4b69943a288460b8a1e968b1eac6dd4b3d951228f4a188a7c808b01145544b3ba55e4c9a2d5c5f50b5529e65a38ac9017e2ce20fac1f703ea19ec8fa461b8c362d4a1fcc3f92b551ad60118017001e007c35a4907945e02fc53c46b5920e1ad258cc0cb04ba550a58bc29121692c5600c8e08961750444624b07840630fa57ec56f28b12be601f8c4695ef580c08f4ad3a52218c2558c5db0ef242421edc949142d0b9e17383da955349149cc4aa7886e15fa4ffcd6313fd15fe40f857f2815209e1ca882695170b6c6054a6f83fe32ba52ac27314a9116613b845893af0a444eb476dabea1db2270c22509c111ce05c847293ef0a446bf49f397ea57aa230c22b08c1103e05c840e8e6302e40bf45c58d121cc21f4c3e90b89043e08789f68427084c92a47a78f4e47324ebc9f313ad29b69fc8efc94d708346f64a5f81ce038c9674a5384f6564c14a4089811242fa51dc7d3011128de2b78a8c94071c5450148738b2a21ccaee49c583422eba4dfc5852ad9) (ReplayFast.packedGroup 6 0x219a3dbc01516611ec600a8e9889f3005427c47ad802a59323b8c0150ee11dae00a931e8ed3005462d4761802a26da399c0151aad1cbe00a8c8c8e5b005465e46fb802a1cba222c01508891b1e00a8af48d1700549b34689802a4d02343c01526211a1600a92c08d0300544844635802a18d233bc01526f919d600a91dc8c9b005453b4619802a204a0f9c01503e5184e00a86fa8bdf0054aaf45e3802a55821cec0150739171600a8c7c8b27005463d44ef802a13ba2c4c0152535160600a92ae8af3005493b4577802a47822acc0150d1500a600a8028813700542c786470b3a026a13fc895268e09fc453454982fe56d4616454189e6270c2438709185508761e183c113c1086e10d8541043a087c6c945419ab23e5229ed0d9216e0a6471842d385a607e228fc2972879144619f95e883f7005465e85110cde19c439587b904da005c0fd4177802a178c02e817723f600a2284d4d91699129e40b8add17d512567bb90af06564272249cd0b19de0cac68144899bee120e729832b1c81120600a86c6885b3b8477d85d506560cb4216447fa3ae377222bd05b0656413222ac46d074110b676f82771ba5103e2a48b38881b0a1471a4405880a103419689d71de110368e98e10880b376c13c8285065a38921fec9eb077a0cb41bd43e9a29a3cc41969110877b426471f827720950ece799832d22250dee6ed8ef486a3379c84c82891c7d0d1e67589d319a10a5e1a38289052e43821a3ce81051638d219ecf8516d63c1c729432fa4d63b8218fcfc5052237ea18dd0391c310c2e5368b871ee9070e99a853480fb00546d88daf2ac1006e1538078802701f400d89e900fa006c00981c3179e1ccc4a489b08387004c3ea807d003625c400980670f6d006e00986530382070c0d7801b179e216c19e401b802606a400d42a98382070c0b7884a803706bc49a40138382070c009801b061625f442d82a913a226f40608a0a86170cec50542a98efe06fc0e1843d02a60dca00dc0b9002601f40de81c328020c6c19483a500360684185401b8cee2f3c49a81ab123e164caec8f80802701f4154892913ca252c0cf80b900fa1a1c0de80130cee070c00d8971081a2f2c1d28c52855301f44f282a9082225c2154c07d13ca004c207831f13ba1f4c154431f8172508c18dc6870cee1da478f832e86170cec4b042a9817e27a20e4c38b038e0bf47b2418f838206f418d827b00f101f63ef802100fa1a1c0e081bd037e19dc0e181c9031e26e477082a9068e1d8c9fc8fe6831f07240c78467037a063c010807d0382004c0e183fb1dc21ec4189837d13a90aa60e081bd037e070c4dc8ee1068e3ce479b82771bc107260c781c908ce008403e8687038206f4009867703861d8c7c28ee124be1ec20e4c18f0172008403e81c9137a1a1c33b8763055227020e4c18f0172008403e8687038206f433b81c32a520e7c3b183fb084a3b840e482a912c2068c4c042a9838206f43ea90e9211a09cc7e141c9838206f44e8898b038e3e941db8f5e831f07040de802104f601f209cc01503fa005c02f877081c74eec03c40d7802a07049c94027a852041a011c3fd00f100769c08078802b234400a801d2a2e008c0e489e6804723441d988d1002a25ca00ec0e3003a1604b35801d01c6008c2c084048047008c071801d0b0230f439680b90c8a353c1544023803a02e433a80e309061a0424080230e2e16042ac81068047007424492de803b038c24180152c6e0074011802713c6277c4a288f713b5009e0138023003a038c06b833b12ee06c49d2892e81af009c071848301ae21bc00a9637003a18e42fc8c3d0ac2195c46488c1118e35d495a85cf027225144e7941f137504e64e4941f1369035e39480e2804f261c00e402381ae248c00a80e308fe48dcae3807900460bd4179892a8047038c2bc8023094d007600a801d0c96279c071847f2b8e035c613807912460bcc011401d802a58dc502801d1262279c34286750ec2038c23f8483031e27e42e2892305f623dc4f884872195008e00a96370d0a19d43b090e90e8a242a00ed521275a063a00ac0210d0a19d407180150d02009c34484810046007440a89ab0fbe1c5c9eb94cd027104960929274831f28340c7897e85070a0c22b845d223d0a0e85c8455215105ce20f8d828273008403e80150cea49244ae4125a0e64d5c71b410785060aa403c40d781c615e43968c3c819b116c51d407980fa01e429e407d80fa109406680d7020e06b45708f1d15c5041e03e842501ae01e40668a5714b2252453240d786f601f609c8079819a041c03c8975024901e606b80cd120a01f457180790efe3cea03cc0d7120a01f40b98aeb15e2035c083890500fa2b8c49f80cd0c7201e42fc894d122a2334a8f945b06a105ce9a480d7020e241403e893d127e04fc0a0934102e61dac574417381ae0504482807d15e2035c083890500fa2b8c49e893f019a01e44a4894d15c224542bb88cd15fa2b9a03ec107019a068c4b485fb127e035c31c807916b22f3448a8913119a2304a2b856102e61dfc4b3807d096e124c41385772a3e2d8203ec9690efe033403c8b5d0ade01f43ef88b716be209418f4173819a068c5ac8b571292259a083c0d70c922c3c0838125277a05cc212816928c610b430989951aa226420b9c1692aee038a083c0d7019a)))) (q (q (ReplayFast.packedGroup 6 0x29f2078c0210ac21cac05c80df0e1e12a4389856701b225b414f801300461604078934d245218ac5c98bbb1cca03045c240f18026278447c843f01c2036c3e889e726a61a0206fc0d912da020c2b080b901be03c42b88567174e210c65b40f18106036405c80df0042277454f856302d204f455540df8ae615bc0d78a1c81b3020c05c802101b2037c3068573146d037e06c802101721cac04187130e1e158438384a901be2a542b38cab245250545cf40df804215842b985650c6e2a448ed934d016e13c401092291466004c1f3802315021e743da890d01e22aecb03859b14ea288c3b580de81b3008405c80830e2a329c54785750ada328c91481a71731020e05c802101b2020c4478715194d223e06c80830ac202e44b691e30e2a2eba041c88f12da03643958561053e02e4387802323c62e4c49b84a9024e004c8f1896d017252ec04185771592171c5db81230c324b5249bc56100420364447896d23c602e45d385632ada2782447c56101720084447956d0b69223e06c872b0ac20a7c010870f095202e4658888f017e2e7a254c0130fa61d3c33b879f126d03664f8856f0aca15848f1802101b212a4ab694dc89532e6c2548b9681b3478c4b681af0246036456249f18ac2478c010871513e22e644fcc1af158527c638a802112da1ecc65444358b0210d24f6c0b916a625b45f449e9944a171c54449e78172324466185c7167d278e0938a4293c302e45d9896d1955277e05c8baf12da329a4eec0b9147a25b454a497d878e25f24edc84103f911ae2358ca693af2b1c0d78bb693ab22dc0c049d3903a2e4a480d3ef120113fe7c484ff131125b619d896c93a323bc61f496d8316110c05c860a927f0f9cac24933916e09fa479c7d718fd203e009829f256e1b1a3d9c7d500cd1eb63f685388f4f20bc1364061828216742f1877100c21eb2359c7b3023d19d621b87bd15a515fe8378dcb01ee38ba280c93f281513ee3d387ae89bb430429c440da11e103487043bda0620ef41428e24819f163c0678122878b1a843a540cf878a033c2db8542819f0f14067801109ba163c439853489bb1a9c0eb8714819f0f1406480cf0b1e06f401480470a86234429a43c5878a163c26e874b0472576a26ec3c50b1e26dc0e684dd0ea23024aed44dd837a032434387c1237d0f1638a858f186e23ea153c7d10e6e1cb2052c691097e1acc93e407d8d22131410940798192480200ac013002a05a432480d51b6211f40c5818100fa178c2ee85e902a6064c27d8079138e0f1405282a70afe1002052c013002a19240b4818100fa064c6d885e3031611f406a85dd0bd2054c27d8079014a271c2ca829f023e1ef43e294490bde1d2203cc5950026178c049864901ea18ac286850109ba008408f944903fe4cfc03c801b28e608e4499876d1d2e23cc33a90331c4e42a40e890a28ceb0c24426884f101e483c33a48f39d6a3aec6e281d11d3519d60628001009e49e46ff45bb8fa64c9462a44dd92da13744ae44fb802600543248169030201f40c9812289bb16ec38b42a7938e02941e2893c81ab05a46d880130b1e192c97b80d50cea178c06484fb014a271c1e795c881ab05a497b80130b1e049c01e859301aa14d426e88f30e9509c67ab8df104ee3db206ac16925ee163c093803d0e2a23ec9f795d501aa262c3b2830a80f30a9c03c402784e2009a4e7c27113d907ee13881fa939309c455349c184e248222a4c2710a911446138851081bf037c03c4943928601e24dec271178926ee1388a5293734ab403c49b784e2281a4dacb1900f110ce138843292db09c44b64045808a01e24d8d51d00f126a69df8078934b4f4403c46b58d6a01e2010c02100f1268e5548078867f09c419f42e784e20b9a4caca0300f11f3613887cc932309c49a147618ec201e24c5c2711b49261e68d8078930309c48c8497f84e247b218ec2710639216613888588f5f09c43d7497d84e2456a4bbc271178125d61388dc092e709c46d6497184e2564a465c27111951b1e363807892d709c4584496984e248fa2a1c54300f1259e138964692c309c49b7494f84e24a5a0eac27103a9252e138894e928b09c4b1f493f84e2585249ec2712be524eeae38078926b580c03c491d84e224723d2c7a500f124c613893f29203240403c492fa31201e2495d51b00f1248e13895b4923f09c44b5490baaca01e2484c2712aa5241613894c091eb3c6c03c48e784e251b2468c271285122de13893f4914f09c4932489584e223d229dc2710a7521ce138922290cf239c03c47f184e21fc242dc27124210a861508078839b073403c484b84e249221eec27107b90a7e14f8078853b0a7403c429b853601e212fc25f00f1098e131807884bb097403c426584ca01e20e9c27103a5075e13881d684cf09c4133470f8e1e01e238ac71500f11c5e138871684db09c4136426b84e209aa155c2ab00f1073e0e780788e271c4c03c42a3854601e2200c2710801096e12d807884c3098403c48279476449237dc42b0df50a9e1d0811f046a0a9a3f4c43b0fd101261fb8048904b17642f385e52565115e22b8f5e8ff70f5c3fd4817947645f2013cde3004d19d60098674802b00547bd40df802a037a364c0150d91037600a80dc902b005459d4813802a21ca27bc01509ed134600a84d08123005404847b9802a) (q (ReplayFast.packedGroup 6 0x6e610080df0e2a0a7c70e82af1cfa490473481b910561fec73d87370ed512e614f84b90d0238c47388e050e8a15943b5c57f1cfd12e6004829f017200843a187350e8212e43dc8fcf20421dac81147b98e821cd43a180df0e2a1c3c14f8021040224dc8d391a520fa49043fd9193105606e225cc0b91fc240ec86984b921ad1a0614f8681219e3f8c81e8739012e436c16386b90de221e44bd476b856a3152340c29f0d02407c7e887390e8a409481482b50afd1a0614f82010aca15fc340919f210a1ce404b811128e246b2340c7450e6e41eca41919a8aff002405c802118a9159615782bb20f61ce48404557897e1a4447f430386062fa2296c0b913d103c608680aa81bf03c406f92d90ec909a639b932c81e3037c07888d30eaa1c4c9a9933e8213042407e8d2c8207040c2bf41199b96046413444ab8a5a28a2078c02101be1d9496a816d0c5a1924004801301720e6409381230c9a526c02a872910de155c2ec91ba81c31cd43a087b881bf008c00980210542227c36387130e1e16043998c0d0b5e1c5400480b927461f4499f87c901be1f4c3a0811b0aca03841aa86cb0bb212bc255922f01e2182c033862b0ada15a453c40f1804203c44ee45658542008400987130e663034b2783a481e303c42b7856515350386220839701c115a60d78681165615a459a46818ade159459645af9eea3c0c199909a81c3038479045a9a94e46da2a5c34f03e908168da908d1d0e40bc1028dbe8a5b25b4523450b8a1651d21adc35506b616a210fc0210cc1036e7dd80db043e3d92176c61109250ba63aa88d283e31d6cad941e9824e0e62004c715001103661959142818f14b48e4408394fe000a004c72b0012031c14f8083069e0d341744083818e03643ad87590eba002404182ad053e0a8401083a303fe1f2499f8741111e23e206cc009018e1c4c14f801300421b1c39190ef101e07a41d14009818e1c4c92d80c701060a840f887450e6e0bb40978009064a29041e0880e8013002414f81f10e6e0a84041874505da031c01180d885db3ebc795833922810366a5d8013025e00f4014875d0b424a244c4809f05da0d7c1754009818e0c4438780830542008406c87430e8200242a590d5234e24dc11082171f15152e389925a81b3031c18880830542091c0f8874500121cdc3a287d3018e1c4c38780d901060a7c1508013004210d447c925b21aa085c34084512af610ec3ae880e88a319249439289002255ca0f8c0c70e261c3c065c0130e56160421a8d1908a21f22063c0c703e21d1439c87130e1e004c2c080ca81cb004c2c087e681974e8c3e440c783e21d143a187390e261c3c06c829f0542004c010854b018e13e412040c780420a8414f80d90e1e1c4c0f880230a961d143a180b9073205ec0be80130172165408f80e50196178c3968d1905be2744063454b8e8a1d0c39c94bb0a96162e01e94f92891152e05c854b045e0bac08e83988a97004c11f84f98b0213e43e441f183e2020c14f89e70ed61fac2d789ef0b1623d441588310e6e48f491987f31de6152c79449efa12a0ccc77f48f58fd6020c3b585af006a07c44f3829f0b1620c491987f31e5a3c9c2318111043250623f9c333208e025c3f9458b87ce190c2c588f48fd70a84041876b03e2279c156829f1be23d5c7b68ee5012e27bc7d884630fe604443f549ef8e6e23e23b5c1f101060a7c150924113de1dac6f88f571eda3ec47d48111012e1cdc01b80ab27ee3eb23b5c9ef03e2279c3898083053e00844f8872b0ec64d4c8008e650eda589c3b58e4b20aa24fc89f49f1a12a435c1958737214a4d4c73283a493df07c44f387d30e561d3a4f3c9270e821cd438987e6927f0444a3b49378e821cd400987b9017230fa421c4a911ad1da6091839883e30a84041870f055a0a7c00980210e56227c3638769108623e444781ff0cfa07c41d148f99be23d5c7b68fab1f5a025c444488f9cea4354088830910a2267c321919c90873e1422b8faf09061dac04b803502224854184476b842a086489e47698e56004c05c87410f721b048d38d190746471461f45ad817215d42b685ad157a2b1c4c98ac8818f02e40c08137018e18362b685ad157a2b1c46a8ac88b5b06bc2d6456d8c1a2afa063c96d018e068c2b6468193da1a044b68be713262f82340cb5113262d2a315c5ad035e18365c485c7173916b605c8bb70b8e2e4a2bac0b912da15b40d18c87195a17d449f456d81722c4459288d5164d103e4f6840f0a0725b4a6c440f96a22d2c2e38ab486e741d42d69082827b1dfc1b940e19f4a0ccc87e40db844a3eea06cc0830042036c06c40df9f5e441c1998f2a81b7004c21f872b2c9e1d142c483a50eda1d948a040d980261c4c3b440c78172321c5938c6f1ef232b2041c29f017200842b0872b0106036406f813d0ada1c544ef8023191e1e742078cbb0ad61c3c65984a911f2038406d8503018e2cdc4f78b38818f1c4c0b48013018e1a02207c9df0172158496381ab081d15b606f813d010602e438a8aa489e3297c3b8413d81b206c406f80d901061c540d78a1e81e31c5455085691531037e06c896d01061cac2b080df01e215cc09e92c7035e283a09ec0f10aca15cc06c8083035e2882078c0f10e261c3c05c808301b2008c01089dd0e56004c2c0843f15661f449c7879f101e) (ReplayFast.packedGroup 6 0x45406f81b900761c4c38a829f00261ccc0da8fd51c1640b404b80d90c8506d610c803d0d26008410281b528ea39b47109205096e2952102c6b7105620cc1eb88bf1aba1b5425b83a526560d0c6828eda83ef00ec01c8693053e07dc8208e3521ca3f9c10387fb105651d20dcc1f703720dcc08a41f780761c4c0098732837300e434981f70e2a1c4c06f82050b2a48140dc8831246600ec07a829f208238d404b8303806a02aa102c0390d9a0c0c3a741f78072086408a803b0d9a1c4c387829f0542004c010830303ee049c39c820507561cb427c843d002a510a102c0b9040a090461f41f783ee0c0c01c803b0d9a1c4c009811d0e661d3a0fbc30303ee00e410c80f5022a00ec14f8021023e048c39c83ab045e13342bf83091c1a423443491b486070a8406f829f12561d140918055022a1cdc01d80390d9a1c4c38a80090026008444f86c707560e9499785c3179e17642579205275e4fbc07941f78072086407a811500761a4c06f8009053e0a8400980b9004200d4a3a86c3106248cc0558093012e2a1c231908d0e8a24ac091803d00aa00a409585e307560e9444f85c3179e1b1c30490712935045601d80390d260a7c1508f850906115c10c803528ea025c418923324ba00ec00981150d6207da08ac0df054200e43668115048e00f401d8f8509061a4c10c9475106622fc36a84b714b507de44f86c6822b0a84004803900763e14241829f08ae025c349821928ea20ac91e8ccd106622fc38a80130172008461f830308121d1439b889f0d8e1ac436a91a3022a15bc525403b83ee1cdc01d82e901be272c01c86cd0e26002415080b90042210446993530eca16cc8008065054e091cb0c823104d212160428398854f0a9cb13423180260164b0b84ff0bc507de42080130d8e1d5c01d82e901be1c5492089cb00721b343898009054202e401087650b6601943e4873918b213a40429617045e4cc41cc40d9a4e23332032c1f903ee12e42428062807700ec15080390d9a08c411f80b90042019461f871326a60ba406f87152482125499f80d880771cdc3a280df0eca16cc2d282a100721b34118823f053e1c549208065042a0ba44e58009004200ec25380ad842a1a4c0418bf709ca44c489b8d8b015a414a272c4c5097e3632041cffb1fb63fe40418dfe80771b3401084e51efe159425b8bf700763fe22b2d44928be2442272c82506de1394a2f42318072037c17489cb0d9a1c4c15080130172008425c869904824d4c3b283a5123208c43a282691312178c04f876884630ba406f82a100721b3434c82410e264d4c3b284b9139600841d289190e26004c05c89890bc6027c397933f0ed1085634988db11ba0f5c41681b528ea46dc0dc8e031c32000435b8982837306d4a3a8e2c80cb0ba406f87152482272c01c86cd00120a7c150802103fe086410380651fbe080c4778fc51bfa12e401e8097074224642c580870cfa03d441c406583fe00842b281ff0cce511201cc0df00120a840108039037201940ff8231139615943338fbb1b1e08546bb4667908252b22b2c4b90ccd08c611881ff07565202032c0390372002414f80b900420194118908321ba39f48a38565233a1ce43a291ab235e51dc15a810d2cba08bc6db4565807206e40328e7d21ba0a7c841871300260454a3b8733235508c6195910c80cb00e40dc80df0e2a0a7c920806506ba0cac71e9101212e41241188097036a1ce44158afb22150d7685391331c9a415c0da8097010620ac89e923d0e7233348a24231a20a38f48808083212d018e009806300b2091c25c881925561d543634065939600e40dc80df002608c41ae806500c607bc36387550bd612e62d9876486bb002401c89cb0972176c2f4835d1a8d12e601c87130012276c153c01306aa4d4c1534445979e276a118c9cb001200842228231108207e2222c5db0ccd08c6389876300b2017c38a9241001219ec3ab81f706aa4cfc38a8009053e04841188e9f0d36278a118c4e9219e38c486389af1aed06e6389870f00120a8400980210e6a1d0436086c70372111449b849521d208c44af88d7124e1d94aca81f8888b1b0400984448373004c36086c70e821cd4389870f001206e4222c1ff03ee111444f87570f9106e63a0870f0542008449b84b90372102225cc0210e1e24dc3a0874301be1c5492080d9037308c41d540d98f720364884403981be1c543878009053e0a8401084b90ac200e439a87410372159449b868124821dac3dcc7b90656390c04191028f7344ec0418e548ed7249c4e5802101be1c4c00980b926a61d942d9869904760e9409383991312054c030809f09b51a6601083aa8d0302e4204902f040a46d411d82bb17ae2f440d78ace8acb06e43a087350e1e00840ff8201042a15941d590028acb07fc2b283ab200915962b08842837306e4285c1ff0e821cd438782a10042142c1d58f848a1707fc2b0884303fe0eac24a41b98e821cd406f87150e1e0a7c010893720863fa487390e90ff6490441581b5219900e625c80df0e2a0a7c0dc90971c6240f419590dd214e490486386990a2600e41b9c02106e506e625c80df0e2a00840dc8fef1c0a0cac8138ffd2482406c041837383fe0eaa0dcc4b901be1c4c38a829f040206e408a808306e60abc1848851109a267c91e850a8107045428980830369))) (q (ReplayFast.packedGroup 6 0x255a048c20920de001a005c12900160dd4498803f001a075445b86ab037a2e0c3b28ed110824d4c0dc876d04620ff404887df0f9207f439a824483773be4196904e83731fb445b876521ee2e0c00583752a4a109c200816f25a904a60948931001e24e4005837503aa20bc136826b0786473c118876c82531c1c00588b70d562e0c20240a79c860cb46ef400b814e22643ac800a814f07bc20081d5043e08a4498800f0fda22dc49c83c3042a091c1d2400b83de075410f82370452081c0ff8931007e00ac3f6820503720ef481c800b050a0c7c34a8517207a359c35b92d3098a30ea005c2070fda06e481c847b0376075410f8237045207fc498803f005622dc1bd903f1af23f9486c8129012e131402686b70d2207d400580a7062a06dc127866c840b09341488277040a04346b6424d849a387c69a8e6b1c0e39e415784c50d221adca45424d84f20c7c18d8e1d1a565964465807c848f176c9d841ef83aa087c0f788b725aa014210fc21f040e27ac118c931001e0fec3d3421f840e27ac498800f0d5620bc1358401037a1604a9f4215a1ee1d92104d06f0591081e35582070c9620bc38b420793aa07be3f686230c5a18bc0f788990eaa270499f853283df07bc317882f1da20f74b1489ea840b09dc81c907f1fa601f46b641f583aa07fc498803f0fda06e46bc90c91fca4364026928f0d22131405341ef82de10020dcc931007e34b445b8dd70056003c0ea87ed1c5a11ec7198695113219fc3a987591c4a06ec19681291c4e08dc1148e311bfa06e402686b7055a09ac70786ef049a4afa0f6c235130106e649087ed1a5a596471641b591ce048a09eca6f094d045638f838f144d03961ba832e81bf20c4919830281b338ac75c4039a1fe3c8c196912e8013002401c87130e1e004c01180d92b664a243ae872d0e6e57b206cc0130e5a1cdc2c0889c815b1604aa5872c814b054c35d4065a1ca41041638fe680c73f5415d908a801300e40048021069a0e92004c00900720f040418063054208fc032408386be5672032c03925ba004c389870f0b020f04308802100c61c5400482a10172020c1018065187e57c4874812f02fa05ec94491b917964cfc64991a72a6a046c09184aa81070d7c0fa406580ca1ef439b87450fa600e41e080630e2a0a7c1508021094e0364207932d250e00640088c6706ba020c10a80ad17ee12dc04640658e8a00e496e83c10e2a004c3248451087a019430280a52caa350404785c10c2a178a052c29f054224ac10f406580721c541e0802108a210f41b080130e261c3c2c0861100120d8c91793af240a134c09392e90369018e3a0873500721c4c38780130b0207dc3e486210eba3c2201cc7130e1e004c08a858100721cd43a086c10af21f2201cc02101720a8414f800900720454052813d01be1c4c387806501ca06e44e580631082234c3b2935303f207f480085b304d2091c242823083730a8414f8039027a0294032801308ae227c0dc86b10d8d036606c8f8c83733efc15a86f10e3623c49268ccd012e37da072c0b901ca115c2048c55056a3efa032c02101720a840048115027a037c38980130e6e1b14399872d1396018c03282e10eca091c39785b3090a316209ec115002600840f681ef0e6e06e2052c20505421c5406f80391bca04f47bb87451eda1d047b787371ee6029408a8013004207b644f86c7074a07b41d5420585421c5406f80391bca04f47bb87451eda1d047b787371ee602940f7c1150e260ba49a982a70fa102967b28f8524823dac01b8513014a0e4c368413d80720a846f2829f1e9a025c06f8715027a1cd439c8f6f1eda07bc7c292411ed61a4425f8513111507be09e87d303730454389870f0026160439682a70e6504f63e9803905420454389870f0012004c010813d075616043e484f90af207bc2228f74827b0a847c287d30e261c3c072411580721c3c14f82a1004204543a1820506e6471428580210012045439a82a1053e00e406f87410e1e08141b9813d040e1d0c25491c503fe008c05c82f705f2195454a8c87024e0de4a2f81b918dd081e05c8c54840b1d0439a89371bf23d847bb893f1f810456150811506e6080a08ac039022a0a846f98f6f02223d0c14f8f59055e15fca3b8fb90e6e3ed20fbc5812bcd04f67ca8f4b1bf23d847bb8fc102220824a3b4115822a2f3c06f8021040a07dc15086cd0756090454e8115001202e409e8359040e1d143de8399043326240be817b002602e4042807b0246027c2f1949b0c1215442f5420781be05f40bd820503ee0a8436680210756090454e81ff022a0d0c01c87130e2a0a7c103857f06ae3d3479b82bb05723d7c7ae82191d190d5e0be817b0d9a0eac1208a9d01720e64042807b274e0d5c7ba884109724d921abc2af056a0acc7a48f471d1608669a99534840f3d2c6fc8f611eee1adc1578111054a0782102c6cd03ee045438980130bce17a41ab872d0e6e1b2c2bc87d083ef1b3401c829f054202e40108203047e30fc25380d88373037c009836f0f021dec36341158d9a00e414f82a10172008401d83a5047e30fc7bf80d99ea23e547b28de90e6e025c4448f90807707fc1d4820280730a8401c86cd007603641208021075604520dac4ab01de1a6a06cc1b9022a02e4010835b074900ee0dc811501be00f4609803903ee) (q (ReplayFast.packedGroup 6 0x25b4a67412d85ca1f0c09683e484e72a1c13e827304ee33421bdc0b906f625b42b48ba7175e158c4f0437b8b6a0de62358b9886eb0f0c1e383cd09f5063e32280b912160614314862f05460f5405c8645030a063c2bb859711d90dce20195ed072d0a8e151947904290dbe08b807c86af0d5c71742f394ea0bcc208806f02922a5c3008773146650c45409301151a339caae91fd15222bfc5478a670946185c5ad432793561d22179ca97152a29d49bb877305e61f542fc89490f262a0447e816f1aea0c9c0118c7925ee2a3a1b1c3c30e590c9e179817e863f0c7c09591c686330e640b48327151e192c18c8180864f01bc1cc82ab14ea05a418c817f25aa288c0e58f791a662a04489882300461f4c63c4319952e0bce4948319144619240a0813f07320bcc540831f8f4610dc8e3817728a50bce1798a94863304dc3938bc90db223f40378399237a05a45e58a7485e725241558a7485e302e465681cb164d09b6338826c85674bec925424b8c3e188466581db8af225442c087c882e7187c382411b8c9226f208ac1af00dd02d63d48021016a0c7c028896b0e6102d605a80b9042902d6aae81fa80e30684037ca2700e2286c037891b0e5602d4329833b141e10fc1558589103e285c9c38a22816b01c450d8a270fae2894aae8411016901c6037807112a6283a038c06f08560454512847300e2289a08ac02107ee01bc7e3806f143204542688a22822b289c15985f90f3a18e4037859b03b6243448a8abb119a22c432b92ff0ac2141c18c8a1e80df01bc513811514364f745128425142e252450c83fb02e50456513806f142a046c21b8a270fae110c1f98115179e285c1d2840b223202e40118a2505e617e443e411b80de05a450c80c11796285a037c06f00424d6450d406f942a046c17982f1143628443ef806f144a289c193847508ee0fec1cf824a864f1084213824b87b6286208dca0f142a0c9c50c841504960fbc290886d121a0d8c50d8401035242c481a8cff144a191408d4363943201bc512894d144d01be0378a26864f283c50a935914360c9c20b958d142d0c9e51382b308421f7c86242b38faa01bc51242ab979e0e62102c62900ae15da0c3c5f10b3618fc95889548203061c2ce8c210fda189430e89b080970acc1e4810100964a944234187830e00fc102893111f634841558cd6840b12dc102876700120a6c5438d1f19ae3484192c6950a2e3512102c20515c9061e2eb85df09d6061c371896885570a446804187837a175c2ef84eb09ce1a8430e8629040a061c004829b0e7a1b6c47142058b3a168c021814283f7081401082ab07f6247c192846708da07060e0802109a2346402881fa864b081415583fb0042347448f42ab80420aac10286f9119e1c5a155c2050df20c9c010420585560084102817f055700841fd89c105561a9c441800b11a2212c4b3801100a20c941aecef708fe0d6c13b909b065a42b21adc35b1ca50aae01082ab06150d6e6ee832d1c810d667c98fc30f123eda1abd0b505263db2121c243025e0ca2198c2871bdd0c6e831898d216903760b880dd09dd099e48e831b0f59091e01e8576829f1a9c02181d6823724741e9826680df1f8c05c806f08f102a65b38e8680df0cc49b080511e2a1f8caae80b9281222b4b358a0100e2053c2b0805100420b8c054811b00de01b45278ad50a822b5a054c05100421c1c123806f149e02a456a424780420fdc6cf414f80e250243f1936100a2280432288ad08220cc478a80210172053c6cf83ef2696091a0a7c475004210ac0778429029e0bd475642479716067c589407181720084aae93611e2a01441989409115a1f8c500966b0ac210448f98a2306ae0d64383874300e21ce49b185db198a104c4c287cd150603bc53483ef13fd01c68f986cf1b6e288c0388adb143e091c27984a30c7635521acc0212aba1f8c78a936100a20cc4a048411115a47ccb35856114460d5c50080b906b21b3c08d807116d10d66010955d0fc63c541989409082222b49b08051140247ccb35856114460d5c1ac80b922f60fbc6628a8286b30d643848a9886b302e43848a1f00e2046a1abc59b0ca628445248a4d149628a4243863b028e02fc38484a309e60a7e6aa8783053d0cc69b08764865f1be4193c6a70e2d0c7e4c8802084cf247449e91e904cd0c6e26a898a8113022457b8e36862b248c0bf42e78e8608520b9d421084a05a401093bd083e05cc2cf82e6860702744c542f9984644a20e1c64b03850ba600f843885c3584c13d407d806201f2164c9cf05350b1e4ae801a8557258400442a7929e002213dc27b05450a862bb8184853f193c28d42958712218a13cc279070109ae106833084d31de467c424f842e10720dfc1bf18b1093645489c28463159c2438231021a040444b851c81ef22bc29888af113622a495e84870c76132407b8b5a848f288c50f8487143908c62c180fb064d087e5a7930a842b0a54155420996ee2ab451f80c314e102a6054950a840f004c9f78770840b041c491827a81a71bf40698ab883fb150c92187a483eb1c5429a411b9b3e2d146df4109821238d408d8e748213044c08890d48207015406b4091a3b62c542ae40078206001c04881091a7904660e682aa8207040c08c41ef92e20a720eace73051e38ba0dcc84b11f60f12094c04d106a) (ReplayFast.packedGroup 6 0x132c09143e5880200221edc64b25ee18b40b7937a877b18e41f385f90cae231c4648d75118222349a88c628727136490c4371883209ba1a4c8cd10c10806729905b040244e2164c3c705910c961a486f485cb274c5c442b593ae2e72145c9ed0a06533c5a642018dde0f1205ac7e10169031604a80c4814750e487f402b80560024008802302f6006c051869d23ca4d4c1c9929110ed028e145802b02fa05ec011849301460084009813d0eda17bc15a40a39f26008405c80a305163e1424481110e4e118c004801b229a00d434b86c303fe080480186c115b20c94aea869f1b4e145c89c40a3851600ac004801108121a748f295ef26a61d944c485b3003604fc0a080230042004c94880a309e2178c02b82e4856b002400887e90c624a4400d428b804600acad9875d0ce61844944817d02f6004400986310262197494841318012006a032c12f078254ec3e54063975a32b2015c011005657c405c8021181a032c68c8c550efe008c00981b90f4217bc8dc8019003e04c4a54826f06e21f1403180648373008405c80111a32008c0048c930e7a1c8400d961b0246042608487268197008c004801106424a1c339867f003e032c137801a80571a740048011004657bc9a98765124e19243e4872b0ba2006a008c0110516008c004802b03721d1c09381231812006c15a8c0d0eca20bc12e961a856b0a2c004802b0e8e049c6048123073e01540dc82b50022004c2f18765064a1b6c36e9448864b227c60680130af20ef42ac423b812e44e401b80ab100648f44cb9002837300ac0dc83ab04764bb2015c1b901720e6400881b9051600ac52e87650c920c94335873b200200240118169266210fc33a801b18120cd63b680b905fe0bcc03781af08390c960dc8194805706e4015819581720aac1d2402b856a0a2c01181b900221f4c00980b90d9a065444f87470e760c9401583db0ab21ac436086dd1baa3e14244900302220cd40a0831900de103c51143358222002400d802307ca0cd48a686e922a10f960be801301724814ae48bed25210cd619a914b078a44da19ac2bb0e3623c445e920f109a000c184833523890f6e14583250e760ad400480110dce1e84aa683bd03fe08b4604829b05fe54e490283db1bfe34bc72893a11c250f6e1ed83c52152452c49f905887b7428c829893f226d0f1634a851702e71c2c91a80028057004444f8195056a004c01581730ab100ae008828b181a0d6c14d8ef706a200241f4873b0d821b740ec85b7005644e428b81d108b21f6a0b9c28b0022303414d873b001225440b990c0864b004444f828b0012004c25b86770dc61e841e28c0d07d20a6c2db8324878b0a2c0088dd5077b0024249801b0e062622192cef706b60c9489c4195837202e40ca42b5856a05f40bd869d0d420a2c00481b9002202e400d83c5092612247c2811107b60e64037818b077a0e34227912d087e19d21edc2b50d420a2c004801b004619c43a386df0dc2049c091944901a2586a1e2c1b90dc20eaa15ac69d0d4206e400886e107563032145c01105160f6c005831d06b60d44148874107d10a2e3a081b9058e147c34e8a5d26a61d94417892708021924a9f87ae83730044010846d07f61d040dc82c7067a0a2c3f8869d14ba4d4c4c441b98e8211b4010801100160c741e940118fbe00420acc64b09b900460ac82b5078e0f043a3873b0e824d3ca9d801103720b1a15ac40102b107a6847840d078a3c020cac2ab0ed9018e03182b5055e40b20acc73b0046004c0ac83ab074a0d342f783e482b349b401180090e8e1cec0f48405082a05a45e591bf032a0c843b6843f0cfe586c1638c09024e0bfc0ac806e883b4e6c5594335866a144c83b44158046002405c87470e7607a43e986610246049c9d18c0907ca006c1cf82d92c36182ca4d92910832019c49d84fd138e18ac5648ac11586563c56341e981724a240bd841517960b1c60481e8882f2c9c4b68ac8882b1844097817b02fa46e43188e652521104e51182f3081f06bc296440b8172321c2e38cac880b04c435d8361237257b2201c0b916222c944c98b2687fb15dc0c0434992da0d221bac5e106e90fbe8ff801a86c30d8435d43e58fa257b4a4443dd81863722078c02d01e10f4e1f4835b05220d461ee90ac85df002c1e9840c85170a2c77d42eb8c9614e216fd03705be0a44146917d001646ca16fce83051e398c0058e8684fb1f5c94c425d8e562664009859d0f0a00843e9825d001a0064a3f80d110ba0eac09e8123297601643a382ef0f7e015c13e817f0b66258c169c60b00ce0b7c5a9427d80420a6c1f2425d8fa61cac009878501c6171412e802106a20e9400985c500121f4c39589990c921e140c08ab1274605ac2bb87d110260bac13e8041007e1704163884129ce0b4c1f2c60b0406019c4f682dfa99e1d7a13ec7d30042049c08f874705be17244f6827d0ebd0bae32681cd2b95097600480130042050409f85e305ca204c3e1825d1a82006c11582ea86a3004c21d957b136a178c9d1428b85163c2c3198de705220cb4aa3428b85120a2c727832b06a10f76781832d21350f4e00583c51e020f4a1edc23712d10f4e005908e878b09dc84343bd85e62f3c519439f813a0b1a1c9c4710f910d1e1a38988870308a443542e5817204dc1cc885d024e04fc2b085ac84fb))))) (q (q (q (ReplayFast.packedGroup 6 0x44b48958e470836145c89340dd817201e41cc80110116170c20a802300121f4c1d2876d01ba04dc17b825d083226a42208397013e481472391270a2e44aa06ec76d074a02e403c83990022022c2e1841500461f4c9d183db06f604d4324825d156211041cb82f8813753745cd4011817201e43e980110116026c06e8649080205bc1cc92eb029a03cc0e1859d058e1bdc96a813f0026163caea87370e2225142c08435024e05dc10c40f3817201e4079839883871f4c00880790116026c0a680b901ba10040b792d5027e0e64975828a829b02e406e84010732027c2e18c7901720e640b792eb25aa04fc0a68561122a23340968350829b2454466890d257a004c05c81270246021434485b5025a08ec64f412d928e2bf458f40dd817210040b78399025a4bdc04f82e318f2245446688b105e2053406e8afd0ac24bc40e4412d81720e641f38137029a34cc489860f0e0e04b463c809e825b170c9f7816f0026163c2bd95d50386215c3a5811b27c604b20a6c0b905e24fb40a6412d91ce04b204dc07901720e64045801107ce1f4c4b68203026e05f4129809b27de0ad431e821d1a66244c30787070b1e4b943a5872b0235026e3e980790116094c4b6820301720e640a0809b01e71fb447d954e81370a9c3e98079011625b410180b90282094c200839900260c2c2dc858f01365754674812700aa186407942a78fa601e4045896d040602e40a0813f04a60e64145c58f2baa040c0934253813e02e44b6839918f224544668253035e2bf42e18ac084a725b410180b9026e027c31f8c79122a22c410e82b5028204fc48988c104a6243495e839915920e342e18ba70bfe08ec08f806902c24c84305423b802602dc3448b5b13c1087605c93ed0b562b22101c0b9080205bc1cc92f725aa027c63c82e3056a245446688b113861afc18f8ac1262e03720e4cc9d02762c7a0e3c03f11f50326064920a828b02e40a2413380124e8cabd83ef04dd046e093949b0245036e2e983a4819304cc96a408b80f202e41cc80c90fa604dc06d82f70116100412e40db80f20a2c05c8023019225acafb81c9026e0e6404580110fa604f430585d30dea036c033871c819302e403c839901160324afb8765105e0f6c12e872b02360a9c200821d047504d609a856d0646100a09ac0b912da274c31582b513260c7a064c0c9080202e403c839900120a2c00883ab027a0f6c7299481229a027c28b85b72271032604580c90c9216fc2ed953e819301e405c839902de4bdc04f828b0046071c045820301921d144df82dd05fa04d47748faf0276578418f42fd81720ad455f813b1dd10b760e382fd1ee9032603c816f25ee027c1458023038e1c240088f7101923ecc111820d1f1e3d141a78454840701e405c83990046022c468897f2746080c1e383c305ba0f4caf68454813f02e404f420391a20bba045c07901720e64101808b004626042a3897f024e1614a6d408b80f2022c10185b708020a6c100c00901720e6407a83ab027a080217bc0b90aea1832101c08b00f200441d5828b027a520209ad4611959022e03c828b01720e6407a80112bee0d6c101833512da0e2c06d81c90012008c00d895b01160bdc09a408ba14e42a46b88e2721561ba418b808b078a09bc85290a309b2350219ac07901720e643e983350de90d6e73081f90b910cd6afb807901720e6400887d3066a0d46a478b9e866b0a2c1c880b907320f9c0d1863916da0cd400480231712223448a88cd128e158409381231cc20e7c3a58d8100350cd60058bd283f32f8c44c800d0cf607e2100c20122990c8e0d1840a863f02e420b40d9872e0362176c0b9069625b44e9840716e90b2e9918abe84771d949a786491561065e1e783c7123a30342498988829b518415a414596da04d64928b7481bb195c9fd85fb28c22b1a064d5f71e15027e1bc89df12da27e203cc079179e0e9203cc079179e1db203cc079002605a43248015179e4b640a08323063e03248df8199090203742ee859f013e271c3cf87bb08020024008874b058e0cd444c839329e50326009807925b219240a0831f179e0054064870d0669032603c92d9002619240a0831f080200242ce832302d219d416381c50f8200443a585610f7a271c3df8137179e00541f387d30c0a018404f84db028a0cd4034834110c2094c09a80c9035a06c41de8b28819302e40648b2702c2180465840c98192103a09ac0b900de0bcc0d781610c022aca064c2fb206642ac1658ea280f301e421b842f032e207c3b687370046239c4f540798eca1f4c0b4807917961db48568e530222104c0374079880200243b28011017211f46d88bcf0eda01e4064814d237e1efc3e0874b0b2a047430481350c220c842f5867b096904d60088009237e1f043a585950f7e1ef43c28bcf1b62035423e801305da08ec01485a3026a17ac0be8775096908ee14d80f5001226e493485b700863bdc1a883e904760d6a176c78502d224ac60682ed02fa19d20a6c0c90f0a2f3c6d88401002617a40a68193014a1a1c4dc841f024e1cfc20e87d0883f2be401e8c0c80f3136c08f86b3014a05f4606829b007e136c0098687040e01e4989441d8f46251494993a30012010c00d4419abaa576c323923b2935105600480110e525152207c0b918c2313c0608c4a881b1c245d744058e7e) (ReplayFast.packedGroup 6 0xf5c42a815882ef211491e88d9109a05660f08377060d04ce35b8133060e11a4428837d02f2083a099c38f06ee273410740f380123024008850528e61d4206dc0cb055e09dc11a80bb045607fc60480110186265c4228849247a2364229884d060e0ddc0f0866301b249ca065c277001208d405d822b03fe3024008902920561a3c37780c301b21c2c22988550195036637782850a0a14549229473096e467c811826b21ad032e088845d061d030e6048285002207fc11580c3219a465480e868f132e0abc422923d02f22134107838f060d030e14286ef0d2a12ca05dc00f002242bc82e82770012006c8a7803f1812452405d87f50b6e19bc89d81d1055e0ab4a5690048177453c34786ef03fe08ac80286b704d609e425b8505248a50fa051c235131d0286004800f002246cc8468e8723321bbc08883c4813f003c008805185be438c4b78e3680773a1c015c27721d1003e01d802300760a6c00480210026004402880bb0b3a1924015815907de003c3e287490bde0eaa049c037091a48b4055400f80a200ec01080b9017600ac0ac8093013a1674324801100261cb4007809f18aa0e9496d87290142182c3eb87d5069627841ee8b9e8143004401d802100560e9496d8729075607fc02880b901760564049809d0b3a192414d80130e5a003c04f8c550d1a182c0ca80f50fae1f5401a834b13c22e7c0618e90813f1a3401d829b004200441d581ff013e028c01a8f771d2a02847d340a39c6e374473380a1857a06342278b6c806b00d42d4409f8076008407a8194801f05a432883a5002e003c00f815309ed00ae028803b0012004414d802b0e92360405080bb0c92167406d803b0012004414d802b0e92132c05d86490b3a0144948802104d22a2c11780cb013e42442ee9525033626a406c409f807601449488009053600ac008874901761924134822f0b3a2a2c06586a905d61d442b084cb0042514c07980a302ee027a079c03b0012004414d802b0e92132c05d864900a24a442ce8a8b28a609a411780cb0d520bac01080b90c16027c3eb87d506960c7c1ca80f2819700ec0048011053600ac3a484cb00a2008405c84091f0a514c231860b0faa50bc1ac834b065644b205dc05100760a6c00487650176032c44f8133181a00ac480822e826700ec01083a5032e189c310805100760564132829b27de04ca0cbc051017200ec01080bb02b202740658c550eca4a440088197032206e46808ce5057233ca0dcc765002600ec0088c930e661a3404e829b001226241f781b90b5e070c32587510d5e0ae44cd85cb049e3a4a0cbc03b0475056601d8021002236044f983a4819700ec028829b00120044308825d01b618840ac8197003e36043a489f30195065e008953b0381056601d80510c2202e4010825d01b6188414d8009002200ac3a48d81003e4a1ca9d87cb06be08fc58340bb8eca014401d829b002202ec0ac817d032e57c20acc15904bb02841b84197802218840cb867f0eb609bc00f81c1ac4a1f2a0cbc01106421c8c1a987ca82b3004401d8d2501b74a4432886310f3e219a05dc01100760a6c3b28d2500a22f0c0bd817d27de1942028c0111a32014401d825f00120084009801107464c942f7872b0f921b842c040798e7a00843b4405180760a6c015803b00120044992403b80f2002c0288013002202e406d895901760f0c402932723b214ec3be87790dfe156434e803b074a08fc61f40db802600443518363103501e60288079080102ee200805180a20fec94181fb0026004438886fa80a30fec00880bb00a2119c06d842305b625f419e83d3063a1d2206dc8a710b20cf205dc3fb0eca20bc2688c7680a30fec008847700a2070442c40518022014423b83fb0fe20a5c1a381c112790146008847707f6147c3f6855b02b255a40284079832e0a6c12e80790022220c3258267055a0f0c4b5831d078e02e406d91cf0eda16ec05d425d80f20f3497b4079832e0a6c197825d00f205f40cb829b063a0cbc1e783c300224c9c992837484bb0044129c8050749065e0088805074a008c0089187032d092637f881482af004c00880b902ad08ee01083a4845f004c0088326843b010c60c4219817208544c880b90c8a0f54101c17f14c206120f7c8e72715022616f808883930cfc38b85790e421f2206cc3a12c160362051c0110145070e7a48eed06663fc20dad0e31c6e43348218163806e025c12c851719d900e60088038829b37240888ea6828b1c443964135807e24c2096c10524b1037e81d82811c5d03763258185269605b40f74079801601e41e940118fbe0042045c1b50e9501e616482ee8023022c0ff8079002602e41f387d3073203d400880230c1610542e1806701ba0534172879d01be4e8c1ed957b013e0dec31f813502ee2f3432492d5028a243448a891702c6193443692bd119a21fc1df811f025a094405b94db08ca16f4a3885ed0a8a515c4f040df80f202e4008802307321f4c305806705ca1e740a6808b0b86105400480f507ce04dc17b859d04ba106404f837b0c7e05dc0a28bcd121a2454489891710da233442f88c110fe0d043c881c500360924202850d077e26240b392930f7a047c079822f025a119426680df0c8504b60968b9e82ef02e41cc860b00ce0bb416585f9280a06bc4638d6b27e105361ca832481e7)) (q (ReplayFast.packedGroup 6 0x1bac065c09309860eec24840c9805a027c0558033006a07fc025841b00220e0411680c928ba29ec89d40c9901220a405c815f08ba01bc0d980670316182a025c00f00224234874804b01e24554919845d10a60c3a01ac0c300a600446de803521c5030e01d83e4806b00cc0078011021a02bc021888301b642248d9841b01e221ac8cb8807100607fc46c87fd247a00d48158381045a453c8d4815f098a01da01ac04d055e00d2019c053001e004404f8009018603240198dbd2112438c81580f1055e082c02688071006236491e80359a0e078a019c09f015e030c06480350756012c004800f002207fc11b80cb006600b40989043121e3fa406c92268263003c008810d02623f5c814901d012e1e3a098c009001e0044053907906de4212053c02d055e029a019c00900a6003c0088d6f1a9a35f46b2892d055e00cc43840cb846e073402586ab00a6003c00880cb1ade35346be8d651b721bbc15780330d1e21c413585050a45032e025823703fe003c008802d0196410c7f4809727820366008800f20860024403880311b248f40b9817704b20c4c7c1909c819708dc0078011019640a40ca9084819704340ff804b001e004434780cb1fae33d467b80970dde03c404c8803101a48cc91e845310a652d4385830f2032143c28c879d256a3e0c4868ff3077222ea065c02d042612dc06c92448193030c04f80af001200d4029800f002234dc7118e831c6e3834377820b019208dc73f868f0d6e0dbc1358279243639ba064c3ab0069030e01a80af04520e8c04f804b0022462c0c840a7812e52d44388847121e48cc078404b8012014c0078011211a36fc74390e92366025c0788803247a0f244cb8ccd1dba40bc4d391b48073003c0089085012e39fa01ac03b080202bc0048035001e004406180c9014e04cc0c68159021a012c01c832d209e025c0788803247a265c6668ff31eaa445201cc1590012003c0088ef91e1e065c04c822d0d820edc8358038809708840048133001e0044065832d1df2012c74440cb801e00448278eb100971bbc025896d0d79032601a80c301961a8406440cb8012014c00780111e6a42346df90e91d0e46cc0ae809701e2088440388030ffa48f41da8997199a3b748178f552369030e004803b00a6003c00880c31e6a349c8468dbf1a4643a474391af23660cb404b80f1044e445c40180cb1ea648f48178edd296a2594158918e81872e0c0078011014e04c40c6822302b20434061803908960c3c427920f01e206ea061c15902620024099818d0446003c00881b9065a3be47a980c31d1106e60ac8131001204cc0c68223001e00448278f5301863ac20acc053002205646a640c382620634111800902661a3c08680c2831b0044782832d213904ce00883b28187003c0088133065a3be40618f048267003c008904f213a030e37780c3031904c600881311e5d030e04b802d0156200c91e94b5055a201c3fe80090022141428b85150266030c3a441338012014c0088197048a16dc09940c3802207e444081cd06ca0d9c061815d026601dc25b930281873c947969303099e308201ac03b00a6003c00891551b2641746868d0f013e00248a786ef1caa025c01a90af018603c404c8803101a48cc91e845310a6265c1e48ccd296a401475f9153055a0ac43cd8f55225e07fc8a480830d1e43d4187870b07720eec95a863f0a1e29ca01ac0110012453c7ca86971d6e003c82e8e55012e014c6c980c902161a7410d8034832f3c147998eef032b1bbc078924728c90636aeb80f1812e03c20bbce3721c6431404b82c3296905ce02681df03ca0abc86f40d9847614141a180d90005059e706807d1cfd03ce6d5901d1cde465c0168997012e337a04fc4010077008c057803b1106027a01dc03b0046003c0088ef921da3c1201dc0f30eca00ea0acc0530022364c1968d848267004489d832d220504c60089149065a443a079c649026e4f8201dc00f0022423401d802281b34d7c0f24099812e00b466f82588097026402540c39caa364c08690ae8177014c00780111ade0a146de40a990ca220487540538176014c007801119b2336c7118e55018600fc6048e3701b639fc11180091d06032c706822b17c602a45aa40cb8d1e1bbc11182af0d6e05dc13c94b504aa13d40b3863f2705030e02980bb002239540078df906720cac7438ddf1c8604bc8ea92dd04fe008a057c00f002202ba05dc00f002202ec1d5802103da22aa05dc00f002208d4057c8ab0261006e007801a80a7014c007813100a6003c00888aa80a700fc0298be301b6002400891b300a600fc5f1801121d202bc01f80db00a61fd434681110176145c00880530b6e00fc5f1919881771bbc0b940af807e014c5f1800f00224232029c03f01b600246048069001e00440ff8235045602ec061908519f633f484490431fae1a3c35b811108ba0c3c428884f02f2236490786d30daa0df43c68787251e00040028053094a02bc45a85150a2e4eaa061c235017608ac0ff803f01b6002460480110196437c7f490e30d6e1bbc061868f01b21c2c47288e911d60f5c0bc92330da60df49478001244d036e47d809e8197032c15782770012025c11a80bb03fe302400880b901b646a43b786b71db205dc12b8ccd0cca46c4099850501e60cdc08e854f0b3212dc36a88db117e) (q (ReplayFast.packedGroup 6 0x2fec2cb84c122d9018e0318077072a1b5a041c00703fe08dc1149171201e018c5fd4079800e046485c804b01ea01e488f8237045245c4807807d22c6170c9224079800e073c0ff845f071a0e3c8be803922e2018c9644073800e45c403e87ed22c5019694e881680c7001c25b84c5093a458a030d16309c245e202bc007217203d40ff830f10a205e408c804b0b86268c8b180570e8e1cfc08e917122f2366c26282d080af001c72e916d024e144c11c8c99097e45c2025c00700960852029c0070709012e00381bd136e150c4ca80470d5a1fd432581832476012c042807b0bc607f2025c0070a0a03d44db8e5d019e557485c8003100e1ff46c38543008e1ab43fa81ff020e163c8b688171b364e5c01c868322e2403c2638bfa8077001c1058225201e2b648b84039800e07fc39d8237045a45e488f900f17aa0aec0268377170100d600380b500671f7c40b402d800e2722015c00708860e942264029800e3e640038357050e0a346f84023800e0fdc51d401b8fae082200ac007042900460038328801f001c066400b800e0f52004c17f000f006c003800900161a9c491800f002600443968015080220141e083a506b9005600d80070d4e0044009872d0012002c491800f08ce1a2c42d835c800f006c01480210056003c00980110172001c0b4855f179e31540168039007600543a486a10096332c1258181074a1db40218139006500560148007005a00e401d8021017200ac00987250e421ca40118015024e16546d8811f096a00d40ab85810e6628240c986090bd500d605c802b0052008400381690022157c5e780231b624b0c01c801b024e1cf433981cf006a172461f4023817200ac01480210e52001c016803900762f3c0b480110abe008c00d80130e4e1a6cb109287113e1ccc01a81cf1efe0bfa01dc169017200ac010801b00221aac9a98ed10eca271c3e480150aa61a6c3934039805a00a401080b90056001c0b480110abe31545e780230036003c009803f18121d443a487250e5204e401d80390d564d4c3b289212a6e00543b68727058a40cc74d80fb1c2500ee052928709b60474b104039803600a400380111812004c05c802b00422f3c01f81690abe1d24392813918aa227c3998035039e3dfc019402d8052006c0038c29005a010c0b480110abe035449d82072c42050a01ac0290042001c5e7801b074608dc0e7822e805b00ac01480b90042001c06a87270c962f3c26f83a50eda1c3417f4007817200a40108399005a1924014800725ca008400995db07b6575430c8418800f02e401580290042008c00880070ea21d242dd93250ac21c6439480350b2a0e6201ac035017200ec1a58038800f02e401580290042006c0088c090096014c2ed87c90e7a049c003872680a700b400d864900a6491401480110172012c66586a10dca07349d785bd1da205ec3e4953700f1014e00d86050dc62efa01dc02b01721f5430540398172278418f8b9f193e1bb4643402d8052006c01681cf0d5a1d94010800f040100b60148021006a00b43b280b90056006c0e2800f002600441f38039181200ec39e824b00961ec46658c931b4e12f40ed876d0c5a4bf489a404b8036004c2f78dd5274500ee010802b0172049c0844039805600a401081570eca02e4011801300221d443a485bb264a08bc39287290e661f1c22085a106c20d340418033017204f41228aaf07f217aa003c01b18121cf4395872901de001a01ac02b017225b413e4033801e400c85682af20b500b601580b900c500a600d800b001e07a200dc01b005a00a40088253080100b600782c70052119c00881fb00260512014c0290037002400d4029801e0b1c01a802d08021a8c0fd80330baa4b74770832b02f609cc015801301721d949a9841b23ca51042d98141027e031c674802904e2018402b86552bb64f249f38155261900d6007830a805b003c163802d006a003c2ea82c700221a8c07283cb00c900d600782c704e605bc0be86f70baa0fec01a8013002220148c380e107b207da01ac011100a3dfa019c00f058e00b621692dd061500ae057802d0042002c019802d0042003c008802b211900ce01980111d0d00ce057802d00160082016c00f002200cc061802d1d0e24cc0198011005a3a1c0078e2300a634dc01d841b1cde00c402580af007221ac00281ff1c6e00d472a815f08ba01cc58887ff04a20c12025c053002200b469b81171c6d00e6016803300223a1c20d8e6f01863a0c0078e230dde014c69b8137007602e4057886b0d5607fc71b80351caa057c22e806f16222c9c66e946f11aa3a141578b251c1a16cc95081be806b0044019802d1d0e014c69b821d0702059a016c0af006a030c01981370076014c007801107ce00b46b78dbf0176025c2aa841b1b0a36ac4968d7d0d2a0444445816301260eecb20402d8216027c0168033002221ac2db80a121d100b60ff809f006a030c01981370076003c00883e70096155420d802d2086427486681b5012e032c53d402d813e00cc01a81ff0096106c01680c3001e004401c804d014e41e428b86eb098a000c8428807043a1ff4a49905c8073027c019803503fe012c20d800f0022026404b8fd720f208b437584c50071026604f8033006a07fc025841b00761554061813700a6003c00883e701923f5c0798ff30132) (ReplayFast.packedGroup 6 0xe6c8928071147228d42518033006a4c9468c86cd092e28ba01ac007146203bc5168ecb080e45742208355202a0ae485f40338fba00ae766802a805f006c0d2801b0c8a2b3420889f5000e1f7420880030c8a2b3410f801b19ce5574019802f175500ce00384a30fba345c689955d217e0bec0178b7115864c9468c86cd092e2dfa017c0070fba42fc18081190c8a2b34aae80070065006e00380030c8a2b343ee841119ce02d4aae86530cd2173431f90bf005e02fc5cd8b970462006a019c9a315bd00be05a84112aba194c00182330de619a2001c411016a000c07f80b519ce10443228acd00061f74aae85cd005e2a445468563094600cc451925316b61c6457f8bf505e500ce69989c303d500be05a8ce70822191456680030fba55742e6802f157e2c8c58f8c9511421b644e19284805f02d467384110006555420887dd19ce02d43228acd000655742e68567033e2e5c036802f0c021f7405a93251a321b345bd92c512061e52017c0b5172e173457f85830037508c5ce400388221f5c0744001800e00bc00091790006104401987dd19ce1cac8be80ef003500ce003802f000610440009179006a339c39580328073104451f403381de2bfc763401b80363b1a001c007102e1f7c003800122f2205c00180330f82455a019c007089e42e2001c003005e0c62001c007217200cc0038003217200048bc80591ed21c046cd4033820a3b1a001c0071cba044c8b64001800e00cc000800322da00e400a8719005e1d2c3a68905045a366c4398e5d2a46043c8b14033800e00e480790b9006600ec6cd888700ae012c00180010e3200bc0278059800e041a027c09d05b225d448e84370961012e003900f0066000c8b680391d8e012c04a8e5c8077000c00080150e3224143a54033800e42e400185288003001c001916d1cba044c00380010066403a000c0071cba00e485c82bb0612214442788d9241e14940008b8e806742e40038033000600e400a8719005e041c16a803b057e455c030874a80774ee45214033800e3974001916d0072005438c802f1d8e025429f80fd009e403c0198d9b21720b040ce9067016500ce0de803f04560162001c007006a000c6cd90b9007200bc08b803b0066291c08a8a508067001c01c800300c6366c85c81170065018e0038d9b2172045c01780628077001c0018d9b2172045c017803b00c7447c0af806e8077001c0018d9b2172045c01a8039005e00ec523806f03421044514403b800e000c6cd90b9022e00e4019c015046e08a48b8900f0576255c03e83d722c6213402386ad10960c22001c00721720054017800308860084482917100663b1c230812d201d00ce0038015000600fc0de80550aee052c0194003800e041c00380150076403c001800700c500ee00a802f08c1000e003803b1cba42e40338837241e019476380fb012a000a032c0070076397403383d7109a42e415d911f00720194928915680cb001c85c802f00c9019e00390b905761ae488f8039005e0d14a4a91571d8e019616c82830222299a01dc00722f604d400a4003800e00540558003006e1414a3991628073001c85c80150076366c032911f044600e2032c007002a00ec6cd8063924245ea01dc0072172041c0ff801504420894105911f22e2403c35086c10a5e1e5c0e9800722ae07fc4af803b002a06f438c802100c6096c12f855900ca0d3c1ef4065a002227a031c0070a960acc97d819b06e500ee00381ff00c6366c85c803b020d018e00a802f03fe00fc9aa406185aa00bc245843d243d01660488a4c809f013c16789fa8097013c16789fc807330248b840318c7a2bca017c04b00620484018804b005e00e43cd80590e9500c6003803122c6012c6cd803901ea165c2ca8063102e45c439f84c50d2242e48bc822517e2525c47087ff0fbe0c3403b4031800e00c202cc007020e2b64090404b800e00bc02580390b2a01641d882148097001c025874b18120852025c007005e016401c94a105ae041a017c007005e458c018c0390b6e0852017c007201e00c40039171005e366c85c804b1d8e047472e81070116155c8b6404b800e083434886b701ea013c15c8d5d14d620f441f8811117e1b5425f916d0b2e28ec72e8067018900c60038215000e403c0178c091b35001615d946b061200144d98850805f001c017820b217100be0038039009600bc03084b70062458c92282148063001c07a807d098245c4031916c805f001c018802f00c90186003804d007203d403a8801117e01848b8807d17ee01968b185b71f39018600380f500ca001c39d9179025242e201cc0070072085202bc44f22ad00e600380f50072015c6cd807922e201841148073201d01e600380571b3600e40838e5d217207fc02580f50dc608b4922900f22c6018c8b681210982239c5fd917918621fe2031c0070b2e1d1c40b4061800e015c6cd8039020e42e402586cd048a018c76381210b2e165440b924503de0182031c8e7112a25cc3a5842f0b0a1a0a02bc0070072041c85c80f5045608e411a900f22e2015c92c8ec711ce04743a54057800e0a0a01cc007020e397485c80210072366c1158239046a403c8b8876f1d8e3a7414180568073001c0e781191cba42e40ff804b01ea01e4187885102f21ff4041911f00c645c4371822d00724914807881722c6)))) (q (q (ReplayFast.packedGroup 6 0x912030c06102b502e605c81a1035e103205cc70900fe2ce204fc7090489025e04c809f098a025a050c0750142131405c400789d2001c09d407f958606a40f6406f8b2a04ea01cc07f0275000e11f8039000601bc5e78115048501be001806f022a4e6a037c06f035e000c19d8a3d085e0642121c33b147908fe0018243047d094e303813a841f4a9c09d403984a600e403781a1041d094e0378ab3035e083a0f9c26304c207ca010c0f5004109463a588e700b1008601085cc849f0084284424d80420b9204dc0210135092e01082d28493008415a424580420de2121c021055508fe01082f2827b008409e423b80421d7a11bc0210ed908ce0108232846300842da422f8042369a116c021187d08a601093f0844f008457f422580420dfa111c021072d088601089a0843f008462a421d8042518210dc02117d1085601089e4842700845cc42118042329a107c021152d08360108b2284130084641420380422e6a100c021195507f60108c8483f7008459241f9804232b20fbc02117cd07be0108bea83db008459041eb80422ca20f4c021164d079e0108b0283cb008464441e38042318a0f0c0211901077e0108b1083b7008464341d580420eaa0e9c021174107460108b9e838700845ce41c180422e220dfc021157d06ee01084408373008465841b5804231ba0d9c02107490676325819d0c5a00d20cec19b0e2a14da0cdc0350c4618a431781970fda00ec0b78976832f1fb400a41018b3a040492141478226051a0cac4e90275064e43a801482b7051c3a28006827704ec0ad81971625056e0ad8193082206540d7819b16660304582419b979e064a0cbc15b036a064e0cb819302b5065e0ad819b1332056c0d28002827704ec0cb815b133210cc00181b30325065e0ad8197125e06720cbc1b902b604ec329955d16661f5c1c1413b82b606540dc813b032d06e6208815b037204ec59941b982b606d6208819c836706940adc02103660654650815b172e069c3d98a8c82b700840d9819502b62a340d68b1e82b700840d980531932056c23e85b482b72f3c01080531932276409a8c9d194231b43b981b3032a1f5498383a702b62c7a0d9c021163e06cc64c8411172e32844ce87d30c8a067c32f8597151906ce0108411172e2c7c1088978833b06bc0ca413b8276066e0d48194832f06a45d441958042327c0cb8195174d065e010818b197204ec64f4195867632e20c9cba90277064c09d8ba7035e2b020c9c13b03262f3c63981af1609064e1a181910182322c0d78b128323008421b83a5019904ee43d819108220e6c5d291f30fae06545be81930c7a10c406383f302760c4462e41958c7a1f5c3b98c488327171c5c54191a3e61f5c5978ac1107604dc5e486d9179e23f42e78b0480c31d043a180608177131405d418f814e145c03b40ab807e0052030c0ab00c21304031418d81fa002c01d4189801607620c2c02107da32120c1c85d031d06060108f7e811300840448bdd15a219145ec8acd13321f745ef83a91efe2f6c0478a450fae4a7a044c02117b206bc568405785220a6400a8009116e0222027c057009e00020bfc0210c1503ce8758437049203ca0bec6210c5e024205ac399004302d40104007800e079a06ec00701b905ee003820282f3001c0c44177800e209a0b9c0070545059e003824282c7001c18d415f800e0a820aec00705cd0466003811882b3001c6d94157800e0c520aac0070a91051e00393b2828b001c2804027800e009a0a0c0070f4904e60038942826b001c3644133800e2292098c007137504b600384e2808b001c0224129800e2692092c0070d69044e0038a3a821f001c3f24109800e353a083c007056d0416003812481ff001c9a540fd800e0b8207dc007128103ce003940a81e3001cab140e9800e54b2072c0070c69036e00395e281b3001c49a40d5800e535a067c0072a81033600384468197001ca2640c9800e1712063c007273d0316003927e8187001c70040bb800e396a05cc007201902ce0039166815f001c72b40ab800e45a2053c0071b29029600390b28143001c804409f800e459204cc0071b39025e0039172812b001c7cb4093800e354a048c0070309022e00390b68113001c85e4083800e448a03cc0071fb901de0038d3080eb001c6af4073800e38a2038c0071ae5019e00383e280cb001c6b44063800e45ba030c0071b4101261468291000100863ef80070092008202bc00700ae2c5c72c405785320752027d0d1051a39ca025c0071cb60a4429e403b800e09ea01ac007276d00ce0038ee680571be438b4003816a1f740018033284601bc20880e907361f5c015955d0c8a4aa420880e90fae4f3432980352b4e1d5c3aa86452cd900d6003918323320fac01a8b8c8067339c00187070c8a4aa403784112aba194c5478a97152228cc3348a8d0c02051c01940038c8a4aa403784112aba194c673800300762a3c54b8a91146619a45468601028e1eac019c03303d500eea11803a806b00d4542403b80de1044aae88df1446166c0018ce70c8a4aa403784112aba194c0388a3f147228d43eb864f094609341f5846f14623b344834035945603a2019c56309e6128c2cd863b090e0a7a017c0070111006e1ce836c8007104400d80e9000e006c3ee80031a2e344c3228acd0822339c05a802f00de) (q (ReplayFast.packedGroup 6 0x3c0de80b50056170c5d780090276011400b86490192242ca3f807b172601840028058802f2edc0e883f3090e1d94059400583a20eb40de83f301920734ade81d1001e07fc00b807b1b02049c05c801d00be1d1c00240778b2204ea03ac1a5033e08ca039c16301be0a3413a8e1a80e3003c019404b80e2012c1988e2c80e302bc04a82890149019e124821d168606840fc404980ce01c402480a480e3019c02482992191019e7168e6b051e02ba02bc19f0419012e14682931ed5008e0078022805f0024009800d179e1e140b480910c924fbc0d9802f005a471c4dc8686805f05a40a5800f012219245e78009002608dc0d995a5001a170c304876527de07fc23e87850c3a36c407a812d215a010c2c986870f7e17ac25a867904de416c72994772ba1008e019832f005d00760678c190e91003e007802300e200740d1807680471f4c4118078803b01e400e802304fa0742011c7d3028a1e8c0ba80d5086e1cb438988050152012c011822d00ce044c3d5807d202e3ffc22483870371012e011822d0fa6461c10f880503ba01f2011c00f003a1f4c402918700ce08540388145135203ca00ec18b016a1f4c402811308b6062c10a8023230e1eac02b8075009601cc27983f7121600742e18649026e04ec118889103f101f647981b480eb01d41004079801e044c1f681db0faa0792038c07103a501de0f487d503d5019e00787d30366044c40280670faa0fb40f240678fa606cc089880500cd01d63eb8cc68097163c0254057a30e1d8439493a70b0a184c05e80570e9a14442f2931d01c101ce11787d90fae3302038c7d503a1019e1f681da809700ac025803b002a0504674898a80cb07040d181da80b705bc0334057abce06ec3e7405582d2002401e80c4809b093440e953c8097066c0a0403f837a192c005815e8057163c015403781ba0412015c127037a00fc01a864d101606f401a864d18d1007e02d811500fd001e003800100f200ac01b813b003e012c089802f00ae1d1c05d80ae8097001c10c4037806e049c2ca80368057065c003c00702ae00ea00fc127006d001e0258037000e00ac2ca801f0b2e04ec0898033248a0182015c12111ce1d3a003c04b006e1d14003819b0055012e98d8037800600dc08b804d000500de083807100ee01e414482770002024c032832f003f14ac3a187450b0e55740a3813a800b007c3a280010e7e00540258005000600dc08b804d821601ca01bc00300e2044403b400581ea163c2ca92450276028404b804d00e201dc053818f006e0012026c04d00aa022c03e80a480ab0aec15285248097007c3a2801500021cfc0258055027601e426280750b1e015c92280ae80f301c4148807680eb000c3a280010096131408b819701490156000804b0d1e12dc2ca8003032e015435b86d511b623741eb88c3110a01d40db82f5021e4b4c052407580e2029c03b89f70131015603a8079021a030a00fc127003d00ae09082510d4a00aa00fc107000500360048013001a005c06493ee801b007c09e818d00460754004800d007a004c099808700aa4d5408e84cb01060234064934d019a12043b2868312c608ea043c1d5010e04f40118009001a00f404780130ee202d41258193024621ac2ca87ef12c5007e0c68009001a00f409980ff01b6192400c801f025604bc97a8c010b16471c06388f702460b6408d408780460754067808f002604f40bb90af1caa044400195a50c9204d407f83ed0451016e0ad8b38804f098c12f814c804705f4099802302d2271c004800d007a004c0c6820702060154342812f02e2009c04380fb0271008e04787d303aa0024006803d0026016c02a8577012219240c6810325ea162c01189870fea1d940b3405b8012003406881230b2a1f4c01e818d00b6076440587490e56042432492f480b7063406881230b2a0224004800d002600540ae86f90e261ce43e9803d0b161fbc02d87b681a3023c05a4089811e008a006c1d50019004605c801314be03aa006c00d017200240c680110105009e01383030029020e4ba80d88023063400680ff07a219243b2808303120042041c0ff0c961924006818d07a202e40478009026e020c07d8431189a1724116861b01122d540d4878b16a1020e09b80830b9210c46264083845a086c0fb81ef0f1610c4044400d827a003406680130192020c17f8003024e15840478009026e002c3b28d91215a3e4c10b821b03ee08b460a81ee81070bfc00180130192049c2b080cd011e002409b85770b2603143b2812f010643cc896817f018e0ebc0c2930703b5003617f80030172002400680191b62047c06880db01fa0974062411f8172017c1b4811f0006060417f411f8172017c1b480c7019a0064006808f00261f0c1118369030236248508ff70416093c11240eb90ba02d205cc11f029d023e0a580b90c8a004c004803d0aee015407593010b2e023a075c1230cb6181c04740b9829605b420880b9059a000c34d8ce701d505ae79f82d5029f1a6c00140b98026052c05c816b001a060c0a7862902de1914317800907c2000c01d81730d360b6426580150fa2176c3a2865a829b03d411080cd06d2089c111814c829f0024005886b0fea002c32286ad0c8205ea05cc16f02da0024098800b029e075c1368058813f02e404f415b938a084208ac653035e) (ReplayFast.packedGroup 6 0x18ec24380950b4d001e000819f0066000400187d3001e1914063800503da325445086d903d612eca1181fa8007000c0078ce70002015c0018005834a0002001c00f0822339c10187d71769000600087d3019a003a000c025000200bc0bf40018002000c00380330006004c0178001001a05f4099808100f201ec00f809f0aee0fd44e38067090e00c2001c033002600bc000800d001204dc0018069010201e403d85fd003e15dc04886490676019c25d931511661b6456487f711fa0e6c9908160800700041c78003003601bc2b08009026e0034017833b07e6018400a81c5000a0d041a4945880030004005803b0012003400c8011014e015432492f303661d940b388210102050a008c00b002a1c1c012800f005e0064014400b8002002c012802f0032008c000800b004a00bc00c83ed006600440d9823701d2007a011c033002201543248765036608dc729914d2272145c00f400b8066002c012800f005e006438385f7004600a601a879d07da00bc3da890d122a21b44668029037e079c0b28d4a805300cc0178947034615841098afd00c9008e0be800900b604bc0434001817a00940008033001e008c08240018066004c017800100de1d140068015015601ec00f94730aee012404884870c92019a000c033005e0034040807907ee027c0008741038e012c01989ac803300640be957a804b0284009800d0012052c001803f048d0066019802f004a006402887dd003d0066012800d002600bc01e8059002a02d408c80190142013c01a40258efe004c0178029001a00f402c8015016a046400c80a500de0284007803515fa231495e8025017202dc5ad809a804b002403d8235045615dc0124019800602b40268235013a017400c403d82fa0024006877f00261c3c389933f00be000c01f80ad007a15dc04682350456009601280c4805300bc02887dd006a00a4384807280531d14032856f00510146019877f00260334038894b001e014435381c880e70fdc000406580ca003201ac03503a100663bf801880bf02ec047404f806607b40d18212800f0fc400340358066003c10880bf037100a60198073005217dc027403380be00cc0ce81f4802f00d400b40198032005a02dc05b002d024e0c88016811f024c00b408d875a04a2045c125002d00b60168016810f036c00b4085a3fa005a041c0e3002d01761d68d80806f1e8c00b4035a38e3b5402e80b2806700cc013871501e100ce019801500b2192c01a862d02da05bc0588908806755743a2800f006e00ca02fc03502da192c07f81550261012e014804b097e032a013c02700ee006a029c1ab117100e640f8016803700e400d40478c92056201cc027010e009c041805300721d140428011011600ec04e80b300be011a045c00f07fd00e6013808501060044045803905aa011a01cc011004e014c007808300720052045c011007501fe56481a503d1014e013806e808f090400640398e8a0ffa013c01b0d4a14ac2918179011d006e00880148033039413080990862006a008c0110e1e009c61086ad008e148c02285b7020206f4064803900a602e2008c5b70022016403f81bd008e1ab4250802718420064291808d01ae00ac02f807d00de022a046c07f0171006600c813f07f9004603f802718421ab40238523008a16dc0468019005601f40448077010e002406280b902d20042046c027184206f4064407f804e308435680470a4616dc0de80390191014e2c0928a807f01ec0014027807e0024979807f0d5a011c046803f0032009c38a8059020624ecaae80c500a636a40548011802202ba013c5b10e2a16dc02c893b007e006402386ad037a036c06280b900a6081403d822b014607c40138580818710dc00b40bb8862005a02ac0ff002d010e106819f040500760b48199003a02ec8df815102a604ac06b80e700aa010c00681b32b8502ee05d801d8076010c8df812b003902ee8df815102a604ac0179453013a035c02a80b3008605ac00681b3047902d60e78014814f096c00b4097885e005a045c089032a09040228c2080cb01e4001404d853a08e43a54017811601940268065002e19143ee81ab0142197a045c0650176005a032c1e5012e01943e9800f1546070404580cc812f079400b81e302921dcc06180b50c8a029c3e980c72aba339c0f08209012e508c0fe40a7818602d400b81e503c60e243b98411038202fc0f0819f014e00249068137276a07f2067c6450fba031a061c017035a030a066c0a12cd5031e03b820e817706ac017406580ca194c208955d038202fc0f04065802e02d40d680648117067c00b40418082022a00bc1df017602d42088016817706c405d40c3805e068c0e0406583be00bc03240bd87ee001a05dc02f103902d60ed80b503562c6a05ac02f172654f40ed40b381ea03b2057c0f501dd000e0938002815b048c001406f80de000a03cc079000502a62c78002814f163400140a58b0a000a050c59700050206040800280f701ec001402f805e000a04cc3d103e5025e2438186812b17c407b40318be600c2049c2a90159009601282e8811f12dc24c408d896e127a045c4b709350226276813a810f15f409d408589ae04ea041c4d9027501fe247813a80fb1b8c09d4079810a04ea022c605027500ae256813a803b05a406240178a9a077a002c1d107e6))) (q (ReplayFast.packedGroup 4 0x15cc31b8009000607ac2fc8657118e35d43bb8bcd0106001a007c00f0017002c5e780088017002400580c3000a2d1c58680c103d1002e0028b47161a1dcc6ad81e900120074005836b25b22d0a005c00503d2024c004c001000a01fc000800f034e06fa002c033000600043298411000a002c0048233019e1f742b5806300220fac042401180160004001800508220024067856b0fba339c05780d31dad002601980010822194c0018075082200340e986011526002c20882530c060022005c033000a104467380030002002c0088bab019e15c403687dd0cb236d45d880410f310046008800b80661044673865300062b1400a8b34800b10446738653000600140058013158a005605f8b40801700cc002800b0822339c00081a517550016019800b08220004029800500ee1044000801315961f7407c8b72802700040d5800a800b0014005c03308220004010841119ce0004021800100ee004c64a8411037e17fc3ee800a802700cc20886530006004c00882328027228c44980770946104400081bf0a4e1f74a1181c28023067c000400f83620002003c00100721ca401680c3006e022c00b40038006001c007841100221f5c5654011800600360d580008007001c00187d3001e19140638411037e17fc005d423001300cc10980010386) (q (ReplayFast.packedGroup 2 0x14005800d03f2001c2e380970012001401a400d801200140058215000e0004324800d00d201b403580450436486403e80bd004e022401580c8801b0024002800b000e000c0068137037200d400e8295087a06d2006c6490012001400593130069002e00081ad000d002600680078066003c005800103da) (ReplayFast.packedGroup 1 0x1000e06b40048005000607e40238034800716943b2800700120014005800d03f217d400181cb0db223f400781b52ade06e2007c0030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37114 : (runProg 6 (evenMask 217) (s37114,get4 s37114 0) p37114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6621 := (m.poolC false [30, 57] [40] 0 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6711 := (m.poolC false [57, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h58 h62 h70 h76 h78 h88 h90 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,Z7528,(R u1 Z3 1)⟩,⟨Z990,(R Z4664 u124 124),Z990,Z990⟩,⟨(R (R Z1567 u90 90) u126 126),Z5426,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u43 Z2252 43),(R Z6950 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z179,Z3620,Z7624,Z179⟩,⟨Z1103,Z4849,Z1103,Z1103⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5709,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7032 u58 58) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z359,Z3861,Z7713,Z359⟩,⟨Z1215,(R Z4991 u76 76),Z1215,Z1215⟩,⟨(R u109 Z1936 109),(R (R Z6486 u58 58) u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2725 113),(R Z7234 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4242 u124 124),Z7795,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1419,Z5251,Z1419,Z1419⟩,⟨(R u120 Z2083 120),Z6833,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u107 Z3045 107),Z7441,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,Z7554,(R u65 Z29 65)⟩,⟨Z1006,(R Z4744 u76 76),Z1006,Z1006⟩,⟨(R u127 Z1602 127),Z5464,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2316 109),(R (R Z6969 u58 58) u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3682,(R Z7644 u88 88),(R u65 Z237 65)⟩,⟨Z1139,Z4876,Z1139,Z1139⟩,⟨Z1782,(R Z5758 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2552 113),Z7103,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3984,Z7738,(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1302 u90 90),(R Z5013 u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1969,(R Z6694 u58 58),Z1969,Z1969⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7270 u58 58),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u16 Z783 16),Z4340,Z7839,(R u16 Z783 16)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5274 u124 124),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6855,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7459 u58 58),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R (R Z7576 u58 58) u88 88),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z4784,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1619,Z5494,Z1619,Z1619⟩,⟨(R u109 Z2356 109),(R (R Z6990 u58 58) u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z318,Z3739,(R Z7663 u88 88),Z318⟩,⟨Z1158,(R Z4928 u76 76),Z1158,Z1158⟩,⟨Z1850,(R Z5829 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z7138,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4068 u76 76),(R Z7757 u58 58),(R u78 Z503 78)⟩,⟨(R (R u26 Z1333 26) u58 58),(R (R Z5039 u76 76) u124 124),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨Z2017,Z6739,Z2017,Z2017⟩,⟨(R u120 Z2877 120),Z7405,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4502 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1493,Z5316,Z1493,Z1493⟩,⟨Z2206,(R Z6887 u70 70),Z2206,Z2206⟩,⟨(R u127 Z3246 127),Z7487,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,Z7598,(R u65 Z127 65)⟩,⟨Z1076,Z4806,Z1076,Z1076⟩,⟨(R u16 Z1644 16),(R Z5578 u124 124),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7007 u58 58) u70 70),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z343,Z3799,(R (R Z7683 u58 58) u88 88),Z343⟩,⟨Z1192,(R Z4954 u76 76),Z1192,Z1192⟩,⟨Z1882,Z6134,Z1882,Z1882⟩,⟨(R u120 Z2667 120),(R Z7190 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z589,(R (R Z4110 u76 76) u124 124),Z7777,Z589⟩,⟨Z1398,Z5215,Z1398,Z1398⟩,⟨Z2049,Z6800,Z2049,Z2049⟩,⟨(R (R Z2993 u124 124) u126 126),Z7422,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z958,Z4564,Z958,Z958⟩,⟨Z1516,Z5363,Z1516,Z1516⟩,⟨(R u107 Z2233 107),(R Z6932 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 Z3300 127),(R Z7506 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3376,Z7532,(R u1 Z14 1)⟩,⟨Z994,(R Z4684 u124 124),Z994,Z994⟩,⟨Z1575,Z5445,Z1575,Z1575⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6956 u70 70),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩⟩,⟨⟨(R Z189 u76 76),Z3639,Z7629,(R Z189 u76 76)⟩,⟨Z1107,Z4854,Z1107,Z1107⟩,⟨Z1754,(R Z5714 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2520 113),Z7052,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z363,Z3866,Z7722,Z363⟩,⟨(R Z1224 u56 56),(R Z4995 u76 76),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1946,(R Z6561 u58 58),Z1946,Z1946⟩,⟨(R u62 Z2754 62),Z7242,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4288,(R Z7813 u58 58),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1423,Z5258,Z1423,Z1423⟩,⟨Z2088,Z6840,Z2088,Z2088⟩,⟨Z3070,Z7445,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,Z7560,(R u65 Z34 65)⟩,⟨Z1017,Z4768,Z1017,Z1017⟩,⟨Z1606,Z5468,Z1606,Z1606⟩,⟨(R u109 Z2324 109),(R (R Z6973 u70 70) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z263,Z3707,(R Z7648 u88 88),Z263⟩,⟨(R (R Z1145 u70 70) u88 88),Z4883,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u107 Z1815 107),(R Z5765 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R Z7112 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4010,Z7742,(R u1 Z414 1)⟩,⟨(R u26 Z1308 26),(R (R Z5018 u76 76) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z1980,(R Z6713 u70 70),Z1980,Z1980⟩,⟨(R u127 (R u120 Z2821 120) 127),Z7280,(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4360 u124 124),Z7845,(R u16 Z787 16)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5282 u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2177,(R Z6867 u58 58),Z2177,Z2177⟩,⟨(R u62 Z3162 62),Z7468,(R u62 Z3162 62),(R u62 Z3162 62)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z7583,Z88⟩,⟨Z1042,Z4790,Z1042,Z1042⟩,⟨Z1629,Z5522,Z1629,Z1629⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6994 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z328,Z3760,(R Z7669 u88 88),Z328⟩,⟨Z1163,(R Z4932 u76 76),Z1163,Z1163⟩,⟨Z1858,(R Z5854 u124 124),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z7142,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4080 u76 76),Z7762,(R u43 Z522 43)⟩,⟨Z1381,Z5193,Z1381,Z1381⟩,⟨Z2022,Z6747,Z2022,Z2022⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7409 u58 58),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u26 Z898 26),Z4520,(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1498,Z5320,Z1498,Z1498⟩,⟨(R u43 Z2216 43),(R Z6893 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7491,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z7602,Z141⟩,⟨Z1090,Z4817,Z1090,Z1090⟩,⟨Z1655,Z5658,Z1655,Z1655⟩,⟨(R u49 Z2495 49),(R Z7017 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z347,Z3813,(R (R Z7687 u58 58) u88 88),Z347⟩,⟨(R Z1196 u88 88),(R Z4958 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1886,(R Z6227 u58 58),Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R Z7200 u58 58),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4196,Z7781,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1407,Z5223,Z1407,Z1407⟩,⟨Z2054,Z6809,Z2054,Z2054⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7426 u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z969,(R Z4578 u124 124),Z969,Z969⟩,⟨(R u26 Z1520 26),Z5377,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2240 107),(R Z6936 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3319,(R Z7511 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,Z7536,(R u65 Z21 65)⟩,⟨Z998,(R Z4735 u76 76),Z998,Z998⟩,⟨Z1583,Z5449,Z1583,Z1583⟩,⟨(R u45 Z2301 45),(R Z6960 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z193 u76 76),Z3653,(R Z7634 u88 88),(R Z193 u76 76)⟩,⟨Z1111,Z4861,Z1111,Z1111⟩,⟨Z1771,Z5733,Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z7074,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3875,(R Z7728 u58 58),(R u16 Z367 16)⟩,⟨Z1254,(R Z5002 u76 76),Z1254,Z1254⟩,⟨Z1955,Z6582,Z1955,Z1955⟩,⟨(R u120 Z2772 120),Z7249,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z764,Z4314,(R Z7821 u58 58),Z764⟩,⟨(R u26 Z1427 26),Z5262,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u120 Z2092 120),(R Z6846 u58 58),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z3074 u58 58),Z7450,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R Z7567 u88 88),(R u1 Z39 1)⟩,⟨Z1024,Z4773,Z1024,Z1024⟩,⟨(R u127 Z1611 127),Z5475,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z6977 u70 70) u88 88),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R Z271 u14 14),Z3713,(R Z7652 u88 88),(R Z271 u14 14)⟩,⟨Z1150,(R Z4891 u124 124),Z1150,Z1150⟩,⟨(R u107 Z1828 107),(R Z5780 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,Z7127,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),Z4032,Z7748,(R u65 Z446 65)⟩,⟨(R u26 Z1313 26),(R Z5024 u76 76),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z1990,(R Z6722 u70 70),Z1990,Z1990⟩,⟨(R u127 Z2831 127),(R Z7288 u58 58),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u16 Z797 16),Z4474,Z7850,(R u16 Z797 16)⟩,⟨Z1471,Z5292,Z1471,Z1471⟩,⟨Z2196,Z6871,Z2196,Z2196⟩,⟨(R u62 (R Z3180 u58 58) 62),Z7478,(R u62 (R Z3180 u58 58) 62),(R u62 (R Z3180 u58 58) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,Z7588,(R u1 Z101 1)⟩,⟨Z1056,Z4794,Z1056,Z1056⟩,⟨Z1634,Z5544,Z1634,Z1634⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6998 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z332,Z3764,(R Z7674 u88 88),Z332⟩,⟨Z1173,(R Z4940 u76 76),Z1173,Z1173⟩,⟨Z1866,(R Z6042 u70 70),Z1866,Z1866⟩,⟨(R Z2649 u56 56),Z7148,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4090 u76 76),(R Z7766 u58 58),(R u107 Z556 107)⟩,⟨Z1389,Z5202,Z1389,Z1389⟩,⟨Z2035,(R Z6781 u88 88),Z2035,Z2035⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7413,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z925,Z4534,Z925,Z925⟩,⟨Z1503,Z5330,Z1503,Z1503⟩,⟨(R u43 Z2223 43),(R Z6900 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7496,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z161,Z3593,(R Z7610 u58 58),Z161⟩,⟨Z1095,(R Z4823 u124 124),Z1095,Z1095⟩,⟨(R Z1673 u88 88),(R Z5669 u124 124),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2507 113),(R Z7022 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z351,Z3820,Z7694,Z351⟩,⟨Z1202,(R (R Z4963 u76 76) u124 124),Z1202,Z1202⟩,⟨Z1890,Z6366,Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z7215 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 Z657 109),Z4214,Z7787,(R u109 Z657 109)⟩,⟨Z1411,Z5227,Z1411,Z1411⟩,⟨Z2062,(R Z6819 u88 88),Z2062,Z2062⟩,⟨(R u43 Z3007 43),(R Z7430 u88 88),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z980,Z4604,Z980,Z980⟩,⟨(R u26 Z1530 26),Z5385,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2244 43),(R Z6940 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3325,(R Z7520 u58 58),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7545,(R u65 Z25 65)⟩,⟨Z1002,(R Z4740 u76 76),Z1002,Z1002⟩,⟨(R Z1596 u63 63),Z5456,(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨(R u45 Z2309 45),(R Z6964 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3672,(R Z7639 u88 88),(R u1 Z206 1)⟩,⟨Z1115,Z4868,Z1115,Z1115⟩,⟨Z1778,Z5753,Z1778,Z1778⟩,⟨(R u49 Z2532 49),Z7086,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z372,Z3881,Z7733,Z372⟩,⟨Z1280,(R Z5006 u76 76),Z1280,Z1280⟩,⟨Z1963,(R Z6621 u58 58),Z1963,Z1963⟩,⟨Z2787,Z7256,Z2787,Z2787⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4330,(R Z7832 u58 58),(R (R Z774 u80 80) u111 111)⟩,⟨Z1431,Z5269,Z1431,Z1431⟩,⟨Z2097,Z6851,Z2097,Z2097⟩,⟨(R Z3078 u58 58),Z7455,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R Z7571 u88 88),(R u1 Z43 1)⟩,⟨Z1031,Z4777,Z1031,Z1031⟩,⟨Z1615,Z5483,Z1615,Z1615⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6983 u70 70),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z308,Z3721,(R Z7656 u88 88),Z308⟩,⟨Z1154,(R Z4923 u76 76),Z1154,Z1154⟩,⟨Z1840,(R Z5808 u124 124),Z1840,Z1840⟩,⟨(R u49 Z2588 49),Z7132,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4060 u76 76),(R Z7752 u58 58),(R u26 Z469 26)⟩,⟨(R u26 Z1321 26),(R Z5031 u76 76),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z1994 u70 70),Z6731,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2869 120),(R Z7399 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4488,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1483,(R Z5300 u124 124),Z1483,Z1483⟩,⟨Z2201,Z6877,Z2201,Z2201⟩,⟨(R u62 (R Z3184 u58 58) 62),Z7482,(R u62 (R Z3184 u58 58) 62),(R u62 (R Z3184 u58 58) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,Z7593,(R u65 Z117 65)⟩,⟨Z1067,Z4802,Z1067,Z1067⟩,⟨Z1640,Z5567,Z1640,Z1640⟩,⟨(R Z2482 u111 111),(R Z7003 u70 70),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z336,Z3774,(R Z7678 u88 88),Z336⟩,⟨Z1188,(R Z4946 u76 76),Z1188,Z1188⟩,⟨Z1876,(R Z6097 u70 70),Z1876,Z1876⟩,⟨(R Z2654 u56 56),Z7169,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4100 u76 76),Z7773,(R u16 Z576 16)⟩,⟨Z1393,Z5211,Z1393,Z1393⟩,⟨(R Z2044 u111 111),Z6792,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2928 113),Z7418,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z933 u90 90),Z4554,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1510,Z5353,Z1510,Z1510⟩,⟨(R u107 Z2228 107),(R Z6911 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3280 62),(R Z7501 u88 88),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨Z167,Z3613,Z7617,Z167⟩,⟨Z1099,Z4841,Z1099,Z1099⟩,⟨(R (R Z1677 u80 80) u88 88),Z5688,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R Z7027 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3854,(R Z7703 u58 58),(R u16 Z355 16)⟩,⟨Z1207,(R Z4972 u76 76),Z1207,Z1207⟩,⟨(R u109 Z1924 109),(R Z6442 u58 58),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),Z7226,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4228,Z7791,(R u109 Z664 109)⟩,⟨(R u26 Z1415 26),Z5247,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u120 Z2078 120),(R Z6825 u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7435,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z985,Z4632,Z985,Z985⟩,⟨Z1547,Z5422,Z1547,Z1547⟩,⟨(R u43 Z2248 43),(R Z6945 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3351,Z7524,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R Z7529 u58 58),(R u1 Z4 1)⟩,⟨Z991,Z4674,Z991,Z991⟩,⟨Z1572,(R Z5428 u124 124),Z1572,Z1572⟩,⟨(R u107 Z2269 107),(R Z6952 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z180,Z3632,(R Z7625 u58 58),Z180⟩,⟨Z1104,Z4850,Z1104,Z1104⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5710,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7033 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z360,Z3862,Z7717,Z360⟩,⟨Z1218,(R Z4992 u76 76),Z1218,Z1218⟩,⟨Z1939,(R Z6526 u58 58),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R (R Z7236 u58 58) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4244 u124 124),(R Z7796 u58 58),(R (R u78 Z720 78) u80 80)⟩,⟨Z1420,Z5252,Z1420,Z1420⟩,⟨Z2084,(R Z6837 u58 58),Z2084,Z2084⟩,⟨Z3057,(R Z7442 u58 58),Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z7556,(R u65 Z30 65)⟩,⟨Z1007,(R Z4745 u76 76),Z1007,Z1007⟩,⟨Z1603,Z5465,Z1603,Z1603⟩,⟨(R u109 Z2317 109),(R Z6970 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R Z7645 u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4877,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u43 Z1789 43),Z5761,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R Z7108 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3996,(R Z7739 u58 58),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1304 u90 90),(R Z5014 u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1970,(R Z6709 u58 58),Z1970,Z1970⟩,⟨(R u120 Z2816 120),Z7271,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 Z784 16),Z4350,(R Z7840 u58 58),(R u16 Z784 16)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5278,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6857,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7460,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R Z7577 u88 88),(R u65 Z69 65)⟩,⟨Z1039,Z4785,Z1039,Z1039⟩,⟨Z1625,(R Z5496 u124 124),Z1625,Z1625⟩,⟨(R u109 Z2357 109),(R Z6991 u70 70),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z320,Z3756,(R (R Z7665 u58 58) u88 88),Z320⟩,⟨Z1159,(R Z4929 u76 76),Z1159,Z1159⟩,⟨Z1852,Z5838,Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z7139,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4074 u76 76),Z7758,(R (R Z509 u76 76) u90 90)⟩,⟨Z1360,(R Z5042 u76 76),Z1360,Z1360⟩,⟨Z2018,Z6740,Z2018,Z2018⟩,⟨(R u120 Z2878 120),Z7406,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4504 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1494,Z5317,Z1494,Z1494⟩,⟨(R u43 Z2211 43),(R (R Z6889 u70 70) u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u127 Z3250 127),(R Z7488 u58 58),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3570,Z7599,(R u65 Z128 65)⟩,⟨Z1077,Z4808,Z1077,Z1077⟩,⟨(R u16 Z1645 16),Z5653,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2490 49),(R Z7008 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z344,Z3800,(R Z7684 u88 88),Z344⟩,⟨Z1193,(R Z4955 u76 76),Z1193,Z1193⟩,⟨Z1883,(R Z6161 u58 58),Z1883,Z1883⟩,⟨(R u120 Z2673 120),Z7194,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z618,(R (R Z4111 u76 76) u124 124),Z7778,Z618⟩,⟨Z1399,Z5216,Z1399,Z1399⟩,⟨Z2050,Z6801,Z2050,Z2050⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7423 u88 88),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z959,Z4568,Z959,Z959⟩,⟨Z1517,Z5368,Z1517,Z1517⟩,⟨(R u107 Z2234 107),(R Z6933 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u120 Z3310 120),(R Z7507 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z7533,(R u1 Z18 1)⟩,⟨Z995,(R Z4698 u124 124),Z995,Z995⟩,⟨Z1577,Z5446,Z1577,Z1577⟩,⟨(R u45 Z2297 45),(R (R Z6957 u58 58) u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z190,Z3641,(R Z7630 u58 58),Z190⟩,⟨Z1108,(R Z4856 u124 124),Z1108,Z1108⟩,⟨Z1755,Z5720,Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z7068,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3868,Z7724,(R u16 Z364 16)⟩,⟨(R Z1225 u56 56),(R Z4996 u76 76),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1947,(R Z6562 u58 58),Z1947,Z1947⟩,⟨(R Z2757 u56 56),Z7244,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z724,Z4294,Z7814,Z724⟩,⟨(R u26 Z1424 26),Z5259,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u120 Z2089 120),Z6841,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z3071,Z7447,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7563,Z35⟩,⟨Z1018,Z4769,Z1018,Z1018⟩,⟨(R u127 Z1607 127),(R Z5470 u124 124),(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u109 Z2325 109),(R (R Z6974 u70 70) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3708,(R Z7649 u88 88),(R Z268 u14 14)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4884,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u107 Z1818 107),Z5769,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R Z7114 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4012,Z7744,(R u65 Z434 65)⟩,⟨(R u26 Z1309 26),(R Z5021 u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z1981,(R Z6718 u70 70),Z1981,Z1981⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7281 u58 58),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R u16 Z794 16),Z4384,(R Z7846 u58 58),(R u16 Z794 16)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5285,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R Z2178 u58 58),Z6868,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u62 Z3173 62),Z7474,(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,Z7584,(R u1 Z89 1)⟩,⟨Z1044,Z4791,Z1044,Z1044⟩,⟨Z1630,Z5527,Z1630,Z1630⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6995 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z329,Z3761,(R (R Z7671 u58 58) u88 88),Z329⟩,⟨Z1164,(R (R Z4934 u76 76) u124 124),Z1164,Z1164⟩,⟨Z1859,Z6006,Z1859,Z1859⟩,⟨Z2626,Z7144,Z2626,Z2626⟩⟩,⟨⟨(R u43 Z531 43),(R Z4082 u76 76),Z7763,(R u43 Z531 43)⟩,⟨Z1383,Z5197,Z1383,Z1383⟩,⟨Z2026,Z6758,Z2026,Z2026⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7410,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z906,Z4524,Z906,Z906⟩,⟨Z1499,Z5321,Z1499,Z1499⟩,⟨(R u43 Z2217 43),(R Z6895 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7492,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3578,(R Z7603 u58 58),Z158⟩,⟨Z1091,Z4818,Z1091,Z1091⟩,⟨Z1658,(R Z5660 u124 124),Z1658,Z1658⟩,⟨(R u49 Z2500 49),(R Z7018 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z348,Z3816,Z7689,Z348⟩,⟨(R Z1197 u88 88),(R Z4959 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1887,(R Z6302 u88 88),Z1887,Z1887⟩,⟨(R u49 Z2686 49),Z7201,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4206,Z7782,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1408,Z5224,Z1408,Z1408⟩,⟨Z2056,Z6812,Z2056,Z2056⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7427 u88 88),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z970,(R Z4580 u124 124),Z970,Z970⟩,⟨(R u62 Z1523 62),(R Z5379 u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6937 u70 70),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3320,Z7512,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R Z7537 u58 58),(R u65 Z22 65)⟩,⟨Z999,(R Z4736 u76 76),Z999,Z999⟩,⟨Z1584,(R Z5451 u124 124),Z1584,Z1584⟩,⟨(R u45 Z2306 45),(R Z6961 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z194,Z3654,(R Z7635 u88 88),Z194⟩,⟨Z1112,Z4862,Z1112,Z1112⟩,⟨Z1772,Z5738,Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R Z7080 u58 58),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3876,Z7729,(R u16 Z368 16)⟩,⟨(R u26 Z1255 26),(R Z5003 u76 76),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1956,Z6597,Z1956,Z1956⟩,⟨(R u120 Z2773 120),Z7251,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z767,Z4316,Z7822,Z767⟩,⟨(R u26 Z1428 26),Z5263,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2093,Z6847,Z2093,Z2093⟩,⟨(R Z3075 u58 58),(R Z7451 u58 58),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7568 u88 88),(R u1 Z40 1)⟩,⟨Z1025,Z4774,Z1025,Z1025⟩,⟨Z1612,Z5476,Z1612,Z1612⟩,⟨Z2329,(R (R Z6978 u70 70) u88 88),Z2329,Z2329⟩⟩,⟨⟨(R Z272 u14 14),Z3715,(R Z7653 u88 88),(R Z272 u14 14)⟩,⟨Z1151,(R Z4895 u124 124),Z1151,Z1151⟩,⟨(R u107 Z1830 107),Z5791,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),Z7128,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4040 u124 124),Z7749,(R u65 Z449 65)⟩,⟨(R u26 Z1315 26),(R (R Z5026 u76 76) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z1991 u70 70),(R Z6725 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u127 Z2833 127),Z7289,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4476,(R Z7851 u58 58),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1472,Z5293,Z1472,Z1472⟩,⟨Z2197,(R Z6872 u58 58),Z2197,Z2197⟩,⟨(R u62 (R Z3181 u58 58) 62),Z7479,(R u62 (R Z3181 u58 58) 62),(R u62 (R Z3181 u58 58) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3550,Z7590,(R u1 Z102 1)⟩,⟨Z1063,(R Z4796 u124 124),Z1063,Z1063⟩,⟨Z1636,Z5546,Z1636,Z1636⟩,⟨Z2435,(R (R Z6999 u58 58) u70 70),Z2435,Z2435⟩⟩,⟨⟨Z333,Z3765,(R Z7675 u88 88),Z333⟩,⟨Z1185,(R Z4942 u76 76),Z1185,Z1185⟩,⟨Z1867,(R (R Z6054 u70 70) u88 88),Z1867,Z1867⟩,⟨(R Z2650 u56 56),(R Z7150 u58 58),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4092 u76 76),Z7767,(R u107 Z557 107)⟩,⟨Z1390,Z5203,Z1390,Z1390⟩,⟨Z2038,Z6784,Z2038,Z2038⟩,⟨Z2893,Z7414,Z2893,Z2893⟩⟩,⟨⟨(R Z930 u90 90),Z4536,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1506,Z5331,Z1506,Z1506⟩,⟨(R u43 Z2224 43),(R Z6902 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3264,Z7497,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z162,Z3595,Z7611,Z162⟩,⟨Z1096,Z4838,Z1096,Z1096⟩,⟨(R Z1674 u80 80),Z5675,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2508 113),(R Z7023 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z352,Z3823,(R Z7695 u58 58),Z352⟩,⟨Z1203,(R Z4969 u76 76),Z1203,Z1203⟩,⟨(R u45 Z1892 45),(R Z6394 u58 58),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),Z7221,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4216,Z7788,(R u109 Z659 109)⟩,⟨Z1412,Z5229,Z1412,Z1412⟩,⟨Z2064,(R Z6820 u88 88),Z2064,Z2064⟩,⟨(R u43 Z3009 43),(R Z7431 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z982,(R Z4612 u124 124),Z982,Z982⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5392,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u43 Z2245 43),(R Z6941 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3326,Z7521,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,Z7547,(R u65 Z26 65)⟩,⟨Z1003,(R Z4741 u76 76),Z1003,Z1003⟩,⟨(R Z1597 u63 63),Z5458,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u45 Z2312 45),(R Z6965 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3675,(R (R Z7641 u58 58) u88 88),(R u1 Z207 1)⟩,⟨Z1126,Z4869,Z1126,Z1126⟩,⟨Z1779,Z5754,Z1779,Z1779⟩,⟨(R u113 Z2549 113),Z7097,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z373 16),(R Z3974 u76 76),Z7734,(R u16 Z373 16)⟩,⟨Z1292,(R Z5007 u76 76),Z1292,Z1292⟩,⟨Z1964,(R Z6622 u58 58),Z1964,Z1964⟩,⟨(R (R Z2809 u56 56) u63 63),Z7259,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4332,Z7834,(R (R Z775 u80 80) u111 111)⟩,⟨Z1432,Z5270,Z1432,Z1432⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6852,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3105,Z7456,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,(R Z7572 u88 88),(R u1 Z45 1)⟩,⟨Z1035,Z4778,Z1035,Z1035⟩,⟨(R u127 Z1616 127),(R Z5485 u124 124),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u45 Z2334 45),(R Z6986 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z309,Z3722,(R Z7657 u88 88),Z309⟩,⟨Z1155,(R Z4925 u76 76),Z1155,Z1155⟩,⟨Z1841,Z5818,Z1841,Z1841⟩,⟨(R u113 Z2602 113),Z7133,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4062 u76 76),Z7753,(R u26 Z475 26)⟩,⟨(R u26 Z1324 26),(R (R Z5033 u76 76) u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z1995 u70 70),Z6733,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2871 120),Z7401,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1484,(R Z5304 u124 124),Z1484,Z1484⟩,⟨Z2202,(R Z6879 u58 58),Z2202,Z2202⟩,⟨(R u127 Z3239 127),(R Z7484 u58 58),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,(R Z7595 u58 58),(R u65 Z118 65)⟩,⟨Z1070,Z4803,Z1070,Z1070⟩,⟨(R u16 Z1641 16),(R Z5569 u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7004 u70 70),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z340,Z3793,(R Z7679 u88 88),Z340⟩,⟨Z1189,(R Z4947 u76 76),Z1189,Z1189⟩,⟨Z1877,(R Z6099 u70 70),Z1877,Z1877⟩,⟨(R u120 Z2660 120),(R Z7170 u58 58),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4102 u76 76),(R Z7774 u58 58),(R u16 Z577 16)⟩,⟨Z1394,Z5212,Z1394,Z1394⟩,⟨(R Z2046 u111 111),(R Z6794 u88 88),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u113 Z2934 113),Z7419,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z934 u90 90),Z4556,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1513,Z5354,Z1513,Z1513⟩,⟨(R u107 Z2229 107),(R Z6913 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3283,(R Z7502 u88 88),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z173,Z3615,Z7618,Z173⟩,⟨Z1100,Z4843,Z1100,Z1100⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5693,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),(R Z7028 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z356,Z3858,Z7704,Z356⟩,⟨Z1209,(R Z4973 u76 76),Z1209,Z1209⟩,⟨(R u109 Z1925 109),Z6445,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R Z7227 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z703 78),Z4232,(R Z7792 u58 58),(R u78 Z703 78)⟩,⟨(R u26 Z1416 26),Z5248,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2079,(R (R Z6827 u58 58) u88 88),Z2079,Z2079⟩,⟨(R u107 Z3041 107),Z7436,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z986,(R Z4640 u124 124),Z986,Z986⟩,⟨(R u78 Z1548 78),Z5423,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2249 43),(R Z6946 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3352,Z7525,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7530,(R u1 Z8 1)⟩,⟨Z992,Z4676,Z992,Z992⟩,⟨Z1573,Z5443,Z1573,Z1573⟩,⟨(R u107 Z2270 107),(R Z6954 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z186,Z3633,Z7626,Z186⟩,⟨Z1105,Z4851,Z1105,Z1105⟩,⟨Z1731,Z5711,Z1731,Z1731⟩,⟨(R u113 Z2518 113),(R Z7035 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3863,Z7718,(R u16 Z361 16)⟩,⟨Z1222,(R Z4993 u76 76),Z1222,Z1222⟩,⟨Z1943,Z6533,Z1943,Z1943⟩,⟨Z2731,(R Z7237 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4254,Z7802,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1421,Z5253,Z1421,Z1421⟩,⟨(R u120 Z2085 120),Z6838,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3059,Z7443,Z3059,Z3059⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z7558,(R u65 Z31 65)⟩,⟨Z1008,(R Z4746 u76 76),Z1008,Z1008⟩,⟨Z1604,Z5466,Z1604,Z1604⟩,⟨(R u109 Z2322 109),(R (R Z6971 u70 70) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3684,(R Z7646 u88 88),(R Z244 u70 70)⟩,⟨(R Z1143 u88 88),Z4878,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z1793 43),Z5762,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2554 113),(R Z7109 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4004,Z7740,(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1305 u90 90),(R Z5015 u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z1972,(R Z6710 u58 58),Z1972,Z1972⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7277,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u16 Z785 16),Z4352,Z7841,(R u16 Z785 16)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5279,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨Z2155,Z6863,Z2155,Z2155⟩,⟨(R u109 Z3150 109),(R Z7466 u58 58),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,Z7580,(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),Z4787,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1627,(R Z5500 u124 124),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6992 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z321,Z3758,(R Z7666 u88 88),Z321⟩,⟨Z1160,(R Z4930 u76 76),Z1160,Z1160⟩,⟨Z1853,(R Z5840 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z7140,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,(R Z4076 u76 76),Z7760,Z512⟩,⟨Z1365,(R (R Z5044 u76 76) u124 124),Z1365,Z1365⟩,⟨Z2020,Z6742,Z2020,Z2020⟩,⟨(R u120 Z2880 120),Z7407,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z883,Z4514,Z883,Z883⟩,⟨Z1496,Z5318,Z1496,Z1496⟩,⟨(R u43 Z2213 43),(R Z6891 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u127 Z3252 127),(R Z7489 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,Z7600,(R u65 Z130 65)⟩,⟨Z1078,(R Z4810 u124 124),Z1078,Z1078⟩,⟨Z1647,Z5654,Z1647,Z1647⟩,⟨(R u49 Z2491 49),(R (R Z7014 u58 58) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z345,Z3810,(R (R Z7685 u58 58) u88 88),Z345⟩,⟨Z1194,(R Z4956 u76 76),Z1194,Z1194⟩,⟨Z1884,(R Z6162 u58 58),Z1884,Z1884⟩,⟨(R Z2678 u124 124),Z7196,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4112 u76 76) u124 124),Z7779,(R u45 Z634 45)⟩,⟨Z1403,Z5217,Z1403,Z1403⟩,⟨Z2051,Z6805,Z2051,Z2051⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7424 u88 88),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z960,Z4570,Z960,Z960⟩,⟨Z1518,Z5373,Z1518,Z1518⟩,⟨(R u107 Z2238 107),(R (R Z6934 u70 70) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R Z7508 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7534,(R u65 Z19 65)⟩,⟨Z996,(R Z4700 u124 124),Z996,Z996⟩,⟨Z1578,Z5447,Z1578,Z1578⟩,⟨(R u45 Z2298 45),(R Z6958 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3642,(R Z7632 u58 58),(R Z191 u76 76)⟩,⟨Z1109,Z4859,Z1109,Z1109⟩,⟨Z1756,Z5726,Z1756,Z1756⟩,⟨Z2522,Z7069,Z2522,Z2522⟩⟩,⟨⟨Z365,Z3873,(R Z7725 u58 58),Z365⟩,⟨(R Z1226 u56 56),(R Z4997 u76 76),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1949,Z6565,Z1949,Z1949⟩,⟨(R u120 Z2763 120),(R Z7246 u58 58),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4296,(R Z7815 u58 58),(R u16 Z732 16)⟩,⟨(R u26 Z1425 26),Z5260,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2090,Z6842,Z2090,Z2090⟩,⟨Z3072,Z7448,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z7564 u58 58),(R u1 Z36 1)⟩,⟨Z1019,Z4770,Z1019,Z1019⟩,⟨(R u127 Z1608 127),Z5473,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 Z2326 109),(R (R Z6975 u70 70) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3710,(R (R Z7650 u58 58) u88 88),(R Z269 u14 14)⟩,⟨Z1148,(R Z4886 u124 124),Z1148,Z1148⟩,⟨(R u107 Z1819 107),Z5774,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R (R Z7116 u58 58) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4016,(R Z7746 u58 58),(R u65 Z437 65)⟩,⟨(R u26 Z1310 26),(R Z5022 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z1983,(R (R Z6719 u70 70) u88 88),Z1983,Z1983⟩,⟨(R u120 Z2823 120),Z7282,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u16 Z795 16),Z4404,Z7847,(R u16 Z795 16)⟩,⟨Z1466,Z5286,Z1466,Z1466⟩,⟨(R Z2179 u58 58),Z6869,(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨(R u62 Z3174 62),Z7476,(R u62 Z3174 62),(R u62 Z3174 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R Z7586 u58 58),(R u1 Z91 1)⟩,⟨Z1045,Z4792,Z1045,Z1045⟩,⟨(R u16 Z1631 16),Z5532,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6996 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z330,Z3762,(R Z7672 u88 88),Z330⟩,⟨Z1166,(R Z4937 u76 76),Z1166,Z1166⟩,⟨Z1862,(R Z6023 u58 58),Z1862,Z1862⟩,⟨Z2628,Z7146,Z2628,Z2628⟩⟩,⟨⟨(R u107 Z551 107),(R Z4084 u76 76),(R Z7764 u58 58),(R u107 Z551 107)⟩,⟨Z1387,Z5198,Z1387,Z1387⟩,⟨Z2029,Z6763,Z2029,Z2029⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7411 u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z921,Z4528,Z921,Z921⟩,⟨Z1500,Z5322,Z1500,Z1500⟩,⟨(R u43 Z2218 43),(R Z6898 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7493,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z159,Z3589,Z7604,Z159⟩,⟨Z1093,Z4820,Z1093,Z1093⟩,⟨Z1664,Z5663,Z1664,Z1664⟩,⟨(R u49 Z2505 49),(R (R Z7020 u58 58) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z349,Z3817,Z7691,Z349⟩,⟨(R Z1198 u88 88),(R Z4960 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1888,Z6334,Z1888,Z1888⟩,⟨(R u49 Z2687 49),(R Z7213 u58 58),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4208,Z7783,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1409,Z5225,Z1409,Z1409⟩,⟨Z2058,Z6814,Z2058,Z2058⟩,⟨Z2999,(R Z7428 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z971,Z4592,Z971,Z971⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5382,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨Z2242,(R Z6938 u70 70),Z2242,Z2242⟩,⟨Z3322,Z7514,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,Z7538,(R u65 Z23 65)⟩,⟨Z1000,(R Z4737 u76 76),Z1000,Z1000⟩,⟨Z1586,Z5454,Z1586,Z1586⟩,⟨(R u45 Z2307 45),(R Z6962 u70 70),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,(R Z7637 u88 88),(R u1 Z195 1)⟩,⟨Z1113,Z4863,Z1113,Z1113⟩,⟨Z1774,(R Z5740 u124 124),Z1774,Z1774⟩,⟨(R u49 Z2528 49),Z7081,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z369,Z3878,Z7731,Z369⟩,⟨(R u26 Z1258 26),(R Z5004 u76 76),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z1959,Z6598,Z1959,Z1959⟩,⟨(R u120 Z2776 120),Z7253,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4322,Z7826,(R (R Z772 u80 80) u111 111)⟩,⟨(R u26 Z1429 26),(R Z5265 u124 124),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u120 Z2094 120),Z6849,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R Z3076 u58 58),Z7452,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7569 u88 88),(R u1 Z41 1)⟩,⟨Z1029,Z4775,Z1029,Z1029⟩,⟨(R u127 Z1613 127),(R Z5478 u124 124),(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u45 Z2330 45),(R (R (R Z6980 u58 58) u70 70) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3716,(R Z7654 u88 88),(R Z273 u14 14)⟩,⟨Z1152,(R Z4921 u76 76),Z1152,Z1152⟩,⟨Z1833,(R Z5793 u124 124),Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z7130,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z455,(R Z4054 u76 76),Z7750,Z455⟩,⟨(R u26 Z1318 26),(R Z5029 u76 76),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z1992 u70 70),(R Z6727 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2867 120),(R Z7292 u58 58),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4480,(R Z7852 u58 58),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1473,(R Z5295 u124 124),Z1473,Z1473⟩,⟨Z2198,Z6873,Z2198,Z2198⟩,⟨(R u62 Z3182 62),Z7480,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3551,Z7591,(R u65 Z115 65)⟩,⟨Z1064,Z4799,Z1064,Z1064⟩,⟨(R u16 Z1637 16),(R Z5548 u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u16 Z2455 16),(R Z7000 u70 70),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z334,Z3769,(R (R Z7676 u58 58) u88 88),Z334⟩,⟨Z1186,(R Z4944 u76 76),Z1186,Z1186⟩,⟨Z1870,(R Z6066 u70 70),Z1870,Z1870⟩,⟨(R Z2651 u56 56),Z7152,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4096 u76 76),(R Z7768 u58 58),(R u107 Z558 107)⟩,⟨Z1391,(R Z5205 u124 124),Z1391,Z1391⟩,⟨Z2041,Z6787,Z2041,Z2041⟩,⟨(R u113 Z2921 113),Z7415,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4542 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1507,Z5332,Z1507,Z1507⟩,⟨(R u43 Z2225 43),(R Z6904 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z3276 62),(R Z7499 u58 58),(R u62 Z3276 62),(R u62 Z3276 62)⟩⟩⟩,⟨⟨⟨Z164,Z3596,Z7613,Z164⟩,⟨Z1097,Z4839,Z1097,Z1097⟩,⟨(R (R Z1675 u80 80) u88 88),Z5681,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R (R Z7025 u58 58) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z353,Z3825,Z7696,Z353⟩,⟨Z1204,(R Z4970 u76 76),Z1204,Z1204⟩,⟨(R u45 Z1899 45),Z6397,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2712 113),Z7223,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4220,(R Z7789 u58 58),(R u109 Z660 109)⟩,⟨Z1413,Z5230,Z1413,Z1413⟩,⟨Z2067,(R Z6823 u88 88),Z2067,Z2067⟩,⟨(R u43 Z3015 43),(R (R Z7432 u58 58) u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z983,Z4624,Z983,Z983⟩,⟨(R u62 Z1534 62),(R Z5409 u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u43 Z2246 43),(R Z6942 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3328,Z7522,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z7551,(R u65 Z27 65)⟩,⟨Z1004,(R Z4742 u76 76),Z1004,Z1004⟩,⟨Z1599,Z5459,Z1599,Z1599⟩,⟨(R u109 Z2314 109),(R Z6966 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R Z7642 u88 88),(R u65 Z232 65)⟩,⟨Z1128,Z4870,Z1128,Z1128⟩,⟨Z1780,Z5755,Z1780,Z1780⟩,⟨(R u113 Z2550 113),Z7098,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z386,(R Z3976 u76 76),Z7736,Z386⟩,⟨Z1293,(R (R Z5009 u76 76) u124 124),Z1293,Z1293⟩,⟨Z1965,Z6625,Z1965,Z1965⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7263 u58 58),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R Z776 u111 111),Z4337,(R Z7835 u58 58),(R Z776 u111 111)⟩,⟨Z1433,Z5271,Z1433,Z1433⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6853,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7457,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R Z7573 u88 88),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),Z4779,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u127 Z1617 127),Z5489,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6987 u70 70),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z310,Z3733,(R (R Z7658 u58 58) u88 88),Z310⟩,⟨Z1156,(R Z4926 u76 76),Z1156,Z1156⟩,⟨Z1847,Z5823,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z7135 u58 58),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4064 u76 76),Z7754,(R u26 Z479 26)⟩,⟨(R (R u26 Z1329 26) u58 58),(R Z5036 u76 76),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨Z1996,(R Z6736 u88 88),Z1996,Z1996⟩,⟨(R u120 Z2872 120),Z7402,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4494,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1489,Z5313,Z1489,Z1489⟩,⟨Z2203,Z6880,Z2203,Z2203⟩,⟨(R u127 Z3241 127),Z7485,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,Z7596,(R u65 Z125 65)⟩,⟨Z1071,Z4804,Z1071,Z1071⟩,⟨(R u16 Z1642 16),Z5572,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7005 u70 70),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z341,Z3794,(R (R Z7680 u58 58) u88 88),Z341⟩,⟨Z1190,(R (R Z4949 u76 76) u124 124),Z1190,Z1190⟩,⟨Z1879,Z6117,Z1879,Z1879⟩,⟨(R u120 Z2661 120),(R Z7172 u58 58),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z579,(R Z4104 u76 76),Z7775,Z579⟩,⟨Z1395,Z5213,Z1395,Z1395⟩,⟨(R Z2047 u111 111),Z6796,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u113 Z2937 113),Z7420,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z941,Z4558,Z941,Z941⟩,⟨Z1514,Z5358,Z1514,Z1514⟩,⟨(R u107 Z2230 107),(R (R Z6915 u58 58) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7503 u88 88),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨Z174,Z3616,Z7622,Z174⟩,⟨Z1101,Z4844,Z1101,Z1101⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5695 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7029 u58 58) u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z357,Z3859,(R Z7710 u58 58),Z357⟩,⟨Z1212,(R Z4974 u76 76),Z1212,Z1212⟩,⟨(R u109 Z1930 109),Z6447,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R Z7228 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z716 78),Z4234,Z7793,(R u78 Z716 78)⟩,⟨(R u26 Z1417 26),Z5249,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u120 Z2081 120),(R Z6828 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7438,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z988,Z4652,Z988,Z988⟩,⟨(R u78 Z1553 78),Z5424,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2250 43),(R (R Z6947 u70 70) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3353,Z7526,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,Z7531,(R u1 Z11 1)⟩,⟨Z993,(R Z4682 u124 124),Z993,Z993⟩,⟨Z1574,Z5444,Z1574,Z1574⟩,⟨(R u107 Z2273 107),(R Z6955 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R Z188 u76 76),Z3635,(R Z7628 u58 58),(R Z188 u76 76)⟩,⟨Z1106,Z4853,Z1106,Z1106⟩,⟨Z1742,Z5712,Z1742,Z1742⟩,⟨(R u113 Z2519 113),(R (R Z7036 u58 58) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3864,(R Z7721 u58 58),(R u16 Z362 16)⟩,⟨(R Z1223 u56 56),(R Z4994 u76 76),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1944,Z6545,Z1944,Z1944⟩,⟨Z2734,Z7240,Z2734,Z2734⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4276,(R Z7806 u58 58),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1422,(R Z5255 u124 124),Z1422,Z1422⟩,⟨(R u120 Z2087 120),Z6839,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3061,Z7444,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R Z7559 u58 58),(R u65 Z32 65)⟩,⟨Z1009,(R (R Z4748 u76 76) u124 124),Z1009,Z1009⟩,⟨(R u127 Z1605 127),Z5467,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2323 109),(R (R Z6972 u70 70) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z251,Z3688,(R Z7647 u88 88),Z251⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4880 u124 124),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1807,Z5763,Z1807,Z1807⟩,⟨(R u113 Z2555 113),(R Z7110 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4008,Z7741,(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1306,(R Z5016 u76 76),Z1306,Z1306⟩,⟨Z1975,(R Z6711 u58 58),Z1975,Z1975⟩,⟨(R u120 Z2819 120),Z7278,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4358 u124 124),(R Z7842 u58 58),(R u16 Z786 16)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),Z5280,(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R Z2176 u58 58),Z6864,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u109 Z3151 109),Z7467,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7582,(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),Z4789,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u16 Z1628 16),Z5521,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 Z2360 109),(R Z6993 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z323,Z3759,(R Z7668 u88 88),Z323⟩,⟨Z1161,(R Z4931 u76 76),Z1161,Z1161⟩,⟨Z1856,(R Z5844 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7141,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4078 u76 76),(R Z7761 u58 58),(R u43 Z519 43)⟩,⟨Z1371,(R (R Z5048 u76 76) u124 124),Z1371,Z1371⟩,⟨Z2021,(R Z6746 u58 58),Z2021,Z2021⟩,⟨(R u120 Z2883 120),Z7408,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u26 Z894 26),Z4516,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1497,Z5319,Z1497,Z1497⟩,⟨(R u43 Z2214 43),(R Z6892 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u127 Z3255 127),Z7490,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z139,Z3574,Z7601,Z139⟩,⟨Z1089,Z4816,Z1089,Z1089⟩,⟨Z1652,Z5657,Z1652,Z1652⟩,⟨(R u49 Z2493 49),(R Z7015 u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z346,Z3811,(R Z7686 u88 88),Z346⟩,⟨(R Z1195 u88 88),(R Z4957 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1885,Z6165,Z1885,Z1885⟩,⟨Z2681,Z7198,Z2681,Z2681⟩⟩,⟨⟨(R u45 Z638 45),Z4194,(R Z7780 u58 58),(R u45 Z638 45)⟩,⟨Z1404,(R Z5219 u124 124),Z1404,Z1404⟩,⟨Z2053,(R Z6806 u88 88),Z2053,Z2053⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7425 u88 88),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z967,Z4572,Z967,Z967⟩,⟨Z1519,Z5376,Z1519,Z1519⟩,⟨(R u107 Z2239 107),(R Z6935 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3318,(R (R Z7510 u58 58) u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z7535,(R u65 Z20 65)⟩,⟨Z997,(R Z4734 u76 76),Z997,Z997⟩,⟨Z1580,Z5448,Z1580,Z1580⟩,⟨(R u45 Z2300 45),(R (R Z6959 u70 70) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z192 u76 76),Z3652,(R Z7633 u88 88),(R Z192 u76 76)⟩,⟨Z1110,Z4860,Z1110,Z1110⟩,⟨Z1768,Z5727,Z1768,Z1768⟩,⟨(R u49 Z2523 49),Z7073,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z366,Z3874,Z7726,Z366⟩,⟨(R Z1227 u56 56),(R (R Z4999 u76 76) u124 124),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1953,Z6567,Z1953,Z1953⟩,⟨(R u120 Z2764 120),Z7247,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z750,(R Z4304 u124 124),(R Z7817 u58 58),Z750⟩,⟨(R u26 Z1426 26),Z5261,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u120 Z2091 120),Z6843,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R Z3073 u58 58),Z7449,(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R Z7566 u58 58),(R u1 Z38 1)⟩,⟨Z1023,Z4772,Z1023,Z1023⟩,⟨Z1610,Z5474,Z1610,Z1610⟩,⟨(R u109 Z2327 109),(R (R Z6976 u70 70) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z270,Z3712,(R Z7651 u88 88),Z270⟩,⟨Z1149,Z4889,Z1149,Z1149⟩,⟨(R u107 Z1827 107),(R Z5776 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,(R Z7117 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z440 65),Z4020,Z7747,(R u65 Z440 65)⟩,⟨(R u26 Z1312 26),(R Z5023 u76 76),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z1986,(R Z6721 u70 70),Z1986,Z1986⟩,⟨(R u127 Z2828 127),Z7286,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u16 Z796 16),Z4472,(R Z7848 u58 58),(R u16 Z796 16)⟩,⟨Z1467,Z5287,Z1467,Z1467⟩,⟨Z2195,Z6870,Z2195,Z2195⟩,⟨(R u62 (R Z3179 u58 58) 62),(R Z7477 u58 58),(R u62 (R Z3179 u58 58) 62),(R u62 (R Z3179 u58 58) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3546,Z7587,(R u1 Z100 1)⟩,⟨Z1046,Z4793,Z1046,Z1046⟩,⟨(R u16 Z1633 16),Z5537,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6997 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z331,Z3763,(R Z7673 u88 88),Z331⟩,⟨Z1167,(R Z4938 u76 76),Z1167,Z1167⟩,⟨Z1864,Z6027,Z1864,Z1864⟩,⟨Z2648,Z7147,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z554 107),(R Z4088 u76 76),Z7765,(R u107 Z554 107)⟩,⟨Z1388,Z5199,Z1388,Z1388⟩,⟨Z2032,Z6779,Z2032,Z2032⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7412,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z922,Z4532,Z922,Z922⟩,⟨Z1501,(R Z5324 u124 124),Z1501,Z1501⟩,⟨(R u43 Z2222 43),(R (R Z6899 u58 58) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7495,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z160,Z3591,Z7607,Z160⟩,⟨Z1094,Z4821,Z1094,Z1094⟩,⟨(R (R Z1672 u80 80) u88 88),Z5667,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R Z7021 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z350,Z3818,Z7693,Z350⟩,⟨(R Z1199 u88 88),(R Z4961 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1889,(R Z6342 u58 58),Z1889,Z1889⟩,⟨(R u49 Z2688 49),Z7214,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4212,Z7786,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1410,Z5226,Z1410,Z1410⟩,⟨Z2060,Z6817,Z2060,Z2060⟩,⟨(R u43 Z3002 43),(R Z7429 u88 88),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z972,Z4596,Z972,Z972⟩,⟨(R u62 Z1528 62),Z5384,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u43 Z2243 43),(R Z6939 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3324,Z7517,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,Z7542,(R u65 Z24 65)⟩,⟨Z1001,(R Z4739 u76 76),Z1001,Z1001⟩,⟨Z1589,Z5455,Z1589,Z1589⟩,⟨(R u45 Z2308 45),(R Z6963 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3671,(R Z7638 u88 88),(R u1 Z200 1)⟩,⟨Z1114,(R Z4865 u124 124),Z1114,Z1114⟩,⟨Z1775,(R Z5744 u124 124),Z1775,Z1775⟩,⟨(R u49 Z2529 49),Z7085,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3879,(R Z7732 u58 58),(R u16 Z370 16)⟩,⟨(R u26 Z1260 26),(R Z5005 u76 76),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z1962,Z6599,Z1962,Z1962⟩,⟨(R Z2785 u126 126),(R Z7255 u58 58),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4326,Z7829,(R (R Z773 u80 80) u111 111)⟩,⟨Z1430,Z5268,Z1430,Z1430⟩,⟨(R u120 Z2095 120),Z6850,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3077,Z7454,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R Z7570 u88 88),(R u1 Z42 1)⟩,⟨Z1030,Z4776,Z1030,Z1030⟩,⟨(R u127 Z1614 127),Z5481,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 Z2331 45),(R (R Z6981 u70 70) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z300,Z3719,(R Z7655 u88 88),Z300⟩,⟨Z1153,(R Z4922 u76 76),Z1153,Z1153⟩,⟨Z1837,Z5797,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7131,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,(R Z4056 u76 76),Z7751,Z459⟩,⟨(R u26 Z1319 26),(R Z5030 u76 76),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z1993 u70 70),(R Z6730 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2868 120),Z7398,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4484,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1477,Z5298,Z1477,Z1477⟩,⟨Z2200,(R Z6876 u58 58),Z2200,Z2200⟩,⟨(R u62 (R Z3183 u58 58) 62),(R Z7481 u58 58),(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,Z7592,(R u65 Z116 65)⟩,⟨Z1065,Z4801,Z1065,Z1065⟩,⟨(R u16 Z1639 16),Z5561,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2456,(R Z7002 u70 70),Z2456,Z2456⟩⟩,⟨⟨Z335,Z3773,(R Z7677 u88 88),Z335⟩,⟨Z1187,(R Z4945 u76 76),Z1187,Z1187⟩,⟨Z1875,(R (R Z6094 u58 58) u70 70),Z1875,Z1875⟩,⟨(R Z2653 u56 56),Z7162,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4098 u76 76),Z7772,(R Z559 u76 76)⟩,⟨Z1392,Z5210,Z1392,Z1392⟩,⟨(R Z2043 u111 111),Z6788,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2924 113),Z7417,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z932,(R Z4544 u124 124),Z932,Z932⟩,⟨Z1509,Z5335,Z1509,Z1509⟩,⟨(R u107 Z2226 107),(R (R Z6905 u70 70) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3277 62),Z7500,(R u62 Z3277 62),(R u62 Z3277 62)⟩⟩⟩,⟨⟨⟨Z166,Z3606,Z7614,Z166⟩,⟨Z1098,Z4840,Z1098,Z1098⟩,⟨(R (R Z1676 u80 80) u88 88),Z5682,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R Z7026 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z354,Z3830,Z7702,Z354⟩,⟨Z1206,(R Z4971 u76 76),Z1206,Z1206⟩,⟨(R u109 Z1918 109),Z6399,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R Z7225 u58 58),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4224,Z7790,(R u109 Z663 109)⟩,⟨(R u26 Z1414 26),(R Z5232 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2077,(R Z6824 u88 88),Z2077,Z2077⟩,⟨(R u43 Z3019 43),(R Z7433 u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z984,Z4628,Z984,Z984⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5420,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u43 Z2247 43),(R (R Z6944 u58 58) u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3339,Z7523,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,Z7552,(R u65 Z28 65)⟩,⟨Z1005,(R Z4743 u76 76),Z1005,Z1005⟩,⟨Z1601,(R Z5461 u124 124),Z1601,Z1601⟩,⟨(R u109 Z2315 109),(R Z6967 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R Z7643 u88 88),(R u65 Z233 65)⟩,⟨Z1130,Z4871,Z1130,Z1130⟩,⟨Z1781,Z5756,Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z7102,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3982,Z7737,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R Z1301 u90 90),(R Z5012 u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1967,(R Z6646 u58 58),Z1967,Z1967⟩,⟨(R (R Z2812 u56 56) u63 63),Z7264,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u16 Z782 16),Z4338,Z7836,(R u16 Z782 16)⟩,⟨Z1444,Z5272,Z1444,Z1444⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6854 u58 58),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7458,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R Z7574 u88 88),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),(R Z4781 u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u127 Z1618 127),(R Z5491 u124 124),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6988 u70 70),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z315,Z3735,(R Z7659 u88 88),Z315⟩,⟨Z1157,(R Z4927 u76 76),Z1157,Z1157⟩,⟨Z1849,(R Z5825 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z7136,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4065 u76 76),Z7756,(R u78 Z492 78)⟩,⟨(R (R u26 Z1330 26) u58 58),(R Z5037 u76 76),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2006,Z6737,Z2006,Z2006⟩,⟨(R u120 Z2874 120),Z7403,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4496,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1490,Z5315,Z1490,Z1490⟩,⟨Z2204,(R Z6883 u58 58),Z2204,Z2204⟩,⟨(R u127 Z3244 127),(R Z7486 u58 58),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z7597,(R u65 Z126 65)⟩,⟨Z1072,Z4805,Z1072,Z1072⟩,⟨Z1643,(R Z5574 u124 124),Z1643,Z1643⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7006 u70 70),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z342,Z3795,(R Z7681 u88 88),Z342⟩,⟨Z1191,(R Z4952 u76 76),Z1191,Z1191⟩,⟨Z1881,(R Z6121 u88 88),Z1881,Z1881⟩,⟨(R u120 Z2666 120),Z7189,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4109 u76 76) u124 124),Z7776,(R u16 Z582 16)⟩,⟨Z1397,Z5214,Z1397,Z1397⟩,⟨(R Z2048 u111 111),Z6797,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2942,(R Z7421 u58 58),Z2942,Z2942⟩⟩,⟨⟨Z957,Z4560,Z957,Z957⟩,⟨Z1515,(R Z5360 u124 124),Z1515,Z1515⟩,⟨(R u107 Z2232 107),(R Z6916 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7505 u88 88),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨Z177,Z3619,Z7623,Z177⟩,⟨Z1102,(R Z4846 u124 124),Z1102,Z1102⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5699 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7030 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3860,Z7711,(R u16 Z358 16)⟩,⟨Z1213,(R (R Z4976 u76 76) u124 124),Z1213,Z1213⟩,⟨(R u109 Z1931 109),(R Z6458 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R Z7232 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4236,(R Z7794 u58 58),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1418,Z5250,Z1418,Z1418⟩,⟨Z2082,Z6831,Z2082,Z2082⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7440,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z989,Z4656,Z989,Z989⟩,⟨(R u78 Z1559 78),Z5425,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2251 43),(R Z6949 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3357,Z7527,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37114 ok37114)
