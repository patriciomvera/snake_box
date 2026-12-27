import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s11741 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 8707854109071898083468) (lf 3457353) (lf 77978150488493595035746308)) (node (lf 1237015) (lf 729161) (lf 878300893584719896) (lf 1237015)) (node (lf 59926672416811) (lf 8929278100447367282850) (lf 15033171996) (lf 59926672416811)) (node (lf 1564735) (lf 17114783987) (lf 139652204838996) (lf 1564735))) (node (node (lf 11074183301) (lf 1712209) (lf 3473761) (lf 11074183301)) (node (lf 14563877001) (lf 1728667) (lf 900827138461597726) (lf 14563877001)) (node (lf 4362477609) (lf 16040943819) (lf 139649252048936) (lf 4362477609)) (node (lf 140200551866527) (lf 16846315707) (lf 1144001175226662940) (lf 140200551866527))) (node (node (lf 10403029131) (lf 123159329751244) (lf 3416479) (lf 10403029131)) (node (lf 1302559) (lf 14832804045) (lf 112163272884288) (lf 1302559)) (node (lf 16443154581) (lf 909391) (lf 138550545711156) (lf 16443154581)) (node (lf 1630279) (lf 14093884494345342271550) (lf 1134993975837982750) (lf 1630279))) (node (node (lf 113259295359110) (lf 679959) (lf 13087703092) (lf 113259295359110)) (node (lf 99517145063557) (lf 1585320401457315920) (lf 10200776728) (lf 99517145063557)) (node (lf 1531963) (lf 8389566517) (lf 123157785346106) (lf 1531963)) (node (lf 8560262142083443769480) (lf 3359007) (lf 6494019616045590200356) (lf 8560262142083443769480)))) (node (node (node (lf 1204359) (lf 100948774286038799349235726) (lf 3440975) (lf 1204359)) (node (lf 3691241495) (lf 15101272265) (lf 900827138058944536) (lf 3691241495)) (node (lf 26941055082509) (lf 16040927463) (lf 100066161770526) (lf 26941055082509)) (node (lf 4362592311) (lf 16577781943) (lf 918817891967795224) (lf 4362592311))) (node (node (lf 11208302727) (lf 53331750412361) (lf 3228003) (lf 11208302727)) (node (lf 3959660571) (lf 6510321749) (lf 918841538447507508) (lf 3959660571)) (node (lf 102816619602099) (lf 8389501005) (lf 116559775957036) (lf 102816619602099)) (node (lf 1614019) (lf 1711436586065756252) (lf 900814488306286620) (lf 1614019))) (node (node (lf 13624270987) (lf 1728707) (lf 3359103) (lf 13624270987)) (node (lf 10551960982613777367054) (lf 778319) (lf 139651063988288) (lf 10551960982613777367054)) (node (lf 1107989974220062870) (lf 1144045712696983758) (lf 109963377180726) (lf 1107989974220062870)) (node (lf 15503794375) (lf 17114833121) (lf 1135006070465888308) (lf 15503794375))) (node (node (lf 1220629) (lf 103367511432038938879508502) (lf 1335360) (lf 1220629)) (node (lf 127005875314855) (lf 106994141370981130044981282) (lf 102264782405656) (lf 127005875314855)) (node (lf 11585104751532957843482) (lf 139104664576213) (lf 13690830912) (lf 11585104751532957843482)) (node (lf 13893214411) (lf 3359035) (lf 7010555475006696325162) (lf 13893214411)))) (node (node (node (lf 1597579) (lf 131405532717255) (lf 3473749) (lf 1597579)) (node (lf 12282175639) (lf 1007709) (lf 107214463729692) (lf 12282175639)) (node (lf 11611234445) (lf 15503777959) (lf 138549069316126) (lf 11611234445)) (node (lf 4228341815) (lf 8389615675) (lf 810731500105793560) (lf 4228341815))) (node (node (lf 13356032135) (lf 6510223437) (lf 3375481) (lf 13356032135)) (node (lf 12550660251) (lf 8389369941) (lf 900827140072210486) (lf 12550660251)) (node (lf 8929043885775664726162) (lf 139104127590605) (lf 100067638165556) (lf 8929043885775664726162)) (node (lf 46734412161093) (lf 16980549869) (lf 100059853537308) (lf 46734412161093))) (node (node (lf 94567463469188) (lf 102762974726248130400632900) (lf 3473791) (lf 94567463469188)) (node (lf 1294488) (lf 1827023) (lf 1144024269602144328) (lf 1294488)) (node (lf 532535) (lf 1657385143260479536) (lf 123157516910646) (lf 532535)) (node (lf 8486430125394151096454) (lf 2064608) (lf 1062965522348212272) (lf 8486430125394151096454))) (node (node (lf 117108257235091) (lf 2023575) (lf 13826023502) (lf 117108257235091)) (node (lf 792726454291169416) (lf 1876163) (lf 139648178307096) (lf 792726454291169416)) (node (lf 12550840493) (lf 134705544077493) (lf 16912449600) (lf 12550840493)) (node (lf 13893197963) (lf 3350935) (lf 8781587032269226901566) (lf 13893197963)))) (node (node (node (lf 10000343173) (lf 8781650092566125297862) (lf 3391835) (lf 10000343173)) (node (lf 12282159239) (lf 1007643) (lf 112163272884252) (lf 12282159239)) (node (lf 4362477613) (lf 128108541542568) (lf 100066832859176) (lf 4362477613)) (node (lf 4228309023) (lf 16980599027) (lf 1134990677303099416) (lf 4228309023))) (node (node (lf 92919001325701) (lf 123709085573321) (lf 3506553) (lf 92919001325701)) (node (lf 10478164980977407000588) (lf 8389369885) (lf 102265520652346) (lf 10478164980977407000588)) (node (lf 12148170917) (lf 1135037413527748780) (lf 112162266251316) (lf 12148170917)) (node (lf 125908377247941) (lf 2089087) (lf 1144016568389681180) (lf 125908377247941))) (node (node (lf 5301854223) (lf 9003002018649834406036) (lf 13087473688) (lf 5301854223)) (node (lf 1351843) (lf 12986944728738600517712) (lf 1008922877850550356) (lf 1351843)) (node (lf 434217) (lf 9224480056519836713138) (lf 109963645616186) (lf 434217)) (node (lf 110514274869385) (lf 3391773) (lf 6494019602851450667020) (lf 110514274869385))) (node (node (lf 117110136316053) (lf 729173) (lf 16913031292) (lf 117110136316053)) (node (lf 1053944578863022218) (lf 1925315) (lf 12214255644) (lf 1053944578863022218)) (node (lf 12483723436) (lf 1135041811574325428) (lf 139651667968076) (lf 12483723436)) (node (lf 8117504253868195217548) (lf 3506497) (lf 8117504253868195217548) (lf 8117504253868195217548))))) (node (node (node (node (lf 1106053) (lf 43435743043599) (lf 3490121) (lf 1106053)) (node (lf 2080579607) (lf 15101272277) (lf 878301993096364056) (lf 2080579607)) (node (lf 24741897609229) (lf 15906676933) (lf 16912449564) (lf 24741897609229)) (node (lf 4362592315) (lf 16577880247) (lf 139654889193596) (lf 4362592315))) (node (node (lf 13221666949) (lf 44535523156041) (lf 3490145) (lf 13221666949)) (node (lf 972861642219094152) (lf 1663131) (lf 107213658521640) (lf 972861642219094152)) (node (lf 1450156) (lf 16040943787) (lf 98967589650476) (lf 1450156)) (node (lf 140200551833759) (lf 2072701) (lf 837761893560287260) (lf 140200551833759))) (node (node (lf 11476770955) (lf 123159329751240) (lf 3441021) (lf 11476770955)) (node (lf 10551960965571011592206) (lf 16980353237) (lf 116561319460928) (lf 10551960965571011592206)) (node (lf 1098977826827436180) (lf 8523735119) (lf 139650057355316) (lf 1098977826827436180)) (node (lf 5302198343) (lf 115457101795695841518534718) (lf 1134999473396121640) (lf 5302198343))) (node (node (lf 12013707411) (lf 974919) (lf 12215148598) (lf 12013707411)) (node (lf 125906229469349) (lf 1843421) (lf 86871619387416) (lf 125906229469349)) (node (lf 11584834533905444192282) (lf 7852564565) (lf 138550948364346) (lf 11584834533905444192282)) (node (lf 1663051) (lf 3408159) (lf 8707628904894762926116) (lf 1663051)))) (node (node (node (lf 1335431) (lf 100949364644900102929465358) (lf 3457359) (lf 1335431)) (node (lf 10268893331) (lf 15101272217) (lf 954870333587488792) (lf 10268893331)) (node (lf 59926672416805) (lf 16040911047) (lf 102265185058846) (lf 59926672416805)) (node (lf 4362592287) (lf 1693418338862825560) (lf 954846689523630104) (lf 4362592287))) (node (node (lf 13355786375) (lf 5436465225) (lf 3375473) (lf 13355786375)) (node (lf 3959676955) (lf 6510321741) (lf 1008913530995081268) (lf 3959676955)) (node (lf 102816485367955) (lf 8389500973) (lf 123156845821996) (lf 102816485367955)) (node (lf 1630403) (lf 1711436586065690716) (lf 954857684640038940) (lf 1630403))) (node (node (lf 13624500363) (lf 1990867) (lf 3383707) (lf 13624500363)) (node (lf 12819095695) (lf 1040479) (lf 918844288233209928) (lf 12819095695)) (node (lf 9076653868811560468630) (lf 139654017663206) (lf 112162400469046) (lf 9076653868811560468630)) (node (lf 13490512007) (lf 2081020) (lf 1135007169977516086) (lf 13490512007))) (node (node (lf 46731190542357) (lf 1777863) (lf 1597504) (lf 46731190542357)) (node (lf 1035920284480454790) (lf 1892581) (lf 10201071640) (lf 1035920284480454790)) (node (lf 12819325083) (lf 134706483601589) (lf 13825065024) (lf 12819325083)) (node (lf 15772262603) (lf 3391803) (lf 8707655929791062081578) (lf 15772262603)))) (node (node (node (lf 1597587) (lf 113813078204559) (lf 3490133) (lf 1597587)) (node (lf 10671546515) (lf 761883) (lf 100066497314844) (lf 10671546515)) (node (lf 15906218155) (lf 1908841) (lf 139648580960286) (lf 15906218155)) (node (lf 34638576148511) (lf 8523833403) (lf 9297969744653746339864) (lf 34638576148511))) (node (node (lf 1122313) (lf 6510223433) (lf 3408249) (lf 1122313)) (node (lf 12550627475) (lf 6241820701) (lf 954870335600754742) (lf 12550627475)) (node (lf 8929061900174174208146) (lf 130307497500845) (lf 102266661453876) (lf 8929061900174174208146)) (node (lf 117111747322053) (lf 2072821) (lf 900822184887795740) (lf 117111747322053))) (node (node (lf 112161729912970) (lf 102762974726248130400632852) (lf 3506559) (lf 112161729912970)) (node (lf 15033680024) (lf 2089183) (lf 954875284275494988) (lf 15033680024)) (node (lf 450601) (lf 1657385142991847472) (lf 138550679928886) (lf 450601)) (node (lf 1646665) (lf 3252619) (lf 6272631652368769122316) (lf 1646665))) (node (node (lf 117110136283283) (lf 9076798002143725928598) (lf 14227767331) (lf 117110136283283)) (node (lf 3959791659) (lf 1990887) (lf 10603446300) (lf 3959791659)) (node (lf 16980074677) (lf 1135041812513980628) (lf 17046683712) (lf 16980074677)) (node (lf 8634004080183119200394) (lf 3375425) (lf 8781695128555888640080) (lf 8634004080183119200394)))) (node (node (node (lf 13221568645) (lf 8191291231262545068174) (lf 3375457) (lf 13221568645)) (node (lf 1253401) (lf 104576584825608356753915930) (lf 116561319460892) (lf 1253401)) (node (lf 532529) (lf 8255283307) (lf 102265856147496) (lf 532529)) (node (lf 8523341855) (lf 16980599019) (lf 9372080980121890029592) (lf 8523341855))) (node (node (lf 110512261243017) (lf 123709085556937) (lf 3244411) (lf 110512261243017)) (node (lf 1279072873654468628) (lf 15101305045) (lf 107214866481210) (lf 1279072873654468628)) (node (lf 12148170901) (lf 1957999) (lf 113261777895476) (lf 12148170901)) (node (lf 117111747289221) (lf 14093884496544902529118) (lf 109955995140124) (lf 117111747289221))) (node (node (lf 113810124955787) (lf 9002984002601856041108) (lf 1597468) (lf 113810124955787)) (node (lf 1368227) (lf 12986944728738600517712) (lf 1144030866671910996) (lf 1368227)) (node (lf 434201) (lf 2007157) (lf 112162668904506) (lf 434201)) (node (lf 8560262142083443769540) (lf 3440925) (lf 8707628891700623392780) (lf 8560262142083443769540))) (node (node (lf 117110136283269) (lf 5973385241) (lf 17046986878) (lf 117110136283269)) (node (lf 1417261) (lf 1925283) (lf 12482723868) (lf 1417261)) (node (lf 16912957620) (lf 1040503) (lf 139651802185806) (lf 16912957620)) (node (lf 8707800064226900869260) (lf 3522881) (lf 8707800064226900869260) (lf 8707800064226900869260))))) (node (node (node (node (lf 1138821) (lf 61028197523471) (lf 3342667) (lf 1138821)) (node (lf 2080563219) (lf 14564368585) (lf 878304192119652376) (lf 2080563219)) (node (lf 59926403964965) (lf 16443547845) (lf 17046683676) (lf 59926403964965)) (node (lf 35738356244511) (lf 17114783975) (lf 819738698689249304) (lf 35738356244511))) (node (node (lf 13221798021) (lf 53331750412365) (lf 3514795) (lf 13221798021)) (node (lf 1269787) (lf 2056347) (lf 878301994975412276) (lf 1269787)) (node (lf 11879678120) (lf 15772246187) (lf 102266124582956) (lf 11879678120)) (node (lf 175926223028272) (lf 14020088513050675347548) (lf 92363272028188) (lf 175926223028272))) (node (node (lf 13624254603) (lf 696403) (lf 3506557) (lf 13624254603)) (node (lf 10551960982613777399830) (lf 16980353229) (lf 123158389325888) (lf 10551960982613777399830)) (node (lf 1107989974220161174) (lf 140203773485263) (lf 102266795671606) (lf 1107989974220161174)) (node (lf 6912860231) (lf 17114718399) (lf 819754092523339828) (lf 6912860231))) (node (node (lf 12013756563) (lf 581655) (lf 13087719478) (lf 12013756563)) (node (lf 8412490009117514285188) (lf 1843417) (lf 98966247473176) (lf 8412490009117514285188)) (node (lf 11585104751532957909034) (lf 7852433461) (lf 139650460008506) (lf 11585104751532957909034)) (node (lf 5302231115) (lf 3473695) (lf 8707655926492527198244) (lf 5302231115)))) (node (node (node (lf 1597575) (lf 100949364644900102929432590) (lf 3391829) (lf 1597575)) (node (lf 10671562903) (lf 14564270233) (lf 1008913529116033048) (lf 10671562903)) (node (lf 59926672416781) (lf 16040911015) (lf 10603724830) (lf 59926672416781)) (node (lf 8523358271) (lf 2056315) (lf 1143997876691763224) (lf 8523358271))) (node (node (lf 11208351879) (lf 6510223439) (lf 3457393) (lf 11208351879)) (node (lf 10671579283) (lf 6510321693) (lf 1144021519816441908) (lf 10671579283)) (node (lf 102816619585683) (lf 139104127639757) (lf 138550008840236) (lf 102816619585683)) (node (lf 1663171) (lf 1711436585663037532) (lf 1144008871808172060) (lf 1663171))) (node (node (lf 1155085) (lf 1728659) (lf 3408255) (lf 1155085)) (node (lf 8191210140077751713934) (lf 778271) (lf 954873085252239432) (lf 8191210140077751713934)) (node (lf 4362526773) (lf 131407344877774) (lf 113261912113206) (lf 4362526773)) (node (lf 15503843527) (lf 17047716064) (lf 1144014369366474806) (lf 15503843527))) (node (node (lf 46732801187861) (lf 1728711) (lf 13423370312) (lf 46732801187861)) (node (lf 1035927981061849222) (lf 1925349) (lf 116558433779736) (lf 1035927981061849222)) (node (lf 12550824091) (lf 139104664461525) (lf 14227767360) (lf 12550824091)) (node (lf 13758980235) (lf 3506491) (lf 8781587021274110623786) (lf 13758980235)))) (node (node (node (lf 7158066364012550996100) (lf 131405532717199) (lf 3359063) (lf 7158066364012550996100)) (node (lf 10671546503) (lf 1007691) (lf 107214597963804) (lf 10671546503)) (node (lf 3288686607) (lf 860233) (lf 94569274638376) (lf 3288686607)) (node (lf 8523341883) (lf 114248139091603013227069498) (lf 819738699360550936) (lf 8523341883))) (node (node (lf 92919001325703) (lf 114912858317001) (lf 3424633) (lf 92919001325703)) (node (lf 12550627467) (lf 8389369933) (lf 1008913531129298998) (lf 12550627467)) (node (lf 3557187605) (lf 139104127393965) (lf 12080119860) (lf 3557187605)) (node (lf 125908377215173) (lf 2072813) (lf 918836583665713180) (lf 125908377215173))) (node (node (lf 112161729912964) (lf 9003002018649834406084) (lf 3539327) (lf 112161729912964)) (node (lf 1835166) (lf 1826975) (lf 1144026468625399884) (lf 1835166)) (node (lf 450585) (lf 1657384043480219696) (lf 139650191573046) (lf 450585)) (node (lf 99135754527527676485877828) (lf 3326211) (lf 6493992581253686394892) (lf 99135754527527676485877828))) (node (node (lf 99516071190661) (lf 6510288981) (lf 14227767363) (lf 99516071190661)) (node (lf 1053944578930204834) (lf 1892547) (lf 11543085084) (lf 1053944578930204834)) (node (lf 16980074669) (lf 1135041812513980596) (lf 138551887888456) (lf 16980074669)) (node (lf 42336231399437) (lf 3408193) (lf 9003056057440805912656) (lf 42336231399437)))) (node (node (node (lf 10000375941) (lf 8781650092566125297806) (lf 3408225) (lf 10000375941)) (node (lf 10268893321) (lf 1810635) (lf 123158389325852) (lf 10268893321)) (node (lf 3288703017) (lf 7181262891) (lf 11274813480) (lf 3288703017)) (node (lf 105015911309471) (lf 16980598971) (lf 810734797835190300) (lf 105015911309471))) (node (node (lf 1006739467) (lf 1008921229322191048) (lf 3375485) (lf 1006739467)) (node (lf 1279072873654468620) (lf 15101305037) (lf 1008913531397734458) (lf 1279072873654468620)) (node (lf 16443154611) (lf 8523735119) (lf 116560312827956) (lf 16443154611)) (node (lf 8412634141899923931268) (lf 14093884496544902398014) (lf 112155286831132) (lf 8412634141899923931268))) (node (node (lf 113810124955783) (lf 9003002017000365523092) (lf 13087522846) (lf 113810124955783)) (node (lf 1400995) (lf 1585320401457348696) (lf 1135030264486920288) (lf 1400995)) (node (lf 532521) (lf 7852679253) (lf 113262180548666) (lf 532521)) (node (lf 7969930299079227113608) (lf 3490077) (lf 8707655913298387664908) (lf 7969930299079227113608))) (node (node (lf 810731505810817156) (lf 6510288969) (lf 17047249022) (lf 810731505810817156)) (node (lf 26941055131685) (lf 1990851) (lf 524316) (lf 26941055131685)) (node (lf 16912957612) (lf 974903) (lf 123159530176596) (lf 16912957612)) (node (lf 8707854109071898132620) (lf 3547567) (lf 8707854109071898132620) (lf 8707854109071898132620))))) (node (node (node (node (lf 1597573) (lf 100949364644900102929465414) (lf 3359055) (lf 1597573)) (node (lf 2080563207) (lf 14564368537) (lf 107212584779800) (lf 2080563207)) (node (lf 59926403964941) (lf 15369543845) (lf 98966650126366) (lf 59926403964941)) (node (lf 69823350956091) (lf 17114783927) (lf 837753097467166744) (lf 69823350956091))) (node (node (lf 7231862348606289805445) (lf 5436465229) (lf 3539297) (lf 7231862348606289805445)) (node (lf 2080612379) (lf 9224371956932425629850) (lf 107214463828020) (lf 2080612379)) (node (lf 1466419) (lf 1941613) (lf 11543248940) (lf 1466419)) (node (lf 1597507) (lf 1711436586065756268) (lf 837764092583575580) (lf 1597507))) (node (node (lf 11476787339) (lf 1745107) (lf 3539325) (lf 11476787339)) (node (lf 10551960982613777399822) (lf 794719) (lf 138551552344128) (lf 10551960982613777399822)) (node (lf 1107986125593821334) (lf 140203773452495) (lf 12214337590) (lf 1107986125593821334)) (node (lf 13893181639) (lf 9408965512754617893054) (lf 954862082686713908) (lf 13893181639))) (node (node (lf 7748434236364146507923) (lf 974871) (lf 13087752250) (lf 7748434236364146507923)) (node (lf 100616656707719) (lf 1843409) (lf 100065759117336) (lf 100616656707719)) (node (lf 11585104751532957909018) (lf 68727329169461) (lf 13422362688) (lf 11585104751532957909018)) (node (lf 99740291179273090748661770) (lf 3490079) (lf 8781587019075087368230) (lf 99740291179273090748661770)))) (node (node (node (lf 1204363) (lf 100949364644899552838074382) (lf 3424597) (lf 1204363)) (node (lf 10268893319) (lf 761931) (lf 1135014318682636312) (lf 10268893319)) (node (lf 59926403915789) (lf 16577781927) (lf 116558836432926) (lf 59926403915789)) (node (lf 69823350956063) (lf 8523849851) (lf 6715425574329711493144) (lf 69823350956063))) (node (node (lf 13355835527) (lf 5436448841) (lf 3482023) (lf 13355835527)) (node (lf 10671579275) (lf 6241820749) (lf 107214598045750) (lf 10671579275)) (node (lf 133603213631667) (lf 130307900154029) (lf 139649520484396) (lf 133603213631667)) (node (lf 1613893) (lf 2072827) (lf 837769590141796380) (lf 1613893))) (node (node (lf 42334217805837) (lf 64327135043605) (lf 3441023) (lf 42334217805837)) (node (lf 15100797081) (lf 1843423) (lf 1008916280780783688) (lf 15100797081)) (node (lf 450613) (lf 1657385143260479568) (lf 116560447045686) (lf 450613)) (node (lf 13893165191) (lf 2080992) (lf 1135023662652096576) (lf 13893165191))) (node (node (lf 99516071190675) (lf 1630359) (lf 13691805772) (lf 99516071190675)) (node (lf 97318121824393) (lf 1990885) (lf 138548666662936) (lf 97318121824393)) (node (lf 9224227823600260169882) (lf 139104664330421) (lf 15033172032) (lf 9224227823600260169882)) (node (lf 15772278987) (lf 3522875) (lf 9002866888664269963312) (lf 15772278987)))) (node (node (node (lf 1409392645) (lf 131405532684431) (lf 3359067) (lf 1409392645)) (node (lf 12282224791) (lf 614427) (lf 13086752796) (lf 12282224791)) (node (lf 2886000655) (lf 128108541542600) (lf 98967321215016) (lf 2886000655)) (node (lf 69823216705567) (lf 17114833147) (lf 9297978751853001097240) (lf 69823216705567))) (node (node (lf 110511187370119) (lf 123709085573325) (lf 3449251) (lf 110511187370119)) (node (lf 1279038238836817932) (lf 6241755165) (lf 1135014320695902262) (lf 1279038238836817932)) (node (lf 7852171315) (lf 1135037413930401964) (lf 109963242962996) (lf 7852171315)) (node (lf 117111478853765) (lf 2072797) (lf 954865381221548060) (lf 117111478853765))) (node (node (lf 1171471) (lf 8117540287063797563540) (lf 13086752803) (lf 1171471)) (node (lf 1835160) (lf 1843297) (lf 1008919579315667022) (lf 1835160)) (node (lf 532533) (lf 16443662515) (lf 12482773050) (lf 532533)) (node (lf 99135754527523827993837576) (lf 3375389) (lf 8707601870102859120652) (lf 99135754527523827993837576))) (node (node (lf 117108257235077) (lf 5973385289) (lf 15033983072) (lf 117108257235077)) (node (lf 1053936882281627786) (lf 1990891) (lf 12080021532) (lf 1053936882281627786)) (node (lf 16980025517) (lf 1135041812513849524) (lf 139651399532616) (lf 16980025517)) (node (lf 8707854109071898132676) (lf 3440961) (lf 8707854109071898132676) (lf 8707854109071898132676)))) (node (node (node (lf 13221601413) (lf 8781650092566125265038) (lf 3440993) (lf 13221601413)) (node (lf 10268876937) (lf 2056403) (lf 139651063988252) (lf 10268876937)) (node (lf 4362477613) (lf 16846282987) (lf 138549740404776) (lf 4362477613)) (node (lf 140200551866551) (lf 17114816699) (lf 837756396002066460) (lf 140200551866551))) (node (node (lf 9597722763) (lf 114912791199944) (lf 3391869) (lf 9597722763)) (node (lf 1279072873654419468) (lf 16980386013) (lf 109964249595968) (lf 1279072873654419468)) (node (lf 12148056213) (lf 1040495) (lf 123157382692916) (lf 12148056213)) (node (lf 8412670170696942895236) (lf 14093884496544365527102) (lf 138546787123228) (lf 8412670170696942895236))) (node (node (lf 86871016292486) (lf 729159) (lf 12080930868) (lf 86871016292486)) (node (lf 1466531) (lf 1585320401457348688) (lf 1144037463741677664) (lf 1466531)) (node (lf 532505) (lf 8389566549) (lf 116560715481146) (lf 532505)) (node (lf 8560262138234951729288) (lf 3522845) (lf 7674728317161321299980) (lf 8560262138234951729288))) (node (node (lf 954862087049461892) (lf 794713) (lf 107212584484888) (lf 954862087049461892)) (node (lf 26941055131661) (lf 1990819) (lf 14227767324) (lf 26941055131661)) (node (lf 16912908460) (lf 8523800631) (lf 138552693194836) (lf 16912908460)) (node (lf 8707854107422429315212) (lf 3424585) (lf 8707854107422429315212) (lf 8707854107422429315212))))))
set_option maxRecDepth 524288 in
private def p11741 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbd417c834c84df03b41c2830d078d04c614a820680c70a0c15d806306ae04c410d40238c46008c313421b86ea0c1412b40638c4e188c0318023804601f204ac0ad012a033405782a3039e086a04ac26f012a086c334c1f1002901961428064803f007400f82568bd303cc2f440458c060112333c1e50415024e04a80928ccb0ca41c883aa88570c54215466385220b72305c3d90c150f8e073843f07c519860d682a68cbf09440d781f8868f0aa416d427184e203321a2c347068a0c0232ec3d70175196e0e882728877022421d43a5887a0e9232cc3910535195e179837487df059c1f78446885b108c16e4219873e0f1a0e3c1c704310c0e160862904ae0d6c0d7843484d706fc18181fc849704bc12541e784d609bc051400183ce00020c9c193015610b2321c19908a20d62310c097070e068c0a2461d870e068c1e3443b815610ea300c1f7003e06fa1ddc37b077503de05880cc808f011c07b424f849e0e2a2fdc3930c2517e61a18358842b0c7c10a81f28897070c104426384c60e2a220c3c10366190a061c2ad05ba029c20d860301850de630c82dc8127024c00a437788860ea20dec30503790bbe1bc82ef06ed10ee1c981930bf110de19f835881cf0ae430f409981ce026221ac38b04c60752212c1e5040d006e0f1832703f9006600c801b04ad1066015827281070b34041441785661882057c2d5015d10160cb85fa858f0b1c30e43fd850e1802063c2cd018d0b8616382e084130b241044253848a094a128c24504a10b7e16382de877b0b2c1de40c3859a030a064c2cd01910efe16583be87770b2c1dd43c385960f0a107c2c9041d0836164820c840f0b24103420b8592082a1f7c3fd07dd100e212840287e310dc21a43d588820f5214dc44b05350fa622583e883cf0fc40f3439588760e5214dc41705350f5620c829a83cf10140f3400187aa000231ec393015618f216cc2c705b110b604480c5859a031216dc2c705b50f0614282c108590d6616583c0836b0b0c0da429d81b60a72072c0df01c906fe0d481be8497092c1ac4067849a019a076c0db01d903ae06d80ea84bb091c12e4257848e095a12dc24704b507ce0d681f2837b06a40de421b85a2086a0e8c1ab03a103e606e80f881eb037407a421d85a2087210cc2d10431087e168821e878f0b4c1e3413181be04c231dc19d0c7502b616a80ac819b0b5406641c9839209ca1b6c1e903f906d6123836d0369183616881c704e50d9e1b3860c8cab0ae4099462586ce1892306c24505721832329c413088918361d4806d0c19189615c862485bb0b1c16e4045814e0112328c2bd046e07da327c2b300d604ca326c23306a5192e0c181a487370fcc0d2439987360e64180464987ee0ffe21b83fe87bf0ff41ef444988960b2c22483bc8c8f0e4c0ca86138596184a12cc28704b118e61c982cb0c7119161ec83f487b70acc1ed4643876207ea312c06d07b509661b7825881ef037407b4045859a0112209c4250825101e225840688570b2c1bd833f06a60f0430b842a885f091413c806d06ca0acc129442d848e1892032c24700c90956217842c836b06d412a4259848e0b0c12c4641848e096231fc43f07e918f60cb85f9859617e2039c07b00e6005231dc2d5012e02c40664639832a0ef231bc1e9054d18d603682b306ca0f6a1eec3dd084a1112319c39106c20ea22fcc5f9018918c6122835f04a518be18781a48c2b04a40cf82fa882b067c30a43eb88820faa134c44b082a09a2316c381070a0c021fdc3fd07f5102e2288199885e102a022c1990089187613f82ad05b9096603c825885b309f411982d887c3063c165833f023606941f9844b07c211240628267078110a61238428861f0c3c224461b8c3a0f821f3c3e70c360692315c2d3073e06841e34629848e0b0412c4627848e0962312c1b304a9188e1238254884710942114133815202ea041c0a7010604cc062462180d60f6e12283da8c3f0e441d4461d8896106a17bc2b905ed186e21283f88c33106c30bc44b0891185609481448bfb01b42fe42f7831e0bda309c33f077d184608d81a4887f110421f460f859a061405580c48c1b110c20782528c1710742fb440f886e103a2fec2b3048a09d412985fd0bed0bde165838f05ee10fc22083e3089a031413383bc87b7094c207843707b602ea304c12902fd181e21283e687b311041ec430f88960fca17dc091070e051217bc38f075104ce05d83e108960f5a032c2c10366095a02ac311061e09ca029c2f705f60194099400580a6001402a4605860a0dd2214c2bb04b1072e0e5801487a70a1413940b5816a02cc00a4339806209ca14ec02d01d508060d5802f042e0c2c0e84099813205220fdc201053a07ea072c3570265036606c8025060e0392174c3d308520ba207bc32301ed0cde19b82ed0671180e22583e0880310bc2004321859e091c1418272815f02b406680af00290c7e190831f054d17fe14680a28bfb1074206c441081902e605c840f086e0f6a184c2890472071c2fe85ff03c207bc184834a8c0301e4051423585a2071c0f48235043517fe1678239038e087a2fec1c7059e08e410d45fb859a02ac1c980c70bf30ef4198c3e7084a114a056c093015a0332196c32d06620c022fbc2c704ea0aa416e404581120312020c041008a0a9a098c0630261) (ReplayFast.packedGroup 6 0x3da041c2b300d6061404142538566094a18ec40f05320dda15ac2c3054d098601c80a2840f0634103421f868a087a08bc5ed022e179a0ccc1830d11048606f80dd02dd04760908527023a14720b4c4a7029e12ba024c04900c10456169843a811f023c20c4107820e1782055c35f01ce194c3074087810e15b2045c3930156065c1e940878b2a021c20d8617011616041bd820e8117021c21383fb02be055c276853d0c2a0efc2af4087810e00041c2857c810f00042be82ad09fd021604581a4807b062c2e24001871e0fbc287803d0b020ef41f98185000215fc0ab853d02ee1a24294403d80020f242bf4001871e0fbc287847308ea000427f40178c060fa408a819880030ae41c881850156046c1df867f0b8a0d5432283f307ea0214043803d07d209841ec843f02d20c7432a82b5002e00021c7c55f07c215fc2a7858107de143c27f838f02ae14f40b881190a51153e2af83ef01a205442a7861502ae14f22e2c0a707cd0f861f083c90b010f861f7850f09fe029c1f0459582a2153a215c23704390fbe06783ee884b046c21543ef82be13b21dfc11b0c950ea61c883ef07510de613f837907d90b7e19f83be84e309c41e342a5831e0efc1cd41bd803206f20e5c2bb003218c201bc097041a0a94066400f851a072c00a803703b90026004800f00c1089e1138424818709fc061424d814e0b7a03fc24d048e01fa224c073085110de1438640868f0d1c30c83ec8817049c0a2438f871e063c05383e7034a099c22443e58c2a03421e1c2b907b210fc32a82970c3d0da61eb843d0caa039c14bc06906d1086e14382c1043618a2147c0550cb5097e31783ec841f063421b420d870e0f1a064c0c9018e099413382970532083c20583c2833302ac0c280c681670f94147819904be0832033c0b300cd0c0e14083028a2b091c33543bd8156185c30183930779112622483f2877f180c30b83bf06b20a6428a438d871a0ea2183c5c50b22053c2ca42338492198206cc0d9060e10cc0df41fb8466159a096c1ff03f607a41214035806a10d2033c12d00cd1a2e2b882590ad908760f4821c8cef05542e5463785a218da0ddc1bb04ad190e1af838a851f0f94301819908360a3a0dcc1b903f50b6618a82d888ab115422641cd839a09ca212c33d0c861092103c2ab040d094e035825288ab0fac0b44405814e0fb41c98405089a11541f583fb0ced1a2608f81a48b0b05440af85848d0f08cc170464d85ae0f3a309c3150c9906f612b81bd0c4d10b630a83ce811710b41fc406f80de022a0a5c27f0295007e1468077003d052e1f983f90c2e108c30940db81be036c0a5436986b610a2125c36904951a160cd80c68d07194c217468185820a9a331c62d04e50abe1af82ae8c8b069432280bc8c27198c309408b8166022a135c26b03f10a8e15b804f017906de158835f0c3d009e1dc83ca803f06dc00c801f0546009a1f3c3e7018919fe0c5805902360d52307c2b10c1d197e20981e30cbd19f61c8837f075119ee0dc866e8c0b095c30286268cf30f7405e4677834a045608a8168855f08bc157467584f20d94053806d07b5163e0a8815702be163a334c2d707a1165e0a8815f0b2d06c60d88668864b14d40a78546855f0abc0d88315064919a613c82af04a107261c481c884330e1c0cf82188ccb0b4c0488387053607642ff432585020c9221ac091014510ce0488411807617fa200c1ef0c590c961288411081a1004219843483e70c940f94429850610a20e5c1ab039517160ad81550b8919661be85468caf0d7c1d44353862a08bc1a945cf844e01642e7449585d6195a18bc2f105ea0c5a02fc1e5092a113201fc03f00bd18c61418429037a0592307c2790c610e961c883a5044b0b34307420783ca08941a1820706b10d5e11283568c7f065c2fd462581e605a22e7c3410ccd0dfe31f81a4824304841bf436186c2173619483a68b8f0df41bd85cc825704ac1b0835f0b8d04ae2e483650b9d022e09580678116019a30dc0df01b6051a24ac245055e0f52249c49509260052307c0ab0cb110560d7866e856b0ad433242f7814e0bda0b2c28302c906d614281b487db0e4c0c3861286cf09e41b343d382ce0fb41f58607089a186a1aac3e7018d087e10f821d039e19a216cc2d90466108412a83548537091c1e9421184220d32130c603059a0e4430780ab04c20a6a10ac2a7009208520e8c387082900ae01581d903a10d9e312829906cd19ce05882d5073a0b14153467183ca082218cc2f505e20c62328c1a9035a1942337c2830576188a1bac1a905fa0bc414382570c4601e41ba41df8076077a336c3150911077e0d481ab051a077a30dc0ab077b065c1de851584ce031226bc2d3049206ac21dc387012209ca20bc4d509a206c426d41658576095a0b1c1650532058a1d6c27b082d0e9e1d3829107590b7e16f861b018d0dfe08c851481df0dfc21d402981de00a418680ea865f0cbc180434784fe0b8213ac275068d08a6186829c8413070c114820884170d04116820a84df00b4137420788a2114c0cc8423040e097c16d400b801600343164323864608cc11884ca8647133c11584d681eb0c8c07a466b8082007c02840bf84f218d205bc0b7052602fa1c2c27f05b90a3e105828f05b50d5e15582da860b017402d8014854700840128256852b)) (q (ReplayFast.packedGroup 6 0x175408285d883bf02a41d4410381fa17942f581030bb90776160863683b70b041b641cb858a07e20e2c3710c4d06ee05482b90cf2039a011c283004503a6074814883630dfc1d541ad873e0e5c0bd41ab82ae14ca0d3c39707a105a6141860482170fa41f94109830a19f207fc23703d218041b6401d803a01fa07ec0fd0212043407f85e281fb04042eb80fd0bb50406080810b0ba5038607083c282c30e8c0ba83ba829b0bac176834a81f30b441368213054d0386117853681b30d7c0d840d38506072a064c27b04a502ae1d080aa8097012c0f940018ca20002012c02501b1030e03c8664816709f434340ab8706092a030c3e30325014616081ba800f03840a14001800e19a4030800100230304068400180c2001c22d81ad0352000426284dd02a212d400884df05ee055c1ad8051073612aa000c061000e116c0d6846b06ea000423c867506be054423082f708ca185423e405181561372009c37b001b053419881da800f06b403080070026003406083c9093a034c07c80118c2a095c255867509b100362388061000e004c17c82f50692003419e847c801b030402884df05ce003400884d080a30dec0c785f908a6181c02c80c88027001c03080c108e20be417a84c5079213241a4833d05ce003425f801181da0342006c1d304560c5418b85f2800f0e8c0d680610182014423882c9034e0b5c13f843b01660f3c11682e10836107420f8421081a0fc412a800708ae125c05382ad001a12bc1be808902a6030c25181df071605a412c84c3048a0d8c1ae8269038a0814101834f07aa0c6c1748394801b185412b84a7085e130a003c1ad05ae0f3c0038013002200340a8816107de124a0b0c06102c211c2059c06108e208b40594161845a0ab402c818b04990186028806102c212140af84ba80c31174008800d00c205840d5815f02a2120a0b0c45d019e058422e81dd098a0044006815100c212d20eec45d02c2014406784bc82631024227813082c311740b081ad80a2119a0b0c2d702c206b41e682c3081d06b60b082d7035a0f320edc343031a0d620d6c27f08e206b4124867303b6130424b84c306ae1074206842f02e6129a0edc1ad049219cc0b0847103ba076c1bd820708e107760d682490ce609fc26d84d5093e0d5c20e840d085e05cc25641ab8356121a0b0c669073e08cc0d682490ce60b0c0b081db8932134c163841d081a10bc0b984a882c30e7c0d080b105f20bd40b0834d04e106ae0aa815f095d0586238827f06ae106c20381ad049219cc16b80570ce211b412080ed01ad031e05380c6816701641a1819b016603220a6c0590d0903b614681a90356076c0ee803b063102ae1af84d8814b109c02fc3fb077d0146028846b08e202ac052845b015211dc144805f01da057c22c405f859211f4212839307da017c23740ed89ae054423240a5815611ac076849b093a05341ba80a4829b06a4337836f02ae1242076c08708d603b41e881a902ca19bc1ba806906b6045c0af848e822f0e3c07340ed80a211ac14281a90586188c1b780ec81f3054425a40ed82ae1182055c051035203b422d82c7055a10741ec813300d203e40438285015503e615682c7083a0f640998069087e021c0d4828504b60d6c073847881db11ac028845b055209240d582c706f210741ec864f02a2116423e846500fb0a3408a405188e211ac03e80ed058606a407c828704b2188c1ad805104fe08b408b8151029a0c542588257068e13420a6c1510716055c1bd84ad04ae129208bc0070026004400684310872185c21183ed058e127c2488257029a124a028c07d01da03e412c846b00a2055c25540f988d6014403e80ed01f2057c24640f988e209fc11682e1083a0f6407c806902be11fc156813281f3057c16181a904ba0dbc0ab848081db01440fb846b08e20f3c1a08323047a0c5c0768315052a17ca076c323047a133c26684cb04ea106c20384710cce058417c801105ea003407c834d0306173c08b85f10942068c07641f780a201f416281a9000e06b4008824303ed01f61e88051862e11ac23881a9000e004c028823f03fe0594337814100f907fe1e4831705fa0bc41b9815f091219b4245848f045607fa11fc2fd05e20f241ba8373035609241458115047e0544258423f83560924145811504560c5411f81ff02a212ca11fc1ab04920a2c08a83c902a212da0ffc35f05ce17d2052c15f08fd01461e582f905ea0d2418b847108ea0b3c0d682bf04920ebc15380a509a20a04238822b093e0afc1d181a9000e06b400883b5076619bc26d8635095a05dc02883bb03fe0f7411f84170bbd11d619e846d04560c5417385f288e7060c3124257849206ac143811481570b0c12b406b80d602aa21dc2d701a500de0d1803683bf0c4c18a81df097d10960d48007035a004415e823b079607de0fc81f7066a014220cc2d701ad103e1ce823280c3018431d423385aa02c411943ef852a08621bac2bb06e90e6e143839a87c30b0c31143dd809e15e213bc277062a190a1e9c33b00ae10aa1ddc52d07a60f242974131838608ac19e813107750f4e29685270236061c0ab852502e6148a1e1c18d0849097e31d80b104320e7c12f439b80f2096a19cc3bd0735097e023860902dd061e0c3825e851f0ce4147438f87ba19521c2c3c307e90dde06b80d5011a) (ReplayFast.packedGroup 6 0x155200bc02306f6005a013c1730025008e00983c90046057c2784023819e144a009c0270025005e107830f045d004e0118017006a062c053803d0516004c1598563023605741df815107ce147c1fa83f70aa60204132826707b20fc41ff813300d210d4208803300b215d201ac0350079016613c8315049e00e201ec0170053057c2774023802e00a42c181570a8218540114035802e033c2884029806a029c00b8157005200f40af85930316046c0e8808107cd00f60af859a806b0f2c00b8157005215040ff85108053165c00bc01300be016401480a706be0acc0c58093002e029c1af818b02ba09e41ed80690a3600f408d843304ce06942ac83f707e209da014c05f002600d402c828b04f2029c1af83db00d20304001818b01260e1c04883e5033e086405182ef0236052401485ee8127029c1af818b02ba09e41ed806902a2146408d803d034a020413383f708220fc413b854880cf10fc0db40598022017a01ac279014e0d7c1ed80690566004401a85650087046c084403582a2155414580a703160574290803502ae150c0488075086611ec23e80030252019c05a8171002a14bc09c80af06aa010c2bc8059057a15ec11b80cc802f0e440db8109002e10f202fc01301c20254067850b00be024a04ac0130796038404a838702be0d7c27184e9012e068c0c1840b03bd03861e5815f02ae025407080cf0c2a141a070c4e503fe138a04ac15f012a033c0a88508819b07b41354043809a010c32280bd03020f7c0b784470719024e28581b70a21004e04380038006024c12c801302ae040406680db83f214ca066c093000609640ab80cf0a0d02ae0c781f68027000c04982590506091c167839d019a036c0558091039a04041bd8013036a07240ab845f08c2141c180800f014e14e4062853b047207bc0e3811b06760a92062c18f0bf2089c22982650c0e0312009c1010126036c001825902ae14dc22f8461002614ec07280e10a7103961418091048e0394055839d05760b3c11b81e9065a07f40ba85148027055c001809304b203340808507014e004a082c283035200041d883e08203000c1e4809304b203de0ab854281b7000c0498259005d0336067809382be0334049811b030e13a2066c00302e601ea04ac15109cd024e00183c909e101ee0af815709c901de017832480e70414086810080c70e7c0664053850e08a2025c19d04bd00c603281410781000e1e580310006008e0a88552800700c40018283048e045401181c1009601e40b281e7035e030c01985630aea00e432483be809700c40ab85408063084c0184039862a0a040eb4031806200e4020c1510a8900e6001803900f205940d78031019e0a0c1238115018607040f380330a16156418a82810236062c0eb8649034900e60d580318006008c0678031009606c40a8854a80630a0c00182290046033c1ba82bb05ce00c421b806f00820dac0a8850908c6029c01c811b0cfe0d542a68057043d012e0c4803983161422018c003004600be0a881570a61008e1cf80cf06ea0aec14182cf048e0f9410c819f070e0454048830b01b600e4097860500ee052401880b500170a9c18f8210801301a409940038006057c277821309d1000e1e580d101620aec14182cf048e0e7c0d082a70466048400482e7001607bc0f88023005e000c03d8449038a0dac31683450c5500be16782bb048e0a9c0f881ef05060254049805d00e6014a011c2bb059e091c07b400b848e0b3c15d805101620e7c15381a1009600bc03180cc8013034401181a101620e7c15d8247001618dc00440f78b1e0146058839f0c76085410c402381a206841cf80b102420b3c15d8247054e08cc31b81eb00a2018c066800902fe04440898023092a0d3431582e7037218b2028c39f01620aec14182cf048e18ec1c38097033500be15d8247059e0a9c025816f003f04ec09e842880170b3c15d824701620e7c15381eb03da068409082330506007c049801501ee00bc190800b00830dc433d401f80f60142007c2bb048e0b3c0d9801f04761104020800e839b01c403341b182360ae40d881a505320fd41ec843f01760a5c2e640e585a20e240e640af856e013c08c8644815b07941114053848e01240e28662806f091c143811509ae0e1c04882d301d6068c18580db006e0f44161803900a60d3410b81cf015a02bc07280770c4d00e60488144806f0e1c04881a301b6091c143811509ae01e405180370076080401c41df8572077a117c18d0c21088e111844a845301dc0284213870a0efa004c0090159014e029831e840f063c19c4139823214ba07fc2bd01fd032615983ad063a032207ec0f5027203f2102c333065d01d603a8260840708dc1b641ff812e07420d3c3b507a103ae1c381a3034e0f1a066c1a1016205ba01bc08d05a600dc0a440558306151201bc0cd0c3a00dc14f8055053903360d1808d061a08a407580cd00620a8408a41b182360ca40d841f986f6062c20241f7854a0f4c1aa41f383420dda0cdc04904e500f608d803c80bf017c223419587b2026605482a28073068c1c38099011a033405782a1007201d40f38114821f066c16f40f9867e046c1524049805e09b415380f90091040e12382b4817302e421740fd81fa040a083c0a906f60e4c079819508aa18e2081c103020b04140878106820b))) (q (q (ReplayFast.packedGroup 6 0x44007808700f2059406980c3007d003e007835f04f2091415c803d01ce06ec21e8445044a104c12881f50ad100461d1817d0796002c04e8011010e007c1ba8031007e006e15e843706d6091c173828b059e0e1c08a82fb0c36051c18883c5051e0814215802d03b5004617382bd001a00f40148279048a0ae407381bb087a0134112801b002100fe01e80290102151a01ec557000613ea014c50d000613ca009c06109d500461c8824505620d7c01f83a50cbe1112005c01109fa002c008801300020f240d6817b0162033c1e482cf060e025c31d838705c601241908073004f17240ad85988027002c00880cf0026009c2b88557079205dc0148572804f05cc0b883cb0b32012c33b40138016033c00883a3079613ac0aa854703fe18842ab801f00d6021a005c01109fa011400882cf00020f240d6817b004e17242e0814f02b2056c05385cb0b86166405f8091070e067c10c8087007a004c19082470576002a013c027009d01860ad8534809f011400083c902f606b40008011059e13ac29a815900ee14740488387033e086401e836700260b8c043824700160c82022c01109fa004417280d1008a15c4286868b079205cc05382b30ae6155c03383bd00d21972022c0d105c60b94173801107460f2c006850d059a013c2ab817107ca149c2a3832b01120df402283a7010e10f4221824504f20fc41c5826904ee0c4c0e081e10acd013e0308117009e151a040c19300c2180c1af8369010d011e023857280ff021c1b28534808f011c28640738256021c06483670b21019e05184350102171c31e8572808b033c30a84370a1a151c1ad83a7008a10f2014c1070a4d007609285dc8023017c01483a30796000c033801101a2185403d401180ce00a4001807b000613cc27d8185002202441fe801d010e0ac41af867c80cf00a41d183cb019e019c0ff807280cf033c039802907460f2c1c3809703460164067800302be05142c3813d08520efc2c5806707e901f6001807b82a213e2039c0030b09016609d814480ab000c08f84f4805300a406780590792000c039817302ee0eec03d85a100aa167a03dc05902e6000c1e481770776141408f8003040e13ea02fc15700bd01ce02c83c9000601cc0ab859c80e7000c07c850480bf000c27b40598006140a014c02900f605dc1dd81730792057c001858d0b0e015608f8186809f01a421a4047832e155a020c5bd01b216ea01fc2b10cad00de1188568805b00b4065803e806b028404e8272805f060c0c685b8803b046c27e4017832a1132007c0030a190006017815b079e010400080170796003c00e8059010e000c29a8021014e01b405c401d80420ecc2148069003a02da007c00f0006011c29a400f8796030406880fb05060b3c0018179073a00dc01a810508d215ac007856705020c54115813103860ffc0ea83b3082900d615f83b504050086001804f0ad1007608783d680030f3c01083cb07460eec03b8041000600440b08535008e000405380030aae15a431f8393032e0adc22683eb02ce18fc22683d9026a04ca000c24701220a2c16780a700060cd400084690aae0dec31f8393032e113422783eb07e2059c00e80350acd011e33a8086806b06d401a800e8083000c2b9400f801e01c4032403d82d605b40a2403583920e62010c021005f000c29a402182b60082013c09b01a1008e1af80c880430f3c00bc0170006033c286401d85020c5409b838a802f000c2754013871203a2006c35b06be10dc0434003801a000c06a400d804e005c0068013003a0b1c21383fb0042008c08c815d058e109c1fd803502ae00bc00180eb0676108412a8199011a068c1c381450c26156409d8410806b066428d402f877e14ca011c1990ac9008600e82c7084e0fec344818900a90076001801d085a00d400e80fb02460ab40468003004606841cf81f304de054408f80210a9200ec2ff813f01e1008616c832b02e6154a00ec0fb024600d405882c70842095404682d5000603dc1cf81f307a200bc10c81a7076e0cec023804902ae046c3098537007617fc03e807f003a17440108072806b05740a88157006a00f40ff8518807b0574290403582ba145a009c013001a03ec0018119006a048c01e81a301d603d42b081830bd100d602f8003002607fc01a4037800a0b0428a400d8106024c00982c7002e029402082c7083a1034001800d006e021c217853302ee1492049c0170006024c009861507a205d40ab8522812700340b9802e8107003402f800302ee14aa02fc157000614fa01ec003006b05442a840278772004a00bc00301ad004e00183ce801b0f44001c035002e0574009818f0006057c1bd83b9014e07e4107811b067e0034274851b08a2114c2ae82550c0e031c02b805f0ab20c541e1835306a208842ad8327007a0872009c027002e00d40ab80db02ae00d41bd8017014e063c0af84e5002614e4062853b02ba145c1dc820f02360cfc228845304aa181c1a980c70a6e015c02f401382ae00d400b8013014e0e8c0ba83bb023e0a94055833d0a75017e01d830880b30acc043403580260f240018087006a005c2b281850106057427885210516046c0a885550566029c0d283e707ea0fdc132826707b20fc41ff80bb00d210d4219803300b215da01ec14d01fd00d60098157079205cc2a1402382a2) (ReplayFast.packedGroup 5 0x660c180068017003c0bb80070236000c0b9827f0032007400f818300620214155800a803f09fc08d80030c960fcc1fc83e908460b7400980b30b51006600e864b0216006200ec00302be161a00cc27f0006192c1fc84230bee0b7400985aa802f000c01781a507e60fa413f814b010a16b400985b8800f13f4003800d80020352003c00f02e600f40548017001e096415681770a4e021c2fb841b083a0fa41ec8099017a02ec2b4804d00d20064000800f034e0ecc162808d04b205dc293812301e600342a3819102a6058c28e81270822001c0a1812d01c606fa006c00f02ee05cc000800d01d500662fb841b0c2e191c2b940178002035a009c293052211ca008c0df01ba018c25c400f80020f42006c0fd0c41002e0af8588800b027c0de40018002057c000800500061382000c4fd0016001400680010792009a006c00d02ee149c0b983c90ae6041c2ab400d8ae2002e27e800500260e8c1e5800b000a13ac0118087003e143431081550a8d002e06080d1000b001402f800500160f2400084fc80170014005800d0ae213f41e5800f010e0aec04e809f02d20e04016400f8ad214d43418360801b00140bd83cb019e06b4145800b059e0af400785c90b7e131c2e080a7017e021c00c809f0019003e27e82bd000a0f2c0d6817b0516002c167809f08d614d41b38087003200360068247043618dc17f8381011e02d2006c09f059e091c10d816505e60e040158034800b0034002817302ee033c02a83c90006141427d820709e500160068003000a140a006c4fd000a00341e48570801b002c1e583b302e605dc0678527001a011c2b48573007a005c2fd400d87960b9c04f857304b2021c12282b30596011c01e850d0bf60e4c05480ef077a022c226854707ae049c1ea80bd0286078c02680250395001600783a30796185403e83a30796003c30a81710016149c195800d000a004427e828b010e0aec00c80790c62074c00e4011800a149c195835f074e11142218413002200742d8803f008100761d183370a4e00842b3803b023a0072006c00f02e2149c1d183cb001600a415e832b001600cc0068087074e01e40188165088a110c0d7840307e2159c140831504c600e201fc03b02a61692014c6150a4e0cac1af83a7088600442b3803b0037151c0a9851c80230fc432c8276801f033c00783a30796002c00d8029013a027c03e83870022021c016c2cf02ca034c0ec829a8023000c158835f008605742da85a3055e004200dc02d00620e8c1ba801f001e000c0be83cb0016027400d807a805b021c014835f001e0ac4021803c802300ec2d9400f89fa033c1d183cb0016)) (q (ReplayFast.packedGroup 4 0xb1c20d84070012091c143800b0cd206d408180130ad610043064013873e02c416a810303c6015c105400b8832002414382470c9a003c16b8003058e107421f841b080e07cc02b839f0162001400882d50ace00542b580130ad2005c29a83610ae20b0c0058076802f11ac046806f0c2a0c1403a801a802b091c10480ad03c61a042b44009800e0022007c0050006155a004c003010e14d403f85fc800b0014003800306490016002827f08320ab4001800f010e005416d841d07b2005c0048432802f005c00181590a39005e00180070a69005601b806500a601c400a400f800e000c0078534800b0ab413f800303f60b6c20f83ff07e2107421f840d07b2001c20c808d0a6a18cc2178087002e0c540048003000a0b0c2b840178006159a002c28701460c0c002401588d208b401b80150ad6017411a4015844208b401b80ed0ad6005402d82348027091c0ee400f80da0ab43058132800b0a1c002400b85aa0142003c001000e14040018007000215ba003c00f00160964003800302ee05cc00985a70b6e047c13f82a90bee0214210818104aa05740a885a30b5e024400b8397070e083402c833b0822184c2d94017801e05cc0038177002d004e00c800b001e09640038611000e000c007817707e60fe41f484230bee16ac13f801305b9) (ReplayFast.packedGroup 1 0x1800d000215bc00284fc8007055c00385350006001c27b40058c9a1064046800f073e0b5c0f980b1000a000c00882d508d6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11741 : (runProg 5 (evenMask 217) (s11741,get4 s11741 0) p11741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h8 h16 h23 h28 h56 h60 h64 h72 h78 h80 h87 h94 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u128 (R u94 (R u80 Z1667 80) 94) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s11741 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1995,Z3656,(R u1 Z18 1)⟩,⟨Z512,(R u60 (R u43 Z2250 43) 60),Z4072,Z512⟩,⟨Z1099,(R u113 Z2521 113),(R (R (R Z4763 u8 8) u72 72) u78 78),Z1099⟩,⟨Z1572,(R u107 Z3037 107),(R (R Z4893 u8 8) u72 72),Z1572⟩⟩,⟨⟨(R u65 Z69 65),Z2049,Z3761,(R u65 Z69 65)⟩,⟨(R u80 Z609 80),(R u109 Z2324 109),Z4220,(R u80 Z609 80)⟩,⟨(R u56 Z1219 56),(R u113 Z2719 113),(R (R Z4798 u8 8) u72 72),(R u56 Z1219 56)⟩,⟨Z1614,(R u109 Z3150 109),(R Z5072 u78 78),Z1614⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z2099 u72 72) u120 120),Z3875,(R u65 Z225 65)⟩,⟨Z724,(R u109 Z2360 109),(R Z4560 u96 96),Z724⟩,⟨(R u94 Z1352 94),(R u56 (R u23 Z2797 23) 56),(R (R Z4836 u8 8) u72 72),(R u94 Z1352 94)⟩,⟨Z1784,(R Z3236 u64 64),(R Z5275 u96 96),Z1784⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R u43 Z2218 43),(R (R Z4000 u8 8) u72 72),(R (R Z349 u72 72) u87 87)⟩,⟨Z923,(R (R Z2460 u16 16) u64 64),(R (R (R Z4733 u8 8) u72 72) u78 78),Z923⟩,⟨Z1466,(R u60 Z2959 60),(R (R Z4854 u8 8) u72 72),Z1466⟩,⟨Z1888,Z3460,Z7411,Z1888⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2018,Z3683,(R u65 Z25 65)⟩,⟨(R u43 Z531 43),(R u107 Z2273 107),Z4088,(R u43 Z531 43)⟩,⟨Z1107,(R u113 Z2602 113),(R (R Z4772 u8 8) u72 72),Z1107⟩,⟨(R u23 Z1577 23),(R u107 Z3045 107),(R Z4913 u78 78),(R u23 Z1577 23)⟩⟩,⟨⟨(R u65 Z117 65),Z2054,Z3769,(R u65 Z117 65)⟩,⟨(R u45 Z628 45),(R u45 Z2330 45),Z4440,(R u45 Z628 45)⟩,⟨Z1281,(R u56 Z2748 56),(R (R Z4807 u8 8) u72 72),Z1281⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z3181 u30 30) u64 64),(R Z5093 u78 78),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u65 Z233 65),(R u109 (R u107 Z2139 107) 109),Z3880,(R u65 Z233 65)⟩,⟨(R Z749 u16 16),(R u45 (R u43 Z2393 43) 45),(R Z4588 u96 96),(R Z749 u16 16)⟩,⟨(R Z1411 u92 92),(R Z2834 u120 120),(R (R Z4840 u8 8) u72 72),(R Z1411 u92 92)⟩,⟨(R u107 Z1818 107),(R u128 Z3293 128),(R Z5615 u96 96),(R u107 Z1818 107)⟩⟩,⟨⟨Z459,(R u43 Z2225 43),(R (R (R Z4010 u8 8) u72 72) u96 96),Z459⟩,⟨Z971,(R u49 Z2505 49),(R (R Z4740 u8 8) u72 72),Z971⟩,⟨(R Z1490 u30 30),Z2978,(R (R (R Z4860 u8 8) u72 72) u96 96),(R Z1490 u30 30)⟩,⟨(R u109 Z1918 109),Z3589,Z7570,(R u109 Z1918 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2034,Z3712,(R u65 Z30 65)⟩,⟨(R u107 Z548 107),(R u45 Z2300 45),(R Z4140 u78 78),(R u107 Z548 107)⟩,⟨(R u94 Z1129 94),(R u113 Z2617 113),(R (R Z4782 u8 8) u72 72),(R u94 Z1129 94)⟩,⟨(R u23 Z1583 23),(R u45 Z3115 45),(R Z4981 u96 96),(R u23 Z1583 23)⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z2063 56),Z3858,(R u65 Z130 65)⟩,⟨(R u109 Z660 109),(R u45 Z2335 45),Z4480,(R u109 Z660 109)⟩,⟨Z1304,Z2777,(R (R Z4826 u8 8) u72 72),Z1304⟩,⟨Z1742,(R u128 Z3195 128),(R (R Z5128 u78 78) u96 96),Z1742⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z2176,Z3884,(R (R Z294 u72 72) u78 78)⟩,⟨(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96),(R u109 (R u107 Z2419 107) 109),Z4620,(R (R u80 (R (R Z824 u72 72) u78 78) 80) u96 96)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R (R u56 Z2862 56) u64 64),(R (R Z4844 u8 8) u72 72),(R u60 (R u28 Z1420 28) 60)⟩,⟨Z1833,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),Z6478,Z1833⟩⟩,⟨⟨Z489,(R u107 Z2240 107),(R (R Z4024 u8 8) u72 72),Z489⟩,⟨(R Z1036 u92 92),(R u113 Z2509 113),(R (R Z4750 u8 8) u72 72),(R Z1036 u92 92)⟩,⟨(R u94 Z1550 94),Z2992,(R (R (R Z4866 u8 8) u72 72) u96 96),(R u94 Z1550 94)⟩,⟨(R u109 Z1931 109),Z3613,Z7805,(R u109 Z1931 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2043,Z3735,(R u65 Z63 65)⟩,⟨(R u107 Z558 107),(R u45 Z2311 45),(R Z4160 u78 78),(R u107 Z558 107)⟩,⟨(R u23 Z1203 23),(R (R Z2676 u120 120) u124 124),(R (R Z4787 u8 8) u72 72),(R u23 Z1203 23)⟩,⟨(R u23 Z1589 23),(R u109 Z3137 109),(R Z5019 u96 96),(R u23 Z1589 23)⟩⟩,⟨⟨Z181,Z2080,Z3863,Z181⟩,⟨(R Z693 u16 16),(R u45 Z2339 45),(R Z4514 u96 96),(R Z693 u16 16)⟩,⟨(R u94 Z1338 94),(R Z2786 u120 120),(R (R Z4830 u8 8) u72 72),(R u94 Z1338 94)⟩,⟨Z1774,Z3211,(R Z5147 u78 78),Z1774⟩⟩,⟨⟨(R u23 Z320 23),Z2204,(R (R Z3976 u8 8) u72 72),(R u23 Z320 23)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2456 u64 64),Z4676,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z2942,(R (R Z4850 u8 8) u72 72),(R u60 (R u28 Z1428 28) 60)⟩,⟨Z1867,Z3452,Z6959,Z1867⟩⟩,⟨⟨Z501,(R u60 (R u43 Z2245 43) 60),(R (R Z4044 u8 8) u72 72),Z501⟩,⟨(R Z1094 u87 87),(R u113 Z2516 113),(R (R (R Z4756 u8 8) u72 72) u78 78),(R Z1094 u87 87)⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R Z2998 u124 124),(R (R Z4882 u8 8) u72 72),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨Z1991,Z3618,Z1991,Z1991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2009,Z3658,(R u65 Z19 65)⟩,⟨(R u43 Z519 43),(R u107 Z2269 107),Z4076,(R u43 Z519 43)⟩,⟨Z1101,(R u113 Z2554 113),(R (R (R Z4766 u8 8) u72 72) u78 78),Z1101⟩,⟨(R u23 Z1574 23),(R u107 Z3041 107),(R (R Z4903 u8 8) u72 72),(R u23 Z1574 23)⟩⟩,⟨⟨(R u65 Z70 65),Z2050,Z3762,(R u65 Z70 65)⟩,⟨(R Z615 u92 92),(R u109 Z2326 109),(R Z4276 u96 96),(R Z615 u92 92)⟩,⟨(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120),(R u113 Z2720 113),(R (R Z4800 u8 8) u72 72),(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120)⟩,⟨Z1617,Z3158,(R Z5077 u78 78),Z1617⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z2100 u72 72) u120 120),Z3876,(R u65 Z226 65)⟩,⟨(R Z746 u16 16),(R u109 Z2361 109),(R Z4568 u96 96),(R Z746 u16 16)⟩,⟨(R Z1357 u92 92),(R u23 Z2807 23),(R (R Z4837 u8 8) u72 72),(R Z1357 u92 92)⟩,⟨(R u43 Z1789 43),Z3237,(R Z5380 u96 96),(R u43 Z1789 43)⟩⟩,⟨⟨(R u65 Z440 65),(R u43 Z2222 43),(R (R Z4002 u8 8) u72 72),(R u65 Z440 65)⟩,⟨Z924,(R u128 (R u80 Z2477 80) 128),(R (R Z4734 u8 8) u72 72),Z924⟩,⟨(R Z1487 u30 30),(R u60 Z2960 60),(R (R Z4857 u8 8) u72 72),(R Z1487 u30 30)⟩,⟨Z1890,Z3462,Z7419,Z1890⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2020,Z3684,(R u65 Z26 65)⟩,⟨(R u107 Z542 107),(R u107 Z2275 107),Z4100,(R u107 Z542 107)⟩,⟨Z1108,(R u113 Z2613 113),(R (R Z4773 u8 8) u72 72),Z1108⟩,⟨(R u23 Z1580 23),(R (R u60 Z3073 60) u64 64),(R Z4915 u78 78),(R u23 Z1580 23)⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z2055 56),Z3826,(R u65 Z118 65)⟩,⟨(R u45 Z634 45),(R u45 Z2331 45),Z4452,(R u45 Z634 45)⟩,⟨Z1286,(R u56 Z2749 56),(R (R Z4808 u8 8) u72 72),Z1286⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z3182 u30 30) u64 64),(R Z5096 u78 78),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u65 Z239 65),(R u109 (R u107 Z2140 107) 109),Z3881,(R u65 Z239 65)⟩,⟨(R u80 Z758 80),(R u45 (R u43 Z2394 43) 45),Z4592,(R u80 Z758 80)⟩,⟨Z1412,(R (R Z2835 u87 87) u120 120),(R (R Z4841 u8 8) u72 72),Z1412⟩,⟨(R u107 Z1819 107),(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128),(R Z5670 u96 96),(R u107 Z1819 107)⟩⟩,⟨⟨Z472,(R u107 Z2228 107),(R (R (R Z4012 u8 8) u72 72) u96 96),Z472⟩,⟨(R Z985 u87 87),(R u113 Z2506 113),(R (R (R Z4741 u8 8) u72 72) u96 96),(R Z985 u87 87)⟩,⟨(R u94 Z1495 94),Z2982,(R (R (R Z4861 u8 8) u72 72) u96 96),(R u94 Z1495 94)⟩,⟨(R u109 Z1924 109),Z3591,Z7574,(R u109 Z1924 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2035,Z3713,(R u65 Z32 65)⟩,⟨(R u107 Z551 107),(R u45 Z2301 45),(R Z4142 u78 78),(R u107 Z551 107)⟩,⟨(R u94 Z1130 94),Z2628,(R (R Z4783 u8 8) u72 72),(R u94 Z1130 94)⟩,⟨Z1584,(R u45 Z3121 45),Z4989,Z1584⟩⟩,⟨⟨Z141,(R u56 Z2066 56),Z3859,Z141⟩,⟨(R u109 Z663 109),(R u45 Z2336 45),Z4492,(R u109 Z663 109)⟩,⟨Z1305,Z2779,(R (R Z4827 u8 8) u72 72),Z1305⟩,⟨Z1768,(R u128 (R u94 Z3197 94) 128),(R Z5139 u78 78),Z1768⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z2178,Z3885,(R (R Z297 u72 72) u78 78)⟩,⟨(R (R u80 (R Z826 u78 78) 80) u96 96),(R u109 (R u107 Z2420 107) 109),Z4628,(R (R u80 (R Z826 u78 78) 80) u96 96)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R (R u56 Z2865 56) u64 64),(R (R Z4847 u8 8) u72 72),(R u60 (R u28 Z1422 28) 60)⟩,⟨Z1837,Z3322,Z6933,Z1837⟩⟩,⟨⟨Z495,(R u107 Z2241 107),(R (R Z4025 u8 8) u72 72),Z495⟩,⟨(R u23 Z1044 23),(R u113 Z2512 113),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u23 Z1044 23)⟩,⟨(R u94 Z1552 94),(R Z2993 u124 124),(R (R (R Z4867 u8 8) u72 72) u96 96),(R u94 Z1552 94)⟩,⟨Z1939,Z3614,Z7834,Z1939⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2044,Z3758,(R u65 Z65 65)⟩,⟨Z565,(R u45 Z2312 45),(R Z4168 u78 78),Z565⟩,⟨(R u56 (R u23 Z1210 23) 56),(R u49 Z2686 49),(R (R Z4788 u8 8) u72 72),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u23 Z1592 23),(R u109 Z3139 109),Z5056,(R u23 Z1592 23)⟩⟩,⟨⟨Z187,Z2086,Z3869,Z187⟩,⟨(R (R Z694 u16 16) u30 30),(R u109 Z2356 109),(R Z4516 u96 96),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 Z1339 94),Z2787,(R (R Z4831 u8 8) u72 72),(R u94 Z1339 94)⟩,⟨Z1775,(R Z3232 u64 64),(R (R Z5148 u78 78) u96 96),Z1775⟩⟩,⟨⟨Z341,Z2205,(R (R (R Z3980 u8 8) u72 72) u78 78),Z341⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2457 u16 16),Z4692,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z2946,(R (R Z4851 u8 8) u72 72),(R u60 (R u28 Z1429 28) 60)⟩,⟨Z1884,Z3454,Z6967,Z1884⟩⟩,⟨⟨Z505,(R u43 Z2246 43),(R (R Z4046 u8 8) u72 72),Z505⟩,⟨Z1095,(R u113 Z2517 113),(R (R (R Z4757 u8 8) u72 72) u78 78),Z1095⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),(R u60 (R u43 Z3005 43) 60),(R (R Z4888 u8 8) u72 72),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,⟨Z1992,Z3619,Z1992,Z1992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2015,Z3670,(R u65 Z20 65)⟩,⟨(R u43 Z525 43),(R u107 Z2270 107),Z4080,(R u43 Z525 43)⟩,⟨Z1102,(R u113 Z2556 113),(R (R (R Z4767 u8 8) u72 72) u78 78),Z1102⟩,⟨Z1575,(R u107 Z3042 107),(R Z4909 u78 78),Z1575⟩⟩,⟨⟨(R u65 Z71 65),Z2051,Z3763,(R u65 Z71 65)⟩,⟨Z618,(R u109 Z2327 109),Z4424,Z618⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R u113 Z2726 113),(R (R Z4802 u8 8) u72 72),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z3179 u64 64),(R (R Z5078 u78 78) u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R u45 (R u43 Z2103 43) 45),Z3878,(R u65 Z227 65)⟩,⟨(R Z747 u16 16),(R u109 Z2363 109),(R Z4572 u96 96),(R Z747 u16 16)⟩,⟨(R Z1409 u92 92),Z2827,(R (R Z4838 u8 8) u72 72),(R Z1409 u92 92)⟩,⟨(R u43 Z1801 43),(R u128 Z3246 128),(R Z5588 u96 96),(R u43 Z1801 43)⟩⟩,⟨⟨(R u65 Z449 65),(R u43 Z2223 43),(R (R Z4004 u8 8) u72 72),(R u65 Z449 65)⟩,⟨Z932,(R u128 (R u80 Z2480 80) 128),(R (R Z4738 u8 8) u72 72),Z932⟩,⟨(R Z1488 u30 30),(R u60 Z2962 60),(R (R Z4858 u8 8) u72 72),(R Z1488 u30 30)⟩,⟨(R u45 Z1892 45),Z3464,Z7430,(R u45 Z1892 45)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2021,Z3708,(R u65 Z27 65)⟩,⟨(R u107 Z545 107),(R u107 Z2277 107),Z4104,(R u107 Z545 107)⟩,⟨Z1111,(R u113 Z2614 113),(R (R (R Z4774 u8 8) u72 72) u96 96),Z1111⟩,⟨(R u23 Z1581 23),Z3105,(R Z4920 u78 78),(R u23 Z1581 23)⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z2057 56),Z3829,(R u65 Z126 65)⟩,⟨(R u109 Z657 109),(R u45 Z2333 45),Z4468,(R u109 Z657 109)⟩,⟨Z1292,Z2768,(R (R Z4811 u8 8) u72 72),Z1292⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z3184 u30 30) u64 64),(R Z5101 u78 78),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨Z247,(R u109 (R u107 Z2141 107) 109),Z3882,Z247⟩,⟨Z776,(R u45 (R u43 Z2395 43) 45),Z4600,Z776⟩,⟨(R u28 Z1414 28),(R (R Z2836 u87 87) u120 120),(R (R Z4842 u8 8) u72 72),(R u28 Z1414 28)⟩,⟨(R u107 Z1827 107),(R u128 (R (R Z3313 u96 96) u124 124) 128),(R Z5671 u96 96),(R u107 Z1827 107)⟩⟩,⟨⟨Z478,(R u107 Z2232 107),(R (R Z4016 u8 8) u72 72),Z478⟩,⟨(R Z988 u87 87),(R u113 Z2507 113),(R (R Z4745 u8 8) u72 72),(R Z988 u87 87)⟩,⟨(R u94 Z1498 94),Z2989,(R (R (R Z4862 u8 8) u72 72) u96 96),(R u94 Z1498 94)⟩,⟨(R u109 Z1925 109),Z3595,Z7620,(R u109 Z1925 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2038,Z3716,(R u65 Z34 65)⟩,⟨(R u107 Z556 107),(R u45 Z2309 45),(R Z4144 u78 78),(R u107 Z556 107)⟩,⟨(R u23 Z1151 23),(R u60 (R u56 Z2645 56) 60),(R (R Z4784 u8 8) u72 72),(R u23 Z1151 23)⟩,⟨(R u23 Z1587 23),Z3127,(R Z4992 u96 96),(R u23 Z1587 23)⟩⟩,⟨⟨Z175,Z2076,Z3860,Z175⟩,⟨(R u109 Z664 109),(R u45 Z2337 45),Z4496,(R u109 Z664 109)⟩,⟨(R u28 Z1310 28),Z2780,(R (R (R Z4828 u8 8) u72 72) u96 96),(R u28 Z1310 28)⟩,⟨Z1771,(R u128 (R u94 Z3199 94) 128),(R Z5140 u78 78),Z1771⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z2202,Z3886,(R (R Z299 u72 72) u78 78)⟩,⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R u109 (R u107 Z2421 107) 109),Z4648,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R u60 (R u28 Z1423 28) 60),(R (R u56 Z2866 56) u64 64),(R (R Z4848 u8 8) u72 72),(R u60 (R u28 Z1423 28) 60)⟩,⟨Z1858,Z3327,Z6934,Z1858⟩⟩,⟨⟨Z499,(R u43 Z2243 43),(R (R Z4027 u8 8) u72 72),Z499⟩,⟨(R Z1090 u87 87),(R u113 Z2513 113),(R (R (R Z4753 u8 8) u72 72) u78 78),(R Z1090 u87 87)⟩,⟨(R u94 Z1554 94),(R Z2994 u124 124),(R (R Z4874 u8 8) u72 72),(R u94 Z1554 94)⟩,⟨Z1950,Z3615,Z7835,Z1950⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2046,Z3759,(R u65 Z66 65)⟩,⟨(R u80 Z596 80),(R u109 Z2315 109),(R Z4172 u78 78),(R u80 Z596 80)⟩,⟨(R u56 Z1214 56),(R u49 Z2700 49),(R (R (R Z4789 u8 8) u72 72) u96 96),(R u56 Z1214 56)⟩,⟨Z1610,(R u109 Z3141 109),(R Z5060 u78 78),Z1610⟩⟩,⟨⟨(R u1 Z195 1),(R Z2096 u120 120),Z3873,(R u1 Z195 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R u109 Z2357 109),Z4536,(R (R Z695 u16 16) u30 30)⟩,⟨(R u94 Z1340 94),(R u56 Z2795 56),(R (R Z4832 u8 8) u72 72),(R u94 Z1340 94)⟩,⟨Z1780,(R Z3234 u64 64),(R (R Z5149 u78 78) u96 96),Z1780⟩⟩,⟨⟨Z344,Z2206,(R (R Z3984 u8 8) u72 72),Z344⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z2458 u16 16) u64 64),Z4704,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u60 (R u28 Z1431 28) 60),(R u60 Z2949 60),(R (R Z4852 u8 8) u72 72),(R u60 (R u28 Z1431 28) 60)⟩,⟨Z1885,Z3456,Z6978,Z1885⟩⟩,⟨⟨(R Z506 u78 78),(R u43 Z2247 43),(R (R Z4048 u8 8) u72 72),(R Z506 u78 78)⟩,⟨Z1096,(R u113 Z2518 113),(R (R (R (R Z4758 u8 8) u72 72) u78 78) u96 96),Z1096⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R u60 (R u43 Z3009 43) 60),(R (R Z4889 u8 8) u72 72),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨Z1993,Z3620,Z1993,Z1993⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2017,Z3680,(R u65 Z23 65)⟩,⟨(R u43 Z530 43),(R u107 Z2272 107),(R Z4084 u96 96),(R u43 Z530 43)⟩,⟨Z1105,(R u113 Z2558 113),(R (R Z4771 u8 8) u72 72),Z1105⟩,⟨Z1576,(R u107 Z3044 107),(R Z4910 u78 78),Z1576⟩⟩,⟨⟨Z87,(R u56 Z2052 56),Z3764,Z87⟩,⟨(R u45 Z622 45),(R u109 Z2328 109),(R Z4432 u96 96),(R u45 Z622 45)⟩,⟨Z1254,Z2734,(R (R (R Z4803 u8 8) u72 72) u96 96),Z1254⟩,⟨Z1678,(R (R Z3180 u30 30) u64 64),(R Z5091 u78 78),Z1678⟩⟩,⟨⟨(R u65 Z232 65),(R u109 (R u107 Z2129 107) 109),Z3879,(R u65 Z232 65)⟩,⟨(R Z748 u16 16),(R u45 (R u43 Z2383 43) 45),(R Z4584 u96 96),(R Z748 u16 16)⟩,⟨(R Z1410 u92 92),Z2830,(R (R (R Z4839 u8 8) u72 72) u96 96),(R Z1410 u92 92)⟩,⟨(R u107 Z1815 107),Z3263,(R Z5611 u96 96),(R u107 Z1815 107)⟩⟩,⟨⟨Z455,(R u43 Z2224 43),(R (R Z4008 u8 8) u72 72),Z455⟩,⟨Z970,(R u128 (R u80 Z2481 80) 128),(R (R Z4739 u8 8) u72 72),Z970⟩,⟨(R Z1489 u30 30),Z2965,(R (R (R Z4859 u8 8) u72 72) u96 96),(R Z1489 u30 30)⟩,⟨Z1913,Z3465,Z7554,Z1913⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2022,Z3710,(R u65 Z28 65)⟩,⟨(R u107 Z547 107),(R u45 Z2299 45),Z4116,(R u107 Z547 107)⟩,⟨Z1114,(R u113 Z2616 113),(R (R Z4778 u8 8) u72 72),Z1114⟩,⟨Z1582,(R u45 Z3108 45),Z4979,Z1582⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z2061 56),Z3830,(R u65 Z127 65)⟩,⟨(R u109 Z659 109),(R u45 Z2334 45),(R Z4476 u96 96),(R u109 Z659 109)⟩,⟨Z1293,Z2770,(R (R Z4812 u8 8) u72 72),Z1293⟩,⟨Z1731,(R u128 (R u94 Z3188 94) 128),(R Z5127 u78 78),Z1731⟩⟩,⟨⟨Z267,Z2175,Z3883,Z267⟩,⟨(R u80 Z810 80),(R u109 (R u107 Z2409 107) 109),Z4604,(R u80 Z810 80)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R (R u56 Z2861 56) u64 64),(R (R Z4843 u8 8) u72 72),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u107 Z1828 107),(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128),(R Z5777 u96 96),(R u107 Z1828 107)⟩⟩,⟨⟨Z488,(R u107 Z2239 107),(R (R Z4020 u8 8) u72 72),Z488⟩,⟨Z1021,(R u113 Z2508 113),(R (R Z4749 u8 8) u72 72),Z1021⟩,⟨Z1518,Z2991,(R (R (R Z4863 u8 8) u72 72) u96 96),Z1518⟩,⟨(R u109 Z1930 109),Z3596,Z7665,(R u109 Z1930 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2041,Z3733,(R u1 Z40 1)⟩,⟨(R u107 Z557 107),(R u45 Z2310 45),(R (R Z4152 u78 78) u96 96),(R u107 Z557 107)⟩,⟨(R u23 Z1160 23),(R (R Z2675 u120 120) u124 124),(R (R Z4786 u8 8) u72 72),(R u23 Z1160 23)⟩,⟨Z1588,(R u109 Z3134 109),Z5000,Z1588⟩⟩,⟨⟨Z176,Z2077,Z3861,Z176⟩,⟨(R (R Z692 u16 16) u30 30),(R u45 Z2338 45),Z4508,(R (R Z692 u16 16) u30 30)⟩,⟨(R u28 Z1311 28),(R Z2784 u120 120),(R (R Z4829 u8 8) u72 72),(R u28 Z1311 28)⟩,⟨Z1772,(R u128 (R u94 Z3200 94) 128),(R Z5142 u78 78),Z1772⟩⟩,⟨⟨Z300,Z2203,(R Z3934 u96 96),Z300⟩,⟨(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96),Z2435,Z4656,(R (R u80 (R (R Z829 u72 72) u78 78) 80) u96 96)⟩,⟨(R u60 (R u28 Z1426 28) 60),(R u113 Z2928 113),(R (R (R Z4849 u8 8) u72 72) u96 96),(R u60 (R u28 Z1426 28) 60)⟩,⟨Z1861,Z3451,Z6942,Z1861⟩⟩,⟨⟨Z500,(R u43 Z2244 43),(R (R Z4032 u8 8) u72 72),Z500⟩,⟨(R Z1091 u87 87),(R u113 Z2515 113),(R (R (R Z4755 u8 8) u72 72) u78 78),(R Z1091 u87 87)⟩,⟨(R u94 Z1563 94),(R Z2995 u124 124),(R (R Z4875 u8 8) u72 72),(R u94 Z1563 94)⟩,⟨Z1990,Z3616,Z1990,Z1990⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2047,Z3760,(R u65 Z68 65)⟩,⟨(R u80 Z602 80),(R u109 Z2323 109),(R Z4188 u78 78),(R u80 Z602 80)⟩,⟨(R u56 Z1216 56),(R u113 Z2718 113),(R (R Z4797 u8 8) u72 72),(R u56 Z1216 56)⟩,⟨Z1611,(R u109 Z3147 109),(R Z5062 u78 78),Z1611⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z2098 u72 72) u120 120),Z3874,(R u65 Z221 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R u109 Z2358 109),(R Z4556 u96 96),(R (R Z697 u16 16) u30 30)⟩,⟨(R u94 Z1350 94),(R u56 (R u23 Z2796 23) 56),(R (R Z4833 u8 8) u72 72),(R u94 Z1350 94)⟩,⟨Z1781,(R Z3235 u64 64),(R (R Z5155 u78 78) u96 96),Z1781⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R u43 Z2212 43),(R (R Z3998 u8 8) u72 72),(R (R Z347 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z2459 u16 16) u64 64),Z4708,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u60 (R u28 Z1432 28) 60),(R u60 Z2958 60),(R (R Z4853 u8 8) u72 72),(R u60 (R u28 Z1432 28) 60)⟩,⟨Z1887,Z3458,Z7016,Z1887⟩⟩,⟨⟨(R Z510 u78 78),(R u60 (R u43 Z2248 43) 60),(R Z4052 u78 78),(R Z510 u78 78)⟩,⟨Z1098,(R u113 Z2519 113),(R (R (R Z4762 u8 8) u72 72) u78 78),Z1098⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),(R u43 Z3018 43),(R (R Z4892 u8 8) u72 72),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,⟨Z1994,Z3654,Z1994,Z1994⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11741 ok11741)
