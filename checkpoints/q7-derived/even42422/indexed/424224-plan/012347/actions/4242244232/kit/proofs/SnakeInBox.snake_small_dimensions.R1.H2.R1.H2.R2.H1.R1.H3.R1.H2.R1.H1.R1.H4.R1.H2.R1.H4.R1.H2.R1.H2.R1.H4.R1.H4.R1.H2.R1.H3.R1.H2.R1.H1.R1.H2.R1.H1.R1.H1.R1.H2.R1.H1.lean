import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28411 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 221525) (lf 3589) (lf 3589)) (node (lf 23264053893) (lf 15413589082136) (lf 23264053893) (lf 23264053893)) (node (lf 16543263) (lf 17488066179144) (lf 16543263) (lf 16543263)) (node (lf 64342725) (lf 21513662484) (lf 64342725) (lf 64342725))) (node (node (lf 10464723799172) (lf 26212339736) (lf 10464723799172) (lf 10464723799172)) (node (lf 6588487205) (lf 54041628) (lf 6588487205) (lf 6588487205)) (node (lf 14651005509) (lf 16385203297294) (lf 14651005509) (lf 14651005509)) (node (lf 62511336) (lf 16793095694398) (lf 62511336) (lf 62511336))) (node (node (lf 10884489743) (lf 15417633194038) (lf 10884489743) (lf 10884489743)) (node (lf 10700453749739536) (lf 15415736565800) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 8600133718083732) (lf 29981974596) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33355323) (lf 6909079025907754) (lf 33355323) (lf 33355323))) (node (node (lf 21649239701) (lf 7893688206256144) (lf 21649239701) (lf 21649239701)) (node (lf 13081309170838) (lf 14180660311094) (lf 13081309170838) (lf 13081309170838)) (node (lf 108187) (lf 13490529011724) (lf 108187) (lf 108187)) (lf 198949))) (node (node (node (lf 99987) (lf 218465) (lf 99987) (lf 99987)) (node (lf 24606232199) (lf 8953893374980120) (lf 24606232199) (lf 24606232199)) (node (lf 17071665) (lf 33344778336) (lf 17071665) (lf 17071665)) (node (lf 8671741968485542) (lf 6697969839011860) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 44906123) (lf 42762268) (lf 44906123) (lf 44906123)) (node (lf 8199096845) (lf 12528166399006) (lf 8199096845) (lf 8199096845)) (node (lf 16247378252940) (lf 15346766466084) (lf 16247378252940) (lf 16247378252940)) (node (lf 16271067733) (lf 13078728564772) (lf 16271067733) (lf 16271067733))) (node (node (lf 21512920200) (lf 28496930888) (lf 21512920200) (lf 21512920200)) (node (lf 7664330277) (lf 34135407656) (lf 7664330277) (lf 7664330277)) (node (lf 126675) (lf 21510512648) (lf 126675) (lf 126675)) (node (lf 8989227831901374) (lf 13081949796400) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 41760395) (lf 37781520) (lf 41760395) (lf 41760395)) (node (lf 8739121689) (lf 8952248134058038) (lf 8739121689) (lf 8739121689)) (node (lf 49759) (lf 12938067861516) (lf 49759) (lf 49759)) (lf 220469))) (node (node (node (lf 39131781) (lf 202101) (lf 39131781) (lf 39131781)) (node (lf 14107824679) (lf 23104346140) (lf 14107824679) (lf 14107824679)) (node (lf 5840189336935760900) (lf 16247762769928) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29153899) (lf 22858981418) (lf 29153899) (lf 29153899))) (node (node (lf 23257750149) (lf 21918945310) (lf 23257750149) (lf 23257750149)) (node (lf 16241060825228) (lf 41451550) (lf 16241060825228) (lf 16241060825228)) (node (lf 16385086164110) (lf 16385209588774) (lf 16385086164110) (lf 16385086164110)) (node (lf 16868812368052) (lf 8316453114640420) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 28635900563) (lf 58820192) (lf 28635900563) (lf 28635900563)) (node (lf 15719492133) (lf 7471618008837172) (lf 15719492133) (lf 15719492133)) (node (lf 31765065) (lf 8174200038640648) (lf 31765065) (lf 31765065)) (node (lf 206089) (lf 8386823738390578) (lf 206089) (lf 206089))) (node (node (lf 21650812559) (lf 7188490004479000) (lf 21650812559) (lf 21650812559)) (node (lf 5660817756472759322) (lf 54041658) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 52837) (lf 8316587332369420) (lf 52837) (lf 52837)) (lf 217409))) (node (node (node (lf 6977933276680327) (lf 221567) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31317117577) (lf 33317483548) (lf 31317117577) (lf 31317117577)) (node (lf 14112033289) (lf 29967294476) (lf 14112033289) (lf 14112033289)) (node (lf 62248653) (lf 23932727346) (lf 62248653) (lf 62248653))) (node (node (lf 27821153927) (lf 44123688) (lf 27821153927) (lf 27821153927)) (node (lf 16537103) (lf 12529508576296) (lf 16537103) (lf 16537103)) (node (lf 124627) (lf 58499120) (lf 124627) (lf 124627)) (node (lf 127609) (lf 12941562771494) (lf 127609) (lf 127609))) (node (node (lf 41759383) (lf 14038120544272) (lf 41759383) (lf 41759383)) (node (lf 16792832795812) (lf 47218740) (lf 16792832795812) (lf 16792832795812)) (node (lf 63059) (lf 8175711867140104) (lf 63059) (lf 63059)) (node (lf 213273) (lf 8386962519522364) (lf 213273) (lf 213273))) (node (node (lf 30107054224) (lf 7893689279997976) (lf 30107054224) (lf 30107054224)) (node (lf 8740697655) (lf 15420836846656) (lf 8740697655) (lf 8740697655)) (node (lf 30724709) (lf 12938336296974) (lf 30724709) (lf 30724709)) (lf 211277)))) (node (node (node (node (lf 71301) (lf 217431) (lf 71301) (lf 71301)) (node (lf 24338844293) (lf 14588952219672) (lf 24338844293) (lf 24338844293)) (node (lf 34275683999) (lf 30118297676) (lf 34275683999) (lf 34275683999)) (node (lf 29151847) (lf 11289873106964) (lf 29151847) (lf 29151847))) (node (node (lf 11565311005316) (lf 14590446446616) (lf 11565311005316) (lf 11565311005316)) (node (lf 8199099941) (lf 58769436) (lf 8199099941) (lf 8199099941)) (node (lf 5984586550283113540) (lf 29969379348) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 122088) (lf 16798732839016) (lf 122088) (lf 122088))) (node (node (lf 10884489737) (lf 99898) (lf 10884489737) (lf 10884489737)) (node (lf 5516420955310679586) (lf 44077096) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 42567) (lf 16386969361516) (lf 42567) (lf 42567)) (node (lf 130687) (lf 8386822664648746) (lf 130687) (lf 130687))) (node (node (lf 11015690987656) (lf 12526291020816) (lf 11015690987656) (lf 11015690987656)) (node (lf 16930540702870) (lf 47739958) (lf 16930540702870) (lf 16930540702870)) (node (lf 8811378329097370) (lf 11288797267980) (lf 8811378329097370) (lf 8811378329097370)) (lf 208165))) (node (node (node (lf 9703941) (lf 207203) (lf 9703941) (lf 9703941)) (node (lf 15829951401634) (lf 14589757504540) (lf 15829951401634) (lf 15829951401634)) (node (lf 17068593) (lf 15343269451784) (lf 17068593) (lf 17068593)) (node (lf 12673603213496360) (lf 13488902670356) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 3896777227) (lf 27431573532) (lf 3896777227) (lf 3896777227)) (node (lf 25412589221) (lf 8949358694788126) (lf 25412589221) (lf 25412589221)) (node (lf 14918915655) (lf 15349987703844) (lf 14918915655) (lf 14918915655)) (node (lf 13096641922902068) (lf 16789594464292) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 47000211) (lf 14595952257100) (lf 47000211) (lf 47000211)) (node (lf 8201201173) (lf 24472742956) (lf 8201201173) (lf 8201201173)) (node (lf 126663) (lf 13490527963144) (lf 126663) (lf 126663)) (node (lf 31769153) (lf 16243057784880) (lf 31769153) (lf 31769153))) (node (node (lf 9998687764228108) (lf 28491950096) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8739115545) (lf 27400372282) (lf 8739115545) (lf 8739115545)) (node (lf 115423) (lf 16236615327756) (lf 115423) (lf 115423)) (lf 219447))) (node (node (node (lf 51718789) (lf 203659) (lf 51718789) (lf 51718789)) (node (lf 14105727525) (lf 17477865592860) (lf 14105727525) (lf 14105727525)) (node (lf 15695472854148) (lf 21511579148) (lf 15695472854148) (lf 15695472854148)) (node (lf 62773995) (lf 13491876431914) (lf 62773995) (lf 62773995))) (node (node (lf 7189451020506244) (lf 14594742986782) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 16540203) (lf 27421874206) (lf 16540203) (lf 16540203)) (node (lf 10892384785) (lf 15349989276714) (lf 10892384785) (lf 10892384785)) (node (lf 33353319) (lf 22294847526) (lf 33353319) (lf 33353319))) (node (node (lf 28635900549) (lf 65111672) (lf 28635900549) (lf 28635900549)) (node (lf 5552520258781464596) (lf 24175998004) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 65385173) (lf 12937530990600) (lf 65385173) (lf 65385173)) (node (lf 206093) (lf 25253935160) (lf 206093) (lf 206093))) (node (node (lf 7821947101064334) (lf 11565289984024) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8740173341) (lf 17488066179130) (lf 8740173341) (lf 8740173341)) (node (lf 6381115388755739682) (lf 6624851509913614) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198981))) (node (node (node (lf 9808650761) (lf 13421542128656) (lf 9808650761) (lf 9808650761)) (node (lf 31182900360) (lf 27400372252) (lf 31182900360) (lf 31182900360)) (node (lf 5912387942937561096) (lf 16797519636492) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 62233261) (lf 25543343160) (lf 62233261) (lf 62233261))) (node (node (lf 10877042234502) (lf 14594746656812) (lf 10877042234502) (lf 10877042234502)) (node (lf 29117967) (lf 8738253802859560) (lf 29117967) (lf 29117967)) (node (lf 6128983214411523140) (lf 32807643184) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31773241) (lf 8597928361883686) (lf 31773241) (lf 31773241))) (node (node (lf 48049811) (lf 10877021469712) (lf 48049811) (lf 48049811)) (node (lf 16792832788628) (lf 27427641396) (lf 16792832788628) (lf 16792832788628)) (node (lf 63003) (lf 8175849306094600) (lf 63003) (lf 63003)) (node (lf 211229) (lf 8317006091683900) (lf 211229) (lf 211229))) (node (node (lf 26147) (lf 7471614250740760) (lf 26147) (lf 26147)) (node (lf 17071671) (lf 17070915889216) (lf 17071671) (lf 17071671)) (node (lf 28625477) (lf 12938336301070) (lf 28625477) (lf 28625477)) (lf 218445)))) (node (node (node (node (lf 71303) (lf 212315) (lf 71303) (lf 71303)) (node (lf 8034429471640226) (lf 27420301336) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 66682526) (lf 30118821966) (lf 66682526) (lf 66682526)) (node (lf 62771943) (lf 12939141603348) (lf 62771943) (lf 62771943))) (node (node (lf 19668491) (lf 51195928) (lf 19668491) (lf 19668491)) (node (lf 14645746219) (lf 11566095290398) (lf 14645746219) (lf 14645746219)) (node (lf 31863445133) (lf 29975199786) (lf 31863445133) (lf 31863445133)) (node (lf 64875251) (lf 8174203796737060) (lf 64875251) (lf 64875251))) (node (node (lf 9575653213215752) (lf 30107549760) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32662447763) (lf 7895478133890088) (lf 32662447763) (lf 32662447763)) (node (lf 36375) (lf 6624300948789256) (lf 36375) (lf 36375)) (node (lf 34291445487) (lf 8601364872617002) (lf 34291445487) (lf 34291445487))) (node (node (lf 14864921996424) (lf 15412515337232) (lf 14864921996424) (lf 14864921996424)) (node (lf 16255315509) (lf 14592978747446) (lf 16255315509) (lf 16255315509)) (node (lf 25475613) (lf 8596275604768780) (lf 25475613) (lf 25475613)) (lf 203051))) (node (node (node (lf 18094597) (lf 199021) (lf 18094597) (lf 18094597)) (node (lf 6587436581) (lf 22567473180) (lf 6587436581) (lf 6587436581)) (node (lf 101059) (lf 15347295998984) (lf 101059) (lf 101059)) (node (lf 61197993) (lf 22053679140) (lf 61197993) (lf 61197993))) (node (node (lf 10346570253) (lf 83484) (lf 10346570253) (lf 10346570253)) (node (lf 31859235499) (lf 41448478) (lf 31859235499) (lf 31859235499)) (node (lf 6020685853485732878) (lf 15347303863334) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32947153589) (lf 12941289091108) (lf 32947153589) (lf 32947153589))) (node (node (lf 7121154581) (lf 14596220692558) (lf 7121154581) (lf 7121154581)) (node (lf 15717393941) (lf 45125676) (lf 15717393941) (lf 15717393941)) (node (lf 111193) (lf 11288260397064) (lf 111193) (lf 111193)) (node (lf 205711) (lf 15968447265840) (lf 205711) (lf 205711))) (node (node (lf 81439) (lf 20417886232) (lf 81439) (lf 81439)) (node (lf 5624718865320142888) (lf 34124365882) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 115297) (lf 16236615331852) (lf 115297) (lf 115297)) (lf 212283))) (node (node (node (lf 18632199) (lf 221561) (lf 18632199) (lf 18632199)) (node (lf 7663276553) (lf 47212572) (lf 7663276553) (lf 7663276553)) (node (lf 20746823) (lf 15347297047564) (lf 20746823) (lf 20746823)) (node (lf 62772907) (lf 16790411339818) (lf 62772907) (lf 62772907))) (node (node (lf 73231) (lf 17476666063902) (lf 73231) (lf 73231)) (node (lf 12865039) (lf 28495620126) (lf 12865039) (lf 12865039)) (node (lf 13040392777) (lf 16797527500842) (lf 13040392777) (lf 13040392777)) (node (lf 65400551) (lf 15965226033190) (lf 65400551) (lf 65400551))) (node (node (lf 14592727393412) (lf 66684542) (lf 14592727393412) (lf 14592727393412)) (node (lf 24340417173) (lf 17066620908596) (lf 24340417173) (lf 24340417173)) (node (lf 65385113) (lf 12937530994696) (lf 65385113) (lf 65385113)) (node (lf 216337) (lf 16792815695928) (lf 216337) (lf 216337))) (node (node (lf 7824008685366414) (lf 22588444696) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740170269) (lf 28476215360) (lf 8740170269) (lf 8740170269)) (node (lf 120551) (lf 21512101902) (lf 120551) (lf 120551)) (lf 206149))) (node (node (node (lf 4758337233298133510) (lf 21917349912) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 28079659) (lf 32796) (lf 28079659) (lf 28079659)) (node (lf 20748875) (lf 15347297571854) (lf 20748875) (lf 20748875)) (node (lf 33349199) (lf 13081975487548) (lf 33349199) (lf 33349199))) (node (node (lf 14177456430726) (lf 47269428) (lf 14177456430726) (lf 14177456430726)) (node (lf 17064493) (lf 14178781262888) (lf 17064493) (lf 17064493)) (node (lf 32940337813) (lf 32002333752) (lf 32940337813) (lf 32940337813)) (node (lf 17144231350488) (lf 22838009898) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 6414433838244998) (lf 11564214669328) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5586648824694721558) (lf 27696077876) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 113355) (lf 16373517950984) (lf 113355) (lf 113355)) (node (lf 218397) (lf 8601229849581628) (lf 218397) (lf 218397))) (node (node (lf 91811) (lf 8949357889481752) (lf 91811) (lf 91811)) (node (lf 33325631) (lf 65073216) (lf 33325631) (lf 33325631)) (node (lf 26511909) (lf 12938341545998) (lf 26511909) (lf 26511909)) (lf 216399)))) (node (node (node (node (lf 75403) (lf 211297) (lf 75403) (lf 75403)) (node (lf 85543) (lf 28494047256) (lf 85543) (lf 85543)) (node (lf 8740698673) (lf 30120394836) (lf 8740698673) (lf 8740698673)) (node (lf 62770887) (lf 8597238751192084) (lf 62770887) (lf 62770887))) (node (node (lf 53287563) (lf 26217568284) (lf 53287563) (lf 53287563)) (node (lf 14642600485) (lf 8948396622106654) (lf 14642600485) (lf 14642600485)) (node (lf 31867640461) (lf 29980442686) (lf 31867640461) (lf 31867640461)) (node (lf 65922739) (lf 11704343745572) (lf 65922739) (lf 65922739))) (node (node (lf 21647138441) (lf 83520) (lf 21647138441) (lf 21647138441)) (node (lf 16654319568018) (lf 8951421621282856) (lf 16654319568018) (lf 16654319568018)) (node (lf 114393) (lf 6624438387743752) (lf 114393) (lf 114393)) (node (lf 17557085609182) (lf 26324529200) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 7616011) (lf 19346259984) (lf 7616011) (lf 7616011)) (node (lf 7664849433) (lf 27428165686) (lf 7664849433) (lf 7664849433)) (node (lf 59095765) (lf 6626363069977612) (lf 59095765) (lf 59095765)) (lf 197939))) (node (node (node (lf 37032581) (lf 209261) (lf 37032581) (lf 37032581)) (node (lf 7663276583) (lf 15415736553500) (lf 7663276583) (lf 7663276583)) (node (lf 11428729413) (lf 15349980363784) (lf 11428729413) (lf 11428729413)) (node (lf 33481411241) (lf 11704633152550) (lf 33481411241) (lf 33481411241))) (node (node (lf 4830535840239196682) (lf 12528863702046) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 31855037069) (lf 14177439088670) (lf 31855037069) (lf 31855037069)) (node (lf 32132402831) (lf 15349719791654) (lf 32132402831) (lf 32132402831)) (node (lf 32943483573) (lf 6697971986495524) (lf 32943483573) (lf 32943483573))) (node (node (lf 11422415381) (lf 55674452) (lf 11422415381) (lf 11422415381)) (node (lf 7664323093) (lf 30109909036) (lf 7664323093) (lf 7664323093)) (node (lf 23374361) (lf 11425699351560) (lf 23374361) (lf 23374361)) (node (lf 209815) (lf 16799526607920) (lf 209815) (lf 209815))) (node (node (lf 10069198377856014) (lf 17475181230104) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 5658706694147429402) (lf 17069842143290) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 15491736383648) (lf 8175712404011020) (lf 15491736383648) (lf 15491736383648)) (lf 209815))) (node (node (node (lf 43851399) (lf 210303) (lf 43851399) (lf 43851399)) (node (lf 5335924988247821348) (lf 17066889341980) (lf 5335924988247821348) (lf 5335924988247821348)) (node (lf 54365831) (lf 15349712975884) (lf 54365831) (lf 54365831)) (node (lf 25028547102764) (lf 41984048) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 20725263) (lf 26216534056) (lf 20725263) (lf 20725263)) (node (lf 29123087) (lf 23129511976) (lf 29123087) (lf 29123087)) (node (lf 43603) (lf 29979867184) (lf 43603) (lf 43603)) (node (lf 66973415) (lf 22301143078) (lf 66973415) (lf 66973415))) (node (node (lf 8139287) (lf 12526286288912) (lf 8139287) (lf 8139287)) (node (lf 32932981413) (lf 14042952400948) (lf 32932981413) (lf 32932981413)) (node (lf 63069) (lf 15961199505416) (lf 63069) (lf 63069)) (node (lf 205077) (lf 6909218880781372) (lf 205077) (lf 205077))) (node (node (lf 30241272465) (lf 12389923711000) (lf 30241272465) (lf 30241272465)) (node (lf 96948) (lf 14183613110336) (lf 96948) (lf 96948)) (node (lf 124611) (lf 6626088460504078) (lf 124611) (lf 124611)) (lf 213321))) (node (node (node (lf 20573393541) (lf 12528862129176) (lf 20573393541) (lf 20573393541)) (node (lf 16103487915146) (lf 34124369948) (lf 16103487915146) (lf 16103487915146)) (node (lf 54367883) (lf 15349981936654) (lf 54367883) (lf 54367883)) (node (lf 62770895) (lf 16243071440956) (lf 62770895) (lf 62770895))) (node (node (lf 6581132813) (lf 26220204086) (lf 6581132813) (lf 6581132813)) (node (lf 17064465) (lf 22567485480) (lf 17064465) (lf 17064465)) (node (lf 8600134121530564) (lf 16385215355964) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484820696) (lf 6626916852327466) (lf 33484820696) (lf 33484820696))) (node (node (lf 9857674860046344) (lf 7892863572529168) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5588619561984085014) (lf 33333243956) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 128735) (lf 6624438924614668) (lf 128735) (lf 128735)) (node (lf 215327) (lf 8601367556971582) (lf 215327) (lf 215327))) (node (node (lf 5263725831013024772) (lf 20420001816) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062196791) (lf 54041672) (lf 17062196791) (lf 17062196791)) (node (lf 61196965) (lf 11291507836948) (lf 61196965) (lf 61196965)) (lf 212309))))) (node (node (node (node (node (lf 5637) (lf 210263) (lf 5637) (lf 5637)) (node (lf 30781297317) (lf 17062862815256) (lf 30781297317) (lf 30781297317)) (node (lf 33324599) (lf 66649160) (lf 33324599) (lf 33324599)) (node (lf 64342693) (lf 12940775290900) (lf 64342693) (lf 64342693))) (node (node (lf 11564235426948) (lf 14040690628632) (lf 11564235426948) (lf 11564235426948)) (node (lf 8200149547) (lf 17070915889180) (lf 8200149547) (lf 8200149547)) (node (lf 10891856397) (lf 15346762271764) (lf 10891856397) (lf 10891856397)) (node (lf 62511336) (lf 26348658756) (lf 62511336) (lf 62511336))) (node (node (lf 6581131785) (lf 47793718) (lf 6581131785) (lf 6581131785)) (node (lf 91699) (lf 17065010298920) (lf 91699) (lf 91699)) (node (lf 45639) (lf 16247778498628) (lf 45639) (lf 45639)) (node (lf 66975475) (lf 12942099642410) (lf 66975475) (lf 66975475))) (node (node (lf 21649239689) (lf 24196966416) (lf 21649239689) (lf 21649239689)) (node (lf 16930540709030) (lf 14592978744374) (lf 16930540709030) (lf 16930540709030)) (node (lf 128715) (lf 21511577612) (lf 128715) (lf 128715)) (lf 199973))) (node (node (node (lf 6836920372497540) (lf 220075) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31052354215) (lf 34131213336) (lf 31052354215) (lf 31052354215)) (node (lf 8740172337) (lf 8953903038656608) (lf 8740172337) (lf 8740172337)) (node (lf 119401) (lf 6909076073117716) (lf 119401) (lf 119401))) (node (node (lf 53302923) (lf 51150876) (lf 53302923) (lf 53302923)) (node (lf 14645746213) (lf 12528167971870) (lf 14645746213) (lf 14645746213)) (node (lf 16247378249868) (lf 15347303339044) (lf 16247378249868) (lf 16247378249868)) (node (lf 16271059509) (lf 22032703524) (lf 16271059509) (lf 16271059509))) (node (node (lf 21512919176) (lf 28505319496) (lf 21512919176) (lf 21512919176)) (node (lf 7664330261) (lf 12392606492716) (lf 7664330261) (lf 7664330261)) (node (lf 114375) (lf 12253577372680) (lf 114375) (lf 114375)) (node (lf 33354337) (lf 13494268229680) (lf 33354337) (lf 33354337))) (node (node (lf 21247108234) (lf 37785616) (lf 21247108234) (lf 21247108234)) (node (lf 16257413685) (lf 33333768246) (lf 16257413685) (lf 16257413685)) (node (lf 48719) (lf 13075507339276) (lf 48719) (lf 48719)) (lf 210231))) (node (node (node (lf 43326085) (lf 205173) (lf 43326085) (lf 43326085)) (node (lf 14103629321) (lf 14041878648860) (lf 14103629321) (lf 14103629321)) (node (lf 30791801541) (lf 16385201724424) (lf 30791801541) (lf 30791801541)) (node (lf 28628523) (lf 12254925841450) (lf 28628523) (lf 28628523))) (node (node (lf 27560059533) (lf 26213912606) (lf 27560059533) (lf 27560059533)) (node (lf 16243074880652) (lf 17475986554910) (lf 16243074880652) (lf 16243074880652)) (node (lf 8389164117101710) (lf 29975142442) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17075373451444) (lf 8597928093448228) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 24333593221) (lf 65073187) (lf 24333593221) (lf 24333593221)) (node (lf 15719492117) (lf 7893830477048884) (lf 15719492117) (lf 15719492117)) (node (lf 23368217) (lf 6626362533106696) (lf 23368217) (lf 23368217)) (node (lf 208137) (lf 8597929972496434) (lf 208137) (lf 208137))) (node (node (lf 25677872791) (lf 7258858749180952) (lf 25677872791) (lf 25677872791)) (node (lf 96829) (lf 55617594) (lf 96829) (lf 96829)) (node (lf 54885) (lf 13487828928524) (lf 54885) (lf 54885)) (lf 219457))) (node (node (node (lf 70153) (lf 13420736819216) (lf 70153) (lf 70153)) (node (lf 22726396040) (lf 29724) (lf 22726396040) (lf 22726396040)) (node (lf 14114132489) (lf 15972885909516) (lf 14114132489) (lf 14114132489)) (node (lf 62248621) (lf 12943194355762) (lf 62248621) (lf 62248621))) (node (node (lf 27824824975) (lf 51204136) (lf 27824824975) (lf 27824824975)) (node (lf 29130283) (lf 12529510149160) (lf 29130283) (lf 29130283)) (node (lf 108179) (lf 31197024304) (lf 108179) (lf 108179)) (node (lf 31779433) (lf 8175715893671974) (lf 31779433) (lf 31779433))) (node (node (lf 40185479) (lf 17061789054992) (lf 40185479) (lf 40185479)) (node (lf 16792832795796) (lf 14592710316084) (lf 16792832795796) (lf 16792832795796)) (node (lf 42523) (lf 8316449356544008) (lf 42523) (lf 42523)) (node (lf 214297) (lf 8598068753628220) (lf 214297) (lf 214297))) (node (node (lf 18979) (lf 8738114216421400) (lf 18979) (lf 18979)) (node (lf 17071675) (lf 17070110579776) (lf 17071675) (lf 17071675)) (node (lf 27576901) (lf 19079913486) (lf 27576901) (lf 27576901)) (lf 212301)))) (node (node (node (node (lf 75397) (lf 218455) (lf 75397) (lf 75397)) (node (lf 30783396517) (lf 15413589086232) (lf 30783396517) (lf 30783396517)) (node (lf 50162846) (lf 33339535436) (lf 50162846) (lf 50162846)) (node (lf 27577895) (lf 6625951826855956) (lf 27577895) (lf 27577895))) (node (node (lf 71179) (lf 14594741413912) (lf 71179) (lf 71179)) (node (lf 6051088909) (lf 65073180) (lf 6051088909) (lf 6051088909)) (node (lf 5984022775292528652) (lf 16247765915668) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 121064) (lf 11429457447972) (lf 121064) (lf 121064))) (node (node (lf 9573450028423176) (lf 27431573568) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 5516420680164066322) (lf 7262021992618024) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 42519) (lf 16799286225004) (lf 42519) (lf 42519)) (node (lf 33353327) (lf 8597928898754602) (lf 33353327) (lf 33353327))) (node (node (lf 7610840062175368) (lf 7893825645210640) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8668436843023510) (lf 17479207777334) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 113245) (lf 6625950753114124) (lf 113245) (lf 113245)) (lf 197927))) (node (node (node (lf 18092549) (lf 201065) (lf 18092549) (lf 18092549)) (node (lf 15828072088710) (lf 41434140) (lf 15828072088710) (lf 15828072088710)) (node (lf 11263474171670576) (lf 15343537888264) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 12674634408824872) (lf 11704364717092) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 3896777221) (lf 28496930844) (lf 3896777221) (lf 3896777221)) (node (lf 23264578189) (lf 21223207966) (lf 23264578189) (lf 23264578189)) (node (lf 14918915599) (lf 15964957615652) (lf 14918915599) (lf 14918915599)) (node (lf 13096848483985460) (lf 12254093272100) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 7400970914441363) (lf 14595960645708) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15719492147) (lf 17065547166764) (lf 15719492147) (lf 15719492147)) (node (lf 102039) (lf 21510529032) (lf 102039) (lf 102039)) (node (lf 199555) (lf 16380497262640) (lf 199555) (lf 199555))) (node (node (lf 9998691925767188) (lf 30102568976) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 16257413673) (lf 28476211258) (lf 16257413673) (lf 16257413673)) (node (lf 114383) (lf 16786373238796) (lf 114383) (lf 114383)) (lf 198969))) (node (node (node (lf 51726981) (lf 211321) (lf 51726981) (lf 51726981)) (node (lf 7661177353) (lf 24174422044) (lf 7661177353) (lf 7661177353)) (node (lf 15696546595972) (lf 29972568076) (lf 15696546595972) (lf 15696546595972)) (node (lf 62248619) (lf 22858997802) (lf 62248619) (lf 62248619))) (node (node (lf 14041896524426) (lf 15419376713758) (lf 14041896524426) (lf 14041896524426)) (node (lf 12867087) (lf 8950870523287582) (lf 12867087) (lf 12867087)) (node (lf 13040393801) (lf 15350794586154) (lf 13040393801) (lf 13040393801)) (node (lf 33353271) (lf 12941557522470) (lf 33353271) (lf 33353271))) (node (node (lf 12389946041476) (lf 17488075881592) (lf 12389946041476) (lf 12389946041476)) (node (lf 25414690469) (lf 24178095156) (lf 25414690469) (lf 25414690469)) (node (lf 56994457) (lf 18274607112) (lf 56994457) (lf 56994457)) (node (lf 211217) (lf 15968178829368) (lf 211217) (lf 211217))) (node (node (lf 7824008820896918) (lf 11565292081176) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8202775085) (lf 66649146) (lf 8202775085) (lf 8202775085)) (node (lf 118501) (lf 11703823127566) (lf 118501) (lf 118501)) (lf 200005))) (node (node (node (lf 9808654857) (lf 13424763366416) (lf 9808654857) (lf 9808654857)) (node (lf 31182899336) (lf 27669331996) (lf 31182899336) (lf 31182899336)) (node (lf 5912387943877872648) (lf 29972569102) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16317982808236) (lf 26348652600) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 7258857692533894) (lf 45172268) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 29130255) (lf 24471694376) (lf 29130255) (lf 29130255)) (node (lf 6128138514200037396) (lf 29979867192) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6777679273082794040) (lf 22831718442) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 41758343) (lf 21244165136) (lf 41758343) (lf 41758343)) (node (lf 93751) (lf 8950873476077620) (lf 93751) (lf 93751)) (node (lf 6237280849675981850) (lf 13487292057608) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 212253) (lf 15968178839612) (lf 212253) (lf 212253))) (node (node (lf 84643) (lf 7893826718952472) (lf 84643) (lf 84643)) (node (lf 8740695583) (lf 55617600) (lf 8740695583) (lf 8740695583)) (node (lf 28625445) (lf 19079917582) (lf 28625445) (lf 28625445)) (lf 210255)))) (node (node (node (node (lf 75399) (lf 215387) (lf 75399) (lf 75399)) (node (lf 8033879178167428) (lf 8950869717981208) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 34141465758) (lf 8952251355283534) (lf 34141465758) (lf 34141465758)) (node (lf 64869095) (lf 13076581081108) (lf 64869095) (lf 64869095))) (node (node (lf 37558923) (lf 21918923804) (lf 37558923) (lf 37558923)) (node (lf 14641550861) (lf 7259546749259806) (lf 14641550861) (lf 14641550861)) (node (lf 31867640517) (lf 58540080) (lf 31867640517) (lf 31867640517)) (node (lf 65923827) (lf 11704335356964) (lf 65923827) (lf 65923827))) (node (node (lf 9575653213214728) (lf 30115938368) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 12531150963858) (lf 8739903070313512) (lf 12531150963858) (lf 12531150963858)) (node (lf 60951) (lf 9639001331720) (lf 60951) (lf 60951)) (node (lf 34291445439) (lf 12943168136240) (lf 34291445439) (lf 34291445439))) (node (node (lf 14864921995400) (lf 17061789070352) (lf 14864921995400) (lf 14864921995400)) (node (lf 8739122729) (lf 17066889347126) (lf 8739122729) (lf 8739122729)) (node (lf 24422989) (lf 6626088192068620) (lf 24422989) (lf 24422989)) (lf 216367))) (node (node (node (lf 9710085) (lf 200045) (lf 9710085) (lf 9710085)) (node (lf 7661178405) (lf 14041341775900) (lf 7661178405) (lf 7661178405)) (node (lf 102083) (lf 29966229512) (lf 102083) (lf 102083)) (node (lf 33481412265) (lf 12941315307556) (lf 33481412265) (lf 33481412265))) (node (node (lf 10346576397) (lf 34332) (lf 10346576397) (lf 10346576397)) (node (lf 31855040141) (lf 17475986551838) (lf 31855040141) (lf 31855040141)) (node (lf 6020685853485730830) (lf 29974093862) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33484557013) (lf 22032707620) (lf 33484557013) (lf 33484557013))) (node (node (lf 11416121877) (lf 54101582) (lf 11416121877) (lf 11416121877)) (node (lf 8202250789) (lf 27425544236) (lf 8202250789) (lf 8202250789)) (node (lf 25473621) (lf 6625950216243208) (lf 25473621) (lf 25473621)) (node (lf 206083) (lf 16243326221360) (lf 206083) (lf 206083))) (node (node (lf 10069194215795726) (lf 14588952197144) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8471737907) (lf 33317490746) (lf 8471737907) (lf 8471737907)) (node (lf 12391577405141072) (lf 6697968765270028) (lf 12391577405141072) (lf 12391577405141072)) (lf 215355))) (node (node (node (lf 37556871) (lf 199555) (lf 37556871) (lf 37556871)) (node (lf 14107828777) (lf 24442858524) (lf 14107828777) (lf 14107828777)) (node (lf 19172871) (lf 29967278092) (lf 19172871) (lf 19172871)) (node (lf 65918635) (lf 41971760) (lf 65918635) (lf 65918635))) (node (node (lf 8135183) (lf 17480961031198) (lf 8135183) (lf 8135183)) (node (lf 29123111) (lf 30106239006) (lf 29123111) (lf 29123111)) (node (lf 10891858449) (lf 29977240624) (lf 10891858449) (lf 10891858449)) (node (lf 65400503) (lf 6626916315456550) (lf 65400503) (lf 65400503))) (node (node (lf 14592728181380) (lf 10464704606224) (lf 14592728181380) (lf 14592728181380)) (node (lf 32930883237) (lf 47215668) (lf 32930883237) (lf 32930883237)) (node (lf 17072551995544) (lf 13074970472456) (lf 17072551995544) (lf 17072551995544)) (node (lf 218385) (lf 13494536666168) (lf 218385) (lf 218385))) (node (node (lf 21650813585) (lf 8948395816800280) (lf 21650813585) (lf 21650813585)) (node (lf 8740166173) (lf 30089973824) (lf 8740166173) (lf 8740166173)) (node (lf 124647) (lf 11289065703438) (lf 124647) (lf 124647)) (lf 209221))) (node (node (node (lf 4758337233298133508) (lf 26212317208) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 5372024290913567754) (lf 34124365852) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5948486421909898250) (lf 29967802382) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 66969323) (lf 13494292351036) (lf 66969323) (lf 66969323))) (node (node (lf 14177456166022) (lf 51210292) (lf 14177456166022) (lf 14177456166022)) (node (lf 12868113) (lf 15415736562728) (lf 12868113) (lf 12868113)) (node (lf 32941386437) (lf 15349993995324) (lf 32941386437) (lf 32941386437)) (node (lf 33484826856) (lf 15965762904106) (lf 33484826856) (lf 33484826856))) (node (node (lf 78361) (lf 11564216242192) (lf 78361) (lf 78361)) (node (lf 5588619561984091174) (lf 28501387316) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 128733) (lf 16785836384264) (lf 128733) (lf 128733)) (node (lf 220445) (lf 13494539814974) (lf 220445) (lf 220445))) (node (node (lf 84517) (lf 20417901592) (lf 84517) (lf 84517)) (node (lf 17062723103) (lf 17488066179136) (lf 17062723103) (lf 17062723103)) (node (lf 62247653) (lf 8175712672446478) (lf 62247653) (lf 62247653)) (lf 218447)))) (node (node (node (node (lf 83595) (lf 213345) (lf 83595) (lf 83595)) (node (lf 14438951) (lf 8951419473799192) (lf 14438951) (lf 14438951)) (node (lf 17071677) (lf 8952252160589908) (lf 17071677) (lf 17071677)) (node (lf 62770855) (lf 12939141607444) (lf 62770855) (lf 62770855))) (node (node (lf 40705675) (lf 24470383644) (lf 40705675) (lf 40705675)) (node (lf 8200149517) (lf 23126890526) (lf 8200149517) (lf 8200149517)) (node (lf 16247378252996) (lf 41985616) (lf 16247378252996) (lf 16247378252996)) (node (lf 8813030826419378) (lf 8174478674646052) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 21647137417) (lf 34368) (lf 21647137417) (lf 21647137417)) (node (lf 16654588003474) (lf 30108860456) (lf 16654588003474) (lf 16654588003474)) (node (lf 111303) (lf 9776440286216) (lf 111303) (lf 111303)) (node (lf 17557085600958) (lf 21000240) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 15481371) (lf 14038120562704) (lf 15481371) (lf 15481371)) (node (lf 16255315497) (lf 27696602166) (lf 16255315497) (lf 16255315497)) (node (lf 59095757) (lf 6696731814679564) (lf 59095757) (lf 59095757)) (lf 202035))) (node (node (node (lf 39129733) (lf 205711) (lf 39129733) (lf 39129733)) (node (lf 6587436553) (lf 17065010286620) (lf 6587436553) (lf 6587436553)) (node (lf 11428727301) (lf 28355633160) (lf 11428727301) (lf 11428727301)) (node (lf 65393321) (lf 22322114598) (lf 65393321) (lf 65393321))) (node (node (lf 4830535840238408708) (lf 13424767036446) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31859235469) (lf 14589757521950) (lf 31859235469) (lf 31859235469)) (node (lf 16385086166214) (lf 15349988228134) (lf 16385086166214) (lf 16385086166214)) (node (lf 17075377129684) (lf 6909078220601380) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 4974933052512019460) (lf 58769443) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15718443557) (lf 33331146796) (lf 15718443557) (lf 15718443557)) (node (lf 25473609) (lf 11425701448712) (lf 25473609) (lf 25473609)) (node (lf 220075) (lf 12943168139314) (lf 220075) (lf 220075))) (node (node (lf 5155429569463331854) (lf 6344065068055576) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5660817894048293930) (lf 53516346) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 15491736383648) (lf 8316449893414924) (lf 15491736383648) (lf 15491736383648)) (lf 211265))) (node (node (node (lf 52240007) (lf 211867) (lf 52240007) (lf 52240007)) (node (lf 22726658697) (lf 47737884) (lf 22726658697) (lf 22726658697)) (node (lf 15833180767366) (lf 14525347691532) (lf 15833180767366) (lf 15833180767366)) (node (lf 12814616116631596) (lf 31180509232) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 21378702987) (lf 14044989790248) (lf 21378702987) (lf 21378702987)) (node (lf 16537127) (lf 7893691427481640) (lf 16537127) (lf 16537127)) (node (lf 58963) (lf 29980392496) (lf 58963) (lf 58963)) (node (lf 66973367) (lf 15965226037286) (lf 66973367) (lf 66973367))) (node (node (lf 14430743) (lf 19342571536) (lf 14430743) (lf 14430743)) (node (lf 32932981397) (lf 14592710311988) (lf 32932981397) (lf 32932981397)) (node (lf 47643) (lf 6697968228399112) (lf 47643) (lf 47643)) (node (lf 206101) (lf 13081954516028) (lf 206101) (lf 206101))) (node (node (lf 21650550928) (lf 12389925808152) (lf 21650550928) (lf 21650550928)) (node (lf 96940) (lf 15420568410176) (lf 96940) (lf 96940)) (node (lf 8530729332999330) (lf 11701384664078) (lf 8530729332999330) (lf 8530729332999330)) (lf 214345))) (node (node (node (lf 22720877189) (lf 21917368344) (lf 22720877189) (lf 22720877189)) (node (lf 16103487915146) (lf 53516316) (lf 16103487915146) (lf 16103487915146)) (node (lf 8247326714725514) (lf 29967818766) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 66969295) (lf 16380510395452) (lf 66969295) (lf 66969295))) (node (node (lf 10876100109) (lf 14044993460278) (lf 10876100109) (lf 10876100109)) (node (lf 6588486161) (lf 14041341788200) (lf 6588486161) (lf 6588486161)) (node (lf 7755433910044820) (lf 29980401726) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484296408) (lf 12942094397482) (lf 33484296408) (lf 33484296408))) (node (node (lf 9857679021583380) (lf 22586347536) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25683650215) (lf 34138553396) (lf 25683650215) (lf 25683650215)) (node (lf 114331) (lf 9776977157132) (lf 114331) (lf 114331)) (lf 217375)) (node (node (lf 5263726380768838660) (lf 14039194304536) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16545311) (lf 55617608) (lf 16545311) (lf 16545311)) (node (lf 64346853) (lf 11703824700436) (lf 64346853) (lf 64346853)) (lf 214357))))) (node (node (node (node (node (lf 4650039322884967428) (lf 213335) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 24337795717) (lf 39878680) (lf 24337795717) (lf 24337795717)) (node (lf 17062194719) (lf 27702369356) (lf 17062194719) (lf 17062194719)) (node (lf 60132005) (lf 16789066016788) (lf 60132005) (lf 60132005))) (node (node (lf 11565309168772) (lf 14044985595928) (lf 11565309168772) (lf 11565309168772)) (node (lf 6588487181) (lf 55617564) (lf 6588487181) (lf 6588487181)) (node (lf 14651005453) (lf 15347299144724) (lf 14651005453) (lf 14651005453)) (node (lf 62511336) (lf 31180509264) (lf 62511336) (lf 62511336))) (node (node (lf 10876099081) (lf 51211318) (lf 10876099081) (lf 10876099081)) (node (lf 7933291059) (lf 44073000) (lf 7933291059) (lf 7933291059)) (node (lf 61017) (lf 16248993536104) (lf 61017) (lf 61017)) (node (lf 66975467) (lf 8175716430542890) (lf 66975467) (lf 66975467))) (node (node (lf 21649238665) (lf 8949219376785424) (lf 21649238665) (lf 21649238665)) (node (lf 16930540709014) (lf 15417615610934) (lf 16930540709014) (lf 16930540709014)) (node (lf 104091) (lf 16239308101644) (lf 104091) (lf 104091)) (lf 202021))) (node (node (node (lf 68101) (lf 221537) (lf 68101) (lf 68101)) (node (lf 31052353159) (lf 12528165338140) (lf 31052353159) (lf 31052353159)) (node (lf 17070649) (lf 34150087776) (lf 17070649) (lf 17070649)) (node (lf 16267907625) (lf 8597925945964564) (lf 16267907625) (lf 16267907625))) (node (node (lf 7118946179815563) (lf 42766364) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14641547789) (lf 8738252460682270) (lf 14641547789) (lf 14641547789)) (node (lf 106063) (lf 29973569572) (lf 106063) (lf 106063)) (node (lf 13096848487663668) (lf 15964957597732) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 13380115) (lf 83528) (lf 13380115) (lf 13380115)) (node (lf 15718443571) (lf 12392608065580) (lf 15718443571) (lf 15718443571)) (node (lf 126687) (lf 21510516744) (lf 126687) (lf 126687)) (node (lf 33354305) (lf 25253935152) (lf 33354305) (lf 33354305))) (node (node (lf 8194894349) (lf 27418204176) (lf 8194894349) (lf 8194894349)) (node (lf 7664325145) (lf 34139077686) (lf 7664325145) (lf 7664325145)) (node (lf 65119) (lf 18811478028) (lf 65119) (lf 65119)) (lf 213303))) (node (node (node (lf 51714693) (lf 207221) (lf 51714693) (lf 51714693)) (node (lf 7663276581) (lf 14179318126620) (lf 7663276581) (lf 7663276581)) (node (lf 15696548432578) (lf 15343538936844) (lf 15696548432578) (lf 15696548432578)) (node (lf 29152843) (lf 22858985514) (lf 29152843) (lf 29152843))) (node (node (lf 11839114384516) (lf 14040692201502) (lf 11839114384516) (lf 11839114384516)) (node (lf 16243074877580) (lf 41455646) (lf 16243074877580) (lf 16243074877580)) (node (lf 10892384841) (lf 29975146538) (lf 10892384841) (lf 10892384841)) (node (lf 33354359) (lf 8316590553594916) (lf 33354359) (lf 33354359))) (node (node (lf 28628560517) (lf 65095288) (lf 28628560517) (lf 28628560517)) (node (lf 15717386773) (lf 8738255413472308) (lf 15717386773) (lf 15717386773)) (node (lf 31765017) (lf 11700585649160) (lf 31765017) (lf 31765017)) (node (lf 198925) (lf 13081949796408) (lf 198925) (lf 198925))) (node (node (lf 25677872783) (lf 21246262296) (lf 25677872783) (lf 25677872783)) (node (lf 8740173365) (lf 58769466) (lf 8740173365) (lf 8740173365)) (node (lf 58983) (lf 8601223407130636) (lf 58983) (lf 58983)) (lf 220481))) (node (node (node (lf 5509489161) (lf 21915252752) (lf 5509489161) (lf 5509489161)) (node (lf 31182900388) (lf 34124362780) (lf 31182900388) (lf 31182900388)) (node (lf 5912387943877872708) (lf 16247763818508) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62245581) (lf 16791485081650) (lf 62245581) (lf 62245581))) (node (node (lf 27824823947) (lf 26217575468) (lf 27824823947) (lf 27824823947)) (node (lf 29120015) (lf 12529512246312) (lf 29120015) (lf 29120015)) (node (lf 109141) (lf 31733897264) (lf 109141) (lf 109141)) (node (lf 31779385) (lf 8316453383075878) (lf 31779385) (lf 31779385))) (node (node (lf 48050839) (lf 37763088) (lf 48050839) (lf 48050839)) (node (lf 16791892478100) (lf 47222836) (lf 16791892478100) (lf 16791892478100)) (node (lf 63051) (lf 6909211901459464) (lf 63051) (lf 63051)) (node (lf 217369) (lf 13494271379516) (lf 217369) (lf 217369))) (node (node (lf 20003) (lf 24199063576) (lf 20003) (lf 20003)) (node (lf 8740697631) (lf 54041664) (lf 8740697631) (lf 8740697631)) (node (lf 27576869) (lf 15962004807694) (lf 27576869) (lf 27576869)) (lf 215373)))) (node (node (node (node (lf 83589) (lf 221527) (lf 83589) (lf 83589)) (node (lf 30781295237) (lf 39882776) (lf 30781295237) (lf 30781295237)) (node (lf 66682550) (lf 34144844876) (lf 66682550) (lf 66682550)) (node (lf 29150791) (lf 8596276678510612) (lf 29150791) (lf 29150791))) (node (node (lf 3938827) (lf 15419375140888) (lf 3938827) (lf 3938827)) (node (lf 14641550885) (lf 66649116) (lf 14641550885) (lf 14641550885)) (node (lf 5984586550283113484) (lf 29973626916) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 124531) (lf 6626091413294116) (lf 124531) (lf 124531))) (node (node (lf 9575649051678728) (lf 28496930880) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 5516420955041973266) (lf 27424495656) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 48711) (lf 5005819820644360) (lf 48711) (lf 48711)) (node (lf 33349183) (lf 8316591358901290) (lf 33349183) (lf 33349183))) (node (node (lf 14864921996436) (lf 24465402896) (lf 14864921996436) (lf 14864921996436)) (node (lf 8739122741) (lf 24446533686) (lf 8739122741) (lf 8739122741)) (node (lf 25475669) (lf 8174063136557068) (lf 25475669) (lf 25475669)) (lf 214313))) (node (node (node (lf 5511685) (lf 207209) (lf 5511685) (lf 5511685)) (node (lf 15829951136902) (lf 12529507520540) (lf 15829951136902) (lf 15829951136902)) (node (lf 35395) (lf 15346490689544) (lf 35395) (lf 35395)) (node (lf 12674634408300584) (lf 22053675044) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 6047408653) (lf 28505319452) (lf 6047408653) (lf 6047408653)) (node (lf 31855040165) (lf 14589757518878) (lf 31855040165) (lf 31855040165)) (node (lf 6020685853485732934) (lf 15972892200996) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33484564181) (lf 6626916047021092) (lf 33484564181) (lf 33484564181))) (node (node (lf 76309) (lf 53560908) (lf 76309) (lf 76309)) (node (lf 7126927893) (lf 45118508) (lf 7126927893) (lf 7126927893)) (node (lf 126615) (lf 16789062871048) (lf 126615) (lf 126615)) (node (lf 201607) (lf 16792815695920) (lf 201607) (lf 201607))) (node (node (lf 9998691925767180) (lf 33323806736) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 16257413657) (lf 33317486650) (lf 16257413657) (lf 16257413657)) (node (lf 130783) (lf 12938067865612) (lf 130783) (lf 130783)) (lf 201017))) (node (node (node (lf 3936775) (lf 214393) (lf 3936775) (lf 3936775)) (node (lf 14107824677) (lf 24175994908) (lf 14107824677) (lf 14107824677)) (node (lf 8036632797480068) (lf 15346491738124) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 65920747) (lf 15965777612842) (lf 65920747) (lf 65920747))) (node (node (lf 14041895736452) (lf 42810398) (lf 14041895736452) (lf 14041895736452)) (node (lf 29123115) (lf 27690310686) (lf 29123115) (lf 29123115)) (node (lf 10892382737) (lf 29975158826) (lf 10892382737) (lf 10892382737)) (node (lf 65400563) (lf 13078997000230) (lf 65400563) (lf 65400563))) (node (node (lf 14588969297028) (lf 17488084270200) (lf 14588969297028) (lf 14588969297028)) (node (lf 25414690453) (lf 14042952397876) (lf 25414690453) (lf 25414690453)) (node (lf 65389273) (lf 15961199501320) (lf 65389273) (lf 65389273)) (node (lf 213265) (lf 16243057784888) (lf 213265) (lf 213265))) (node (node (lf 7824008820896910) (lf 7892864646271000) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8202775069) (lf 27400376384) (lf 8202775069) (lf 8202775069)) (node (lf 120549) (lf 21512085518) (lf 120549) (lf 120549)) (lf 202053))) (node (node (node (lf 4758337232222555140) (lf 42803216) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 87595) (lf 28476211228) (lf 87595) (lf 87595)) (node (lf 5912387943877871624) (lf 15346492262414) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 122479) (lf 31180509240) (lf 122479) (lf 122479))) (node (node (lf 14175577117830) (lf 51206188) (lf 14175577117830) (lf 14175577117830)) (node (lf 10629947431865358) (lf 22565385256) (lf 10629947431865358) (lf 10629947431865358)) (node (lf 6128983214411523092) (lf 29980392504) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33485089513) (lf 12942094393386) (lf 33485089513) (lf 33485089513))) (node (node (lf 48053911) (lf 8947707548285968) (lf 48053911) (lf 48053911)) (node (lf 8470687283) (lf 7473267276291124) (lf 8470687283) (lf 8470687283)) (node (lf 114397) (lf 15961199517704) (lf 114397) (lf 114397)) (node (lf 215325) (lf 16243057795132) (lf 215325) (lf 215325))) (node (node (lf 85667) (lf 8738251655375896) (lf 85667) (lf 85667)) (node (lf 17062723127) (lf 17072526508096) (lf 17062723127) (lf 17062723127)) (node (lf 30722629) (lf 6697969033705486) (lf 30722629) (lf 30722629)) (lf 213327)))) (node (node (node (node (lf 83591) (lf 221531) (lf 83591) (lf 83591)) (node (lf 8034428933981316) (lf 7473263518194712) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 34141465758) (lf 33340059726) (lf 34141465758) (lf 34141465758)) (node (lf 61198023) (lf 12251945788436) (lf 61198023) (lf 61198023))) (node (node (lf 40704651) (lf 26213891100) (lf 40704651) (lf 40704651)) (node (lf 8200149541) (lf 7892865451577374) (lf 8200149541) (lf 8200149541)) (node (lf 29715958413) (lf 58540088) (lf 29715958413) (lf 29715958413)) (node (lf 64349875) (lf 6626366291203108) (lf 64349875) (lf 64349875))) (node (node (lf 19499129481) (lf 33337176128) (lf 19499129481) (lf 19499129481)) (node (lf 16654588274338) (lf 27692932136) (lf 16654588274338) (lf 16654588274338)) (node (lf 6165082517612825622) (lf 11014210853896) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34291441343) (lf 25248690224) (lf 34291441343) (lf 34291441343))) (node (node (lf 8141339) (lf 37778448) (lf 8141339) (lf 8141339)) (node (lf 8739122713) (lf 47743030) (lf 8739122713) (lf 8739122713)) (node (lf 24422941) (lf 11701114131468) (lf 24422941) (lf 24422941)) (lf 201009))) (node (node (node (lf 18098693) (lf 203117) (lf 18098693) (lf 18098693)) (node (lf 5513169417) (lf 14178781253660) (lf 5513169417) (lf 5513169417)) (node (lf 104131) (lf 29966233608) (lf 104131) (lf 104131)) (node (lf 65393381) (lf 15964972306468) (lf 65393381) (lf 65393381))) (node (node (lf 4830534739116168196) (lf 99868) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 25412586125) (lf 21225308190) (lf 25412586125) (lf 25412586125)) (node (lf 6020685853350202382) (lf 29974097958) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 33484556981) (lf 15964957601828) (lf 33484556981) (lf 33484556981))) (node (node (lf 11422413333) (lf 17070935568468) (lf 11422413333) (lf 11422413333)) (node (lf 8202250773) (lf 27693980716) (lf 8202250773) (lf 8202250773)) (node (lf 23374409) (lf 11288268785672) (lf 23374409) (lf 23374409)) (node (lf 207763) (lf 16793084132400) (lf 207763) (lf 207763))) (node (node (lf 10069198377858070) (lf 17062862796824) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8202774059) (lf 36922) (lf 8202774059) (lf 8202774059)) (node (lf 30257033889) (lf 6909074999375884) (lf 30257033889) (lf 30257033889)) (lf 219451))) (node (node (node (lf 43848327) (lf 201607) (lf 43848327) (lf 43848327)) (node (lf 14105727497) (lf 24444431388) (lf 14105727497) (lf 14105727497)) (node (lf 5876288089845695494) (lf 15348370793484) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61707947) (lf 25274906672) (lf 61707947) (lf 61707947))) (node (node (lf 10611335695) (lf 12392097146920) (lf 10611335695) (lf 10611335695)) (node (lf 16540175) (lf 33327476766) (lf 16540175) (lf 16540175)) (node (lf 13040392721) (lf 58486832) (lf 13040392721) (lf 13040392721)) (node (lf 66973427) (lf 12941557526566) (lf 66973427) (lf 66973427))) (node (node (lf 77335) (lf 20438855696) (lf 77335) (lf 77335)) (node (lf 32930883221) (lf 17478939341876) (lf 32930883221) (lf 32930883221)) (node (lf 47699) (lf 13487288905736) (lf 47699) (lf 47699)) (node (lf 220433) (lf 16793084132408) (lf 220433) (lf 220433))) (node (node (lf 30241275545) (lf 23125317656) (lf 30241275545) (lf 30241275545)) (node (lf 5694805928496355356) (lf 33317490752) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 124651) (lf 6625951021549582) (lf 124651) (lf 124651)) (lf 209223))) (node (node (node (lf 20573393543) (lf 13421544225816) (lf 20573393543) (lf 20573393543)) (node (lf 23130358922) (lf 33317490716) (lf 23130358922) (lf 23130358922)) (node (lf 54368971) (lf 29967806478) (lf 54368971) (lf 54368971)) (node (lf 62772943) (lf 25274916924) (lf 62772943) (lf 62772943))) (node (node (lf 74257) (lf 24470385718) (lf 74257) (lf 74257)) (node (lf 17064489) (lf 44069928) (lf 17064489) (lf 17064489)) (node (lf 32941386389) (lf 15972898492476) (lf 32941386389) (lf 32941386389)) (node (lf 33484826840) (lf 16240641859626) (lf 33484826840) (lf 33484826840))) (node (node (lf 7656974857) (lf 7189176125509648) (lf 7656974857) (lf 7656974857)) (node (lf 5588619561984091158) (lf 30112006196) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 113307) (lf 11014211902476) (lf 113307) (lf 113307)) (node (lf 210207) (lf 8176268870715454) (lf 210207) (lf 210207))) (node (node (lf 5262036981152760836) (lf 39875608) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 16545335) (lf 66649152) (lf 16545335) (lf 16545335)) (node (lf 64344805) (lf 8386818906552334) (lf 64344805) (lf 64344805)) (lf 221519)))) (node (node (node (node (lf 99979) (lf 215393) (lf 99979) (lf 99979)) (node (lf 14437895) (lf 30104666136) (lf 14437895) (lf 14437895)) (node (lf 8740696625) (lf 33341632596) (lf 8740696625) (lf 8740696625)) (node (lf 64868007) (lf 13076581085204) (lf 64868007) (lf 64868007))) (node (node (lf 44899979) (lf 26220194844) (lf 44899979) (lf 44899979)) (node (lf 14645748269) (lf 24200636446) (lf 14645748269) (lf 14645748269)) (node (lf 15145852569740) (lf 31197053032) (lf 15145852569740) (lf 15145852569740)) (node (lf 125557) (lf 8315216164049956) (lf 125557) (lf 125557))) (node (node (lf 19498866824) (lf 99904) (lf 19498866824) (lf 19498866824)) (node (lf 92725) (lf 8952246255009832) (lf 92725) (lf 92725)) (node (lf 126681) (lf 10188757149704) (lf 126681) (lf 126681)) (node (lf 17557083503806) (lf 31165804592) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 15482395) (lf 14175560040464) (lf 15482395) (lf 15482395)) (node (lf 16255315481) (lf 28501911606) (lf 16255315481) (lf 16255315481)) (node (lf 58043085) (lf 8315212942824460) (lf 58043085) (lf 58043085)) (lf 214325))) (node (node (node (lf 43324037) (lf 218023) (lf 43324037) (lf 43324037)) (node (lf 14105727527) (lf 44060700) (lf 14105727527) (lf 14105727527)) (node (lf 5840188786643076100) (lf 29966245896) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 17073763371176) (lf 12941583743014) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 4830535840239196676) (lf 21918941214) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 12942525941900) (lf 15414394388510) (lf 12942525941900) (lf 12942525941900)) (node (lf 15283559959694) (lf 15972892725286) (lf 15283559959694) (lf 15283559959694)) (node (lf 17075377129652) (lf 12941294336036) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 24333593235) (lf 58803808) (lf 24333593235) (lf 24333593235)) (node (lf 15718443541) (lf 34136456236) (lf 15718443541) (lf 15718443541)) (node (lf 31769177) (lf 6626087655197704) (lf 31769177) (lf 31769177)) (node (lf 222127) (lf 16791473516594) (lf 222127) (lf 222127))) (node (node (lf 21650814607) (lf 10878095211544) (lf 21650814607) (lf 21650814607)) (node (lf 5660817894048293914) (lf 17482160576570) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 30257297568) (lf 8597924872222732) (lf 30257297568) (lf 30257297568)) (lf 213313))) (node (node (node (lf 43855495) (lf 217471) (lf 43855495) (lf 43855495)) (node (lf 31317118629) (lf 17479207775260) (lf 31317118629) (lf 31317118629)) (node (lf 14114132549) (lf 15349981412364) (lf 14114132549) (lf 14114132549)) (node (lf 25028547090476) (lf 31717382192) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 27821153931) (lf 14591120418856) (lf 27821153931) (lf 27821153931)) (node (lf 11292175) (lf 24203257896) (lf 11292175) (lf 11292175)) (node (lf 109267) (lf 28371355696) (lf 109267) (lf 109267)) (node (lf 64868023) (lf 6697972254930982) (lf 64868023) (lf 64868023))) (node (node (lf 14433815) (lf 19344144400) (lf 14433815) (lf 14433815)) (node (lf 32930876053) (lf 15417347178548) (lf 32930876053) (lf 32930876053)) (node (lf 63071) (lf 6909074462504968) (lf 63071) (lf 63071)) (node (lf 208149) (lf 8175856285416508) (lf 208149) (lf 208149))) (node (node (lf 30107057304) (lf 7190001832978456) (lf 30107057304) (lf 30107057304)) (node (lf 49637548) (lf 17069842143296) (lf 49637548) (lf 49637548)) (node (lf 117349) (lf 6626363338413070) (lf 117349) (lf 117349)) (lf 216393))) (node (node (node (lf 22722974341) (lf 26212335640) (lf 22722974341) (lf 22722974341)) (node (lf 31451858058) (lf 17482160576540) (lf 31451858058) (lf 31451858058)) (node (lf 105037) (lf 15972886433806) (lf 105037) (lf 105037)) (node (lf 17486886587598) (lf 16792827258940) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 6581132809) (lf 14592999467062) (lf 6581132809) (lf 6581132809)) (node (lf 8737020433) (lf 14178781265960) (lf 8737020433) (lf 8737020433)) (node (lf 8600134121530516) (lf 16247776925758) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 128635) (lf 16240641863722) (lf 128635) (lf 128635))) (node (node (lf 9857679021583368) (lf 23123220496) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 25683644055) (lf 24444433462) (lf 25683644055) (lf 25683644055)) (node (lf 108235) (lf 11703822603276) (lf 108235) (lf 108235)) (lf 218399)) (node (node (lf 5263726381305709572) (lf 14176633782296) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 33324603) (lf 58769480) (lf 33324603) (lf 33324603)) (node (lf 62245573) (lf 21513658388) (lf 62245573) (lf 62245573)) (lf 217429))))) (node (node (node (node (node (lf 69253) (lf 214359) (lf 69253) (lf 69253)) (node (lf 30783394469) (lf 17475181248536) (lf 30783394469) (lf 30783394469)) (node (lf 33324575) (lf 28507678796) (lf 33324575) (lf 33324575)) (node (lf 118375) (lf 6274108103346196) (lf 118375) (lf 118375))) (node (node (lf 11565311005318) (lf 14178129583128) (lf 11565311005318) (lf 11565311005318)) (node (lf 14642600491) (lf 17483234322460) (lf 14642600491) (lf 14642600491)) (node (lf 14649952781) (lf 29969375252) (lf 14649952781) (lf 14649952781)) (node (lf 122092) (lf 32791128144) (lf 122092) (lf 122092))) (node (node (lf 10884489741) (lf 83514) (lf 10884489741) (lf 10884489741)) (node (lf 7933290003) (lf 14178781270056) (lf 7933290003) (lf 7933290003)) (node (lf 45591) (lf 16386432490600) (lf 45591) (lf 45591)) (node (lf 34157225194) (lf 8316453919946794) (lf 34157225194) (lf 34157225194))) (node (node (lf 29167530633) (lf 12526288923664) (lf 29167530633) (lf 29167530633)) (node (lf 16929599868054) (lf 17066889344054) (lf 16929599868054) (lf 16929599868054)) (node (lf 128667) (lf 5992632050796556) (lf 128667) (lf 128667)) (lf 207141))) (node (node (node (lf 5509637) (lf 197987) (lf 5509637) (lf 5509637)) (node (lf 12529537205382) (lf 21225290780) (lf 12529537205382) (lf 12529537205382)) (node (lf 17070641) (lf 34156379256) (lf 17070641) (lf 17070641)) (node (lf 12674634408839208) (lf 8598063384919060) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 72205) (lf 51154972) (lf 72205) (lf 72205)) (node (lf 14645746189) (lf 24469072926) (lf 14645746189) (lf 14645746189)) (node (lf 10892383759) (lf 29973573668) (lf 10892383759) (lf 10892383759)) (node (lf 6705586425683814452) (lf 16239836553252) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 13383187) (lf 99912) (lf 13383187) (lf 13383187)) (node (lf 8201201189) (lf 24204306476) (lf 8201201189) (lf 8201201189)) (node (lf 114327) (lf 12940772145160) (lf 114327) (lf 114327)) (node (lf 33342017) (lf 15968178829360) (lf 33342017) (lf 33342017))) (node (node (lf 9996488740972556) (lf 27686640656) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 16255314457) (lf 18907194) (lf 16255314457) (lf 16255314457)) (node (lf 48671) (lf 15961736372236) (lf 48671) (lf 48671)) (lf 214327))) (node (node (node (lf 43330181) (lf 209269) (lf 43330181) (lf 43330181)) (node (lf 6587435529) (lf 45111324) (lf 6587435529) (lf 6587435529)) (node (lf 14595961226372) (lf 15344344246284) (lf 14595961226372) (lf 14595961226372)) (node (lf 28087851) (lf 12942120613930) (lf 28087851) (lf 28087851))) (node (node (lf 14038137640068) (lf 14044987168798) (lf 14038137640068) (lf 14038137640068)) (node (lf 12867111) (lf 17475986559006) (lf 12867111) (lf 12867111)) (node (lf 13040393805) (lf 15349720840234) (lf 13040393805) (lf 13040393805)) (node (lf 31780407) (lf 6626366559638566) (lf 31780407) (lf 31780407))) (node (node (lf 28635902613) (lf 65073219) (lf 28635902613) (lf 28635902613)) (node (lf 5552520258781471764) (lf 24474840116) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 59093717) (lf 18268315656) (lf 59093717) (lf 59093717)) (node (lf 203021) (lf 13494268229688) (lf 203021) (lf 203021))) (node (node (lf 25677346447) (lf 6415121007530008) (lf 25677346447) (lf 25677346447)) (node (lf 8740173357) (lf 65073210) (lf 8740173357) (lf 8740173357)) (node (lf 58987) (lf 11015017736206) (lf 58987) (lf 58987)) (lf 222127))) (node (node (node (lf 9804456457) (lf 26210220048) (lf 9804456457) (lf 9804456457)) (node (lf 15965644998792) (lf 18907164) (lf 15965644998792) (lf 15965644998792)) (node (lf 5911824443228325896) (lf 16385202773004) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62245549) (lf 25274906680) (lf 62245549) (lf 62245549))) (node (node (lf 27824823943) (lf 14591657289772) (lf 27824823943) (lf 27824823943)) (node (lf 29130279) (lf 7893828866436136) (lf 29130279) (lf 29130279)) (node (lf 15725791765) (lf 32002333744) (lf 15725791765) (lf 15725791765)) (node (lf 16271069753) (lf 8386822127777830) (lf 16271069753) (lf 16271069753))) (node (node (lf 41758355) (lf 17474107488272) (lf 41758355) (lf 41758355)) (node (lf 8597930391455892) (lf 17478939349044) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 38427) (lf 13074975194120) (lf 38427) (lf 38427)) (node (lf 220441) (lf 8176268602279996) (lf 220441) (lf 220441))) (node (node (lf 22051) (lf 12527362665496) (lf 22051) (lf 22051)) (node (lf 17062723131) (lf 15421642156096) (lf 17062723131) (lf 17062723131)) (node (lf 30726757) (lf 6626913094231054) (lf 30726757) (lf 30726757)) (lf 216397)))) (node (node (node (node (lf 99973) (lf 210267) (lf 99973) (lf 99973)) (node (lf 6345029317903492) (lf 17475181252632) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 34141465758) (lf 28508203086) (lf 34141465758) (lf 34141465758)) (node (lf 27037223) (lf 6626089265810452) (lf 27037223) (lf 27037223))) (node (node (lf 11278859) (lf 42807320) (lf 11278859) (lf 11278859)) (node (lf 8199099917) (lf 11566093717534) (lf 8199099917) (lf 8199099917)) (node (lf 31863445189) (lf 29974151206) (lf 31863445189) (lf 31863445189)) (node (lf 30729779) (lf 11429465836580) (lf 30729779) (lf 30729779))) (node (node (lf 9575653213215756) (lf 28505319488) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32662973107) (lf 7473265665678376) (lf 32662973107) (lf 32662973107)) (node (lf 60999) (lf 9638992943112) (lf 60999) (lf 60999)) (node (lf 6885977045520137278) (lf 8598066337709098) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14863981684872) (lf 19344159760) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664855577) (lf 14043220836406) (lf 7664855577) (lf 7664855577)) (node (lf 25475661) (lf 8314800625960972) (lf 25475661) (lf 25475661)) (lf 197931))) (node (node (node (lf 9705989) (lf 209257) (lf 9705989) (lf 9705989)) (node (lf 86569) (lf 22565376028) (lf 86569) (lf 86569)) (node (lf 36419) (lf 15346759126024) (lf 36419) (lf 36419)) (node (lf 65393383) (lf 12254120535076) (lf 65393383) (lf 65393383))) (node (node (lf 10342375949) (lf 17948) (lf 10342375949) (lf 10342375949)) (node (lf 25412589197) (lf 17063668118558) (lf 25412589197) (lf 25412589197)) (node (lf 6020121941324106766) (lf 16385209064484) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33484564149) (lf 8597240898675748) (lf 33484564149) (lf 33484564149))) (node (node (lf 11416119827) (lf 53577292) (lf 11416119827) (lf 11416119827)) (node (lf 15717393957) (lf 45121580) (lf 15717393957) (lf 15717393957)) (node (lf 8670640303869078) (lf 5851894024521736) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 203659) (lf 13494536666160) (lf 203659) (lf 203659))) (node (node (lf 9998691925764108) (lf 34129116176) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 16255308313) (lf 32826) (lf 16255308313) (lf 16255308313)) (node (lf 114335) (lf 18811482124) (lf 114335) (lf 114335)) (lf 210235))) (node (node (node (lf 10228231) (lf 215971) (lf 10228231) (lf 10228231)) (node (lf 14103628297) (lf 17066620905500) (lf 14103628297) (lf 14103628297)) (node (lf 101959) (lf 15346760174604) (lf 101959) (lf 101959)) (node (lf 62772939) (lf 16240655521834) (lf 62772939) (lf 62772939))) (node (node (lf 14041896524420) (lf 51199006) (lf 14041896524420) (lf 14041896524420)) (node (lf 16540199) (lf 8951007962242078) (lf 16540199) (lf 16540199)) (node (lf 13040393745) (lf 16385210637354) (lf 13040393745) (lf 13040393745)) (node (lf 66974455) (lf 22301138982) (lf 66974455) (lf 66974455))) (node (node (lf 14592728181394) (lf 66668158) (lf 14592728181394) (lf 14592728181394)) (node (lf 32932981427) (lf 14180391875636) (lf 32932981427) (lf 32932981427)) (node (lf 59093657) (lf 12250341467144) (lf 59093657) (lf 59093657)) (node (lf 215313) (lf 16380497262648) (lf 215313) (lf 215313))) (node (node (lf 7824008820894862) (lf 8737289582694424) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8202770973) (lf 27669336128) (lf 8202770973) (lf 8202770973)) (node (lf 124645) (lf 12940773718030) (lf 124645) (lf 124645)) (lf 204101))) (node (node (node (lf 4758337233296296964) (lf 51191824) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 15489579) (lf 30089969692) (lf 15489579) (lf 15489579)) (node (lf 104011) (lf 15346760698894) (lf 104011) (lf 104011)) (node (lf 17074804303) (lf 32791128120) (lf 17074804303) (lf 17074804303))) (node (node (lf 14177456430730) (lf 17068649934900) (lf 14177456430730) (lf 14177456430730)) (node (lf 10633247845796878) (lf 14041341785128) (lf 10633247845796878) (lf 10633247845796878)) (node (lf 32941388501) (lf 31197024312) (lf 32941388501) (lf 32941388501)) (node (lf 33484559065) (lf 13079533871146) (lf 33484559065) (lf 33484559065))) (node (node (lf 48049799) (lf 6415119933788176) (lf 48049799) (lf 48049799)) (node (lf 7664854567) (lf 7895479744502836) (lf 7664854567) (lf 7664854567)) (node (lf 113363) (lf 16236078473224) (lf 113363) (lf 113363)) (node (lf 217373) (lf 8600954971672636) (lf 217373) (lf 217373))) (node (node (lf 87715) (lf 24467500056) (lf 87715) (lf 87715)) (node (lf 17071647) (lf 58769472) (lf 17071647) (lf 17071647)) (node (lf 30722597) (lf 6909075267811342) (lf 30722597) (lf 30722597)) (lf 215375)))) (node (node (node (node (lf 99975) (lf 207763) (lf 99975) (lf 99975)) (node (lf 8034429470852228) (lf 27688737816) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8740698681) (lf 34145369166) (lf 8740698681) (lf 8740698681)) (node (lf 61197991) (lf 6626913899537428) (lf 61197991) (lf 61197991))) (node (node (lf 44898955) (lf 23128201244) (lf 44898955) (lf 44898955)) (node (lf 6588484109) (lf 22590017566) (lf 6588484109) (lf 6588484109)) (node (lf 31863442061) (lf 28369305660) (lf 31863442061) (lf 31863442061)) (node (lf 64874163) (lf 6696735035905060) (lf 64874163) (lf 64874163))) (node (node (lf 21647138445) (lf 32803) (lf 21647138445) (lf 21647138445)) (node (lf 8527149196461202) (lf 28498241576) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 111315) (lf 9776431897608) (lf 111315) (lf 111315)) (node (lf 34290392767) (lf 25517649968) (lf 34290392767) (lf 34290392767))) (node (node (lf 7616019) (lf 17474107503632) (lf 7616019) (lf 7616019)) (node (lf 16257413687) (lf 47747126) (lf 16257413687) (lf 16257413687)) (node (lf 24418845) (lf 11701116228620) (lf 24418845) (lf 24418845)) (lf 203057))) (node (node (node (lf 18106885) (lf 207213) (lf 18106885) (lf 18106885)) (node (lf 14103629349) (lf 14591099686940) (lf 14103629349) (lf 14103629349)) (node (lf 100933) (lf 15349711927304) (lf 100933) (lf 100933)) (node (lf 61196969) (lf 16789606033444) (lf 61196969) (lf 61196969))) (node (node (lf 4830535838627795972) (lf 11566791020574) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31859235493) (lf 14039999610910) (lf 31859235493) (lf 31859235493)) (node (lf 32132404879) (lf 14525086070822) (lf 32132404879) (lf 32132404879)) (node (lf 33484548789) (lf 16789594468388) (lf 33484548789) (lf 33484548789))) (node (node (lf 11416119813) (lf 55658068) (lf 11416119813) (lf 11416119813)) (node (lf 15719494197) (lf 28499290156) (lf 15719494197) (lf 15719494197)) (node (lf 31765077) (lf 8174062599686152) (lf 31765077) (lf 31765077)) (node (lf 208131) (lf 26327681072) (lf 208131) (lf 208131))) (node (node (lf 10069198377858062) (lf 39860248) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8471209515) (lf 34124369978) (lf 8471209515) (lf 8471209515)) (node (lf 30257297624) (lf 12938073110540) (lf 30257297624) (lf 30257297624)) (lf 198973))) (node (node (node (lf 52236935) (lf 213919) (lf 52236935) (lf 52236935)) (node (lf 14107824649) (lf 14592978742300) (lf 14107824649) (lf 14107824649)) (node (lf 60661447) (lf 29967282188) (lf 60661447) (lf 60661447)) (node (lf 121453) (lf 25543343152) (lf 121453) (lf 121453))) (node (node (lf 20718095) (lf 22591337512) (lf 20718095) (lf 20718095)) (node (lf 29130289) (lf 34132786206) (lf 29130289) (lf 29130289)) (node (lf 13040390673) (lf 28369254448) (lf 13040390673) (lf 13040390673)) (node (lf 64874167) (lf 13078997004326) (lf 64874167) (lf 64874167))) (node (node (lf 6565395) (lf 8947295231422480) (lf 6565395) (lf 6565395)) (node (lf 25414683285) (lf 24178098228) (lf 25414683285) (lf 25414683285)) (node (lf 47691) (lf 18274611208) (lf 47691) (lf 47691)) (node (lf 198933) (lf 26327681080) (lf 198933) (lf 198933))) (node (node (lf 30241275537) (lf 6415945641256984) (lf 30241275537) (lf 30241275537)) (node (lf 49637548) (lf 36928) (lf 49637548) (lf 49637548)) (node (lf 120515) (lf 11426506755086) (lf 120515) (lf 120515)) (lf 211273))) (node (node (node (lf 22720877191) (lf 11566789447704) (lf 22720877191) (lf 22720877191)) (node (lf 31452124834) (lf 36892) (lf 31452124834) (lf 31452124834)) (node (lf 61710027) (lf 15349713500174) (lf 61710027) (lf 61710027)) (node (lf 66969319) (lf 15968193531964) (lf 66969319) (lf 66969319))) (node (node (lf 2285640201) (lf 26220196918) (lf 2285640201) (lf 2285640201)) (node (lf 12866065) (lf 17477328729128) (lf 12866065) (lf 12866065)) (node (lf 32939281045) (lf 16247776401468) (lf 32939281045) (lf 32939281045)) (node (lf 17144231350488) (lf 16790399770666) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 9855475836790792) (lf 7259544870211600) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 5588619149531696150) (lf 8952247865622580) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 114379) (lf 9776968768524) (lf 114379) (lf 114379)) (node (lf 213279) (lf 15968447275070) (lf 213279) (lf 213279))) (node (node (lf 5263726381306497570) (lf 17475181245464) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8471211551) (lf 53516360) (lf 8471211551) (lf 8471211551)) (node (lf 61196997) (lf 13075780500494) (lf 61196997) (lf 61196997)) (lf 211285)))) (node (node (node (node (lf 83603) (lf 217441) (lf 83603) (lf 83603)) (node (lf 5299825683971458054) (lf 33325903896) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17071673) (lf 34146942036) (lf 17071673) (lf 17071673)) (node (lf 60657319) (lf 16787446984724) (lf 60657319) (lf 60657319))) (node (node (lf 53288587) (lf 42759196) (lf 53288587) (lf 53288587)) (node (lf 14642600461) (lf 8949221255833630) (lf 14642600461) (lf 14642600461)) (node (lf 16245364197516) (lf 32002359406) (lf 16245364197516) (lf 16245364197516)) (node (lf 15733664309) (lf 12941289087012) (lf 15733664309) (lf 15733664309))) (node (node (lf 21512920204) (lf 34142485568) (lf 21512920204) (lf 21512920204)) (node (lf 8202250803) (lf 33330098216) (lf 8202250803) (lf 8202250803)) (node (lf 111255) (lf 11703821554696) (lf 111255) (lf 111255)) (node (lf 17556546632894) (lf 32779563056) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 41760403) (lf 17061789073424) (lf 41760403) (lf 41760403)) (node (lf 8739121705) (lf 30112530486) (lf 8739121705) (lf 8739121705)) (node (lf 30122813644) (lf 18805186572) (lf 30122813644) (lf 30122813644)) (lf 219445))) (node (node (node (lf 51712645) (lf 199029) (lf 51712645) (lf 51712645)) (node (lf 7661178377) (lf 17477328719900) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336398889988) (lf 15972884860936) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120427) (lf 13079022697510) (lf 120427) (lf 120427))) (node (node (lf 23257750155) (lf 26213908510) (lf 23257750155) (lf 23257750155)) (node (lf 16243074880676) (lf 17063668121630) (lf 16243074880676) (lf 16243074880676)) (node (lf 16385086166158) (lf 16247770634278) (lf 16385086166158) (lf 16385086166158)) (node (lf 17075377121460) (lf 8175715625236516) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 28628560531) (lf 58769475) (lf 28628560531) (lf 28628560531)) (node (lf 8201194005) (lf 12531120761908) (lf 8201194005) (lf 8201194005)) (node (lf 25473561) (lf 11425707740168) (lf 25473561) (lf 25473561)) (node (lf 201993) (lf 6697973865543730) (lf 201993) (lf 201993))) (node (node (lf 25677872795) (lf 10878097308696) (lf 25677872795) (lf 25677872795)) (node (lf 5660817894048289818) (lf 17070110579770) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 30257295520) (lf 13075512065036) (lf 30257295520) (lf 30257295520)) (lf 215361))) (node (node (node (lf 52252295) (lf 219519) (lf 52252295) (lf 52252295)) (node (lf 31317118601) (lf 16806940) (lf 31317118601) (lf 31317118601)) (node (lf 10890807817) (lf 15350786721804) (lf 10890807817) (lf 10890807817)) (node (lf 25028545517612) (lf 32791128112) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 21378702983) (lf 15419379335208) (lf 21378702983) (lf 21378702983)) (node (lf 29120039) (lf 8949222598010920) (lf 29120039) (lf 29120039)) (node (lf 108227) (lf 29981968432) (lf 108227) (lf 108227)) (node (lf 8953906156129462) (lf 6909078489036838) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 14429703) (lf 19346241552) (lf 14429703) (lf 14429703)) (node (lf 12943601780884) (lf 17066620911668) (lf 12943601780884) (lf 12943601780884)) (node (lf 42571) (lf 12937536239624) (lf 42571) (lf 42571)) (node (lf 211225) (lf 8316593774820412) (lf 211225) (lf 211225))) (node (node (lf 30107057296) (lf 7260370577680408) (lf 30107057296) (lf 30107057296)) (node (lf 97855) (lf 53516352) (lf 97855) (lf 97855)) (node (lf 28627557) (lf 19073622030) (lf 28627557) (lf 28627557)) (lf 209227))) (node (node (node (lf 22722978441) (lf 21917372440) (lf 22722978441) (lf 22722978441)) (node (lf 88621) (lf 17070110579740) (lf 88621) (lf 88621)) (node (lf 10891859469) (lf 16247764342798) (lf 10891859469) (lf 10891859469)) (node (lf 62773993) (lf 15968461967422) (lf 62773993) (lf 62773993))) (node (node (lf 10876100105) (lf 14594749278262) (lf 10876100105) (lf 10876100105)) (node (lf 8737018385) (lf 14591099699240) (lf 8737018385) (lf 8737018385)) (node (lf 8599858840176788) (lf 16385215880254) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33355371) (lf 6697972791801898) (lf 33355371) (lf 33355371))) (node (node (lf 9857679021582344) (lf 12388849969168) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 33201942183) (lf 24446530614) (lf 33201942183) (lf 33201942183)) (node (lf 128723) (lf 21511561228) (lf 128723) (lf 128723)) (lf 220447)) (node (node (lf 24338846373) (lf 14588952215576) (lf 24338846373) (lf 24338846373)) (node (lf 17062196767) (lf 65073224) (lf 17062196767) (lf 17062196767)) (node (lf 62245541) (lf 12253580518420) (lf 62245541) (lf 62245541)) (lf 218453))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226c4fe6a5889a6b7853e1439a26249da8a04b8419226c4fe41b9a3a01283d62499a26021842e1ac86966b99a9e6ab889a41d88fa24b9ad62f68e622205077021819a04b81266a29a361659a95226c9ca2739ad6218892e22648832168bda273888141bc3d602386ae10b492713f9a96142906e6a2491f249891e2c4506f32583d613b50633958f321854f9f4298f313b3c2fa39ece7a3b34f9b2c189413adceb64224c133208c1232c8b9241890a64134f9321888993acc0be2974e933728d493a2cf9e41d9085398c24a34783d23e48f9e3958e623cc8eb24218616353873a09d4e6b02c8455154d0aa3ca417705d9a960f58e6a69f8552115802202c9f1668d85b26b84e6b6a583d616985a218bdae268d813a7c545536a583d62e88c3613e9ae204e85b268d441b0f584e905dda8a6a59f66165817602c9a3505dda8a6a583d67d9859a1158c366b8404b0f5863a7e6804a18b8e8a13f841a10a80161549ae605d9fa6156856e6a79a8a1da9abd154c63a18b83d6106842a0239a3a0058e8a19886866a79abe18985527fb441b3a28c066b9841a689856a7f8441b3a284fe18b8bfe39a9ade3019ae63a4841a2ee8b9618e9fd26b5885a0f580622438cb641a8e5e3e688827d989ca273845668e80260a84e8b18b863a6a583d6108841e2ff80866b78e8a41b462f18e83d618b9aae7fe9a9e7e59ae619e9f8d18bdaae7f29a9e18b863a0f59fd66b9867a68e82527fb86257f5c62e7f29a9e18e83d634a9fee18a5fcb7e6862e0129a8a1da9abe15b9f667edc4ba345462f1549abe18b9ffe6a7507339c907118bdfb6094862d7edc63a0f59fe53c5d0a63c55f9b18e83d60f383d26a29a9e6ab9f9a1549abe19a866e68e9ae60949fa57e6c3d26a7863a0f59f9a7e3da3a02382527fc4e6b05d906e39a9ae5012c63a6a583d67f2804a13f84221078bfe0219ade3a2c53e689404b18e9fca0f5804a2ff842210a856e0239abe18bdfd668e404b18e9fca7f49ad621683d66b781766b98bce3a4906e39a9a8a18b842a01280860239a2668e811e2438e8a7ed84e518bdfca05d9ae641b8e6a6a28e926b78bce18e9fd26b583d62e79f8e689856a6af86561a19a9e68e9fee18b5f8f047890e7e384e57f4c3d60258c0a10a506f05d9ae618e83d6107808e7f49a393a4c1766b99ade18e83d631f8c866a28e6a107801213c4e6b1549fe105ddade18e83d6301842210a804a02180960239a266b59a3a05d8c867f641776b78bd2243885a32d906a41b8e5e39a8f9a3a4888209c81760479fdb7f69a897f2dfca6a7a00213f9aae7fec63a0f586461929a3a7fe9ae5800dfca6a7863a0f59ffe6a29f6612e9aae6b6863e191864a6af9a3a6b9808e301842e15a856e6899ade0478bbe32184e63c78e564188cb623e890e7d49ad57ffdaae18e83d618f86461929abe68e9ae61549ffb0238c0610b5ff72789feb2978c3321980b625c8c3222d5fcb18e83d67f29a3a02382527fa9ff310b8b9e18c5fe37f89abd7fbda8a7fb9a957fadfea6a29fca68e825218e9a960f586267fbdf6616486f66b35feb7f29a3a094863a0f585526af9fe77e99ae67f8c66e6ab5fdf0b787117f2dfca6a29f9a7f6c5526af9fd719a9aad7e6c3d618e9f997f4c67a6ab5fcb7f29aae13f84da19a9abe15a856e6899ade0478c861398f1e39590627d984ba6b68bbe7f3ccb623e890e7f19ad57f2daae19e9ae618e9f970f59f957e2c3d61a59f897f1c8620258c0a2245fc327289ce6b59fbf218809630288957eecc9613d4eb739a8eb57edd0a63c75fb300884f1251ca3e1c4493f2518ae224f5faf40b8e913a3ce8e7ead0923e65fa734a86317e8c3d60258c0a1095f9f3749aad3c2d0923c25f9b6ab864619e9a9e6b99f973018d2a18c801610b4e8b3a28f9205d82722205f9332884f17e3ccb63c790a64185f8b189862a0058b9e10b5f872cc8a8e2dc5f833a59f7f42d8ee9078ca2a3bc909e40341df0778022078538f1d5872e1d6938d7dec7361d793cd7ddcd2a2fa8d757dcc13a32584f97dbcc363248cf97dacb5238c8b0625d4fbb41e8fb97d9da7e6a5858e6a25f632d489ba2a38a5d7c9cb522a68b7566fcb527c959bb66f99ba29758b762d98ba2975f5f18d8baa13e5f5b7c083a27d5c3420115f5321889ee30088997d2c1a67d25f4f3278c9a2c45f4b06b9385316d036315d0ae3fc4b833168b823155f472ca89d67d0c3527cfcff67ced09e3b65f372c883522d99f333b590ae40d5f2f1e887462154fe7238891539dce763f95f2b0a3831d7c9c8ea25e5f232d48b362db5f1f34c86317c6da726a384826a65f1732884f97c4c2fa7c3ceea42d8ebd7c2caa20c85f073be904642f43270cd879a1de43130c98a3e0c45f030b3833e0e85eff2d3832a4f656bf18286e95a2c60a1e2868d4f6c7d604c53c74f1968a5c9871e5af53c750193da1c693c55a2c7421ca968904cc2ba0da412b04a81322c4462f094862d7bec3c60fc5ef7020818d) (ReplayFast.packedGroup 6 0x3aa5fbb7fd8e9d3f5d0b63f542ff0f79fb90bbc2fe28382ed825c8068164b772d483aa2dd60933789fee591608f3d18f75822cad22ac8355821dff63df60832838a0a1bc607f26c8a6e09c8d462ca89d981ec15e264821d81dcc4a2a080d2228899a235607317aa06f1f4885581aca3e2968de9819c5ea78a601b29ca019817c2c22d783a60e483220c681b68175f1b17a9ca5768dda212b9f19818c43617b9d99817c27a80d605b10d86f13c9d07a3c95f3b09983553b1df9e0bd42932cb815e3b19f3a0d442830a4828201160570cd879a0988355814c15e0d4604f23a8b111c1c2722ca8d4661e47031c08a5a1c1604b2ca82660ac9a7d811c2ca810ca960c6603f2d48b756b8caea2b69ae180ecb522de603703c80ea01160331ba877a80bcf4a3d8d0ae3d8602b26c88722744f4742d8f452ddca9e2dd500742d900628a602736a8db22ed60231939c613e2cf8e3e250bb42e8fe341e8fe1807c0ce0be601b09982f55afcd8e1c896bd805c60a0c960133698de9803ca220bc600b2fc8421801ca7626b8b6524cc9ba24c4eff3e38efd800dcce73e86767195fff3bc86ea3d3d09e3d35ffb40e9ff74278ec57d4cda23668bb5420d0924205ae72d0833a2d9903242d82b21fd9ae53badf523ba5ff33828e062ed5fef2708e0634d5fe72d089a22d95fe31729e5527ec9ba2ce89f97f6c9ba27e5fd73e1908a0db5fcf734884672b5fcb053835927cc9ba27c504341190417f0c2521895fb70cd87920d55fb30d59f9f3b58ec17e6c32a0ac8fa20da5f977c382f5044c2b26a5410f043800e044564731a96457e4c8121c25f8f3578d6a2ed5f8b099987b26c98797e1c60a79f5f6b3399f6733b8bb57d7caa20c65f5342d90316b9ceea0da5ae30b68395472caa247243430d081b60e44ff31d08ff169fca7226c9a7d6b7d0426b6d0463e14ff326c8a720ac826a0bd8ebe3b090b642b8eea3fc836a2ad89d942cd0b642c5aaf07b83516a5cb4e1f2833a0da5a8b3fc8fb342b8fb13fdd09e3fd5a7f27682f668ecff242b8ec168dcff242b8eed61ec9da595cff64278eda0d5564b3088e31591cd9e2d68c5e2ed8e0a3398e31472c2ca0c6508f26e8d667d38bb5422d0463be4ed742b8ed5421ceea42d8f7541dc2ca36d8709418c32a7bf8fa30d58f6f3ba90b63b44f5b2d49f853d5cd9e3cdcd6e3ccca9237a4f2329f8b650fcc06e0fc4f1f1d68a8a0be4c3f04b9f9130ecc3e30e8a5d39ccdb638d4e5f020819918bc12e06243cf0f39f6618b9a360f39a7e6a583e204e9f161699ae118bc3ce69f85a26a543cf6a5862e6b386f60f344f7325812e15984f518bda9618b85926a245531548f0518bda960f885ae16a862d396c1422c444e71a78de5067c3e2139419706580120674e572a8831d346cc363289fb211646ab0f886a92f0cc0235e4b8f28d8a3a7da46ab09486aa7e949332cc89f9249c3e21bd86367d78ba60088459248c00e074489b40b8fa11eac92224c8b111d8c85a273887d0f3c3e20f384e700880321168ba618d43cf0f884e6116802602c863668d8baa16583cd139cba230d84fa6b8859a6a244e30f18bde1a083ed106cc8232c43cf13e9a8905dccc62ed405b0249f51012cbc205d889a12e9ada6ab841a6a2805a117804a24986d67fb9a9e39c83ce1da84e26af856e15a9ade6898bbe13987623d68e5a4199fcd139c17622684ba7e79ad90f3ce7210689267fb9a9e2269a8a6a585926b386fe1be86d61659a361669ae205d8bc20ff840612e9ada6ab83ce016845e012987661e84e62e38c861849ade3cc856e15c8e566af9a263d58f6e1d887aa3708dce0d29ae668e9ff636144e739c841a2499fee6a786d605d8bc20ff840622684ba6b69aae6a283ce016845e012906215c9a2604784e63c78f223958e5e3d58f361d886123708dce3468d7a6b9506305d9fb62264e736a588526ab4df739c908d379cde628e8df52f0c41a6a29a9642290766af889a6ab9a964219a9e24986d62f088524724bc31069a8a0f3804a1ab86b268e9ae60928d1e4188bc1472c05a01296492f0c1762269aae12e9ada3738bc2012907e7f08d4d421c6f67e25077226908647290766b34927226841a6a29a960f58925472c41a6a285926a550874219a961069a8a6a7876a1649ace05d889a12e841a6a29a960f5859a1659ae268d8c3602c845a1bf8d1601691ca2268c3605d840e12e9ada6ab83d63248bb637496563578de5421c41a6a2805a01290866a7876a59150876a5841a6a29086422c5926b3508722690771069a8a6a583d61bd892716685966b89a3630d80b2116489b7d9841b2269a960f5841a04e9a3616c9ae232884ed106c41a226c176156892604e889a7ed9a7d249c55a0f59f16343489b6a585a268d405b6a5805a2ff9ade1439a8a2e684fe0f5853e689812e13c405b13f9a960f5805a6af8536141853a6899a8a6b7812e7ee405b13f9a9641b9a3a226805a01a9a266b590766b7850e249507724b9075)) (q (ReplayFast.packedGroup 6 0x239800931ccc722ed62373028f9188cc6be7dd86d140fcfe240f622f0b08321889e226276622b832a227315a22340d8b65887ca22257621b1fb833a85762172b38365884c0aa132620f2048395882c86e24562071ffa109880c08a22461ff7fd90b587ecc7637961f722881aa87d90b5836e0da27661f73ed88d5803cfb623348db23688d6273a00d7e4c2da36d9f9187cc86e09689f587bca220be61eb1118dba31061e736d881239061e30298101877cd6e37a61db38d8e321ef8cda0dc8962875cfe23bd61d32b38915873c08206261cb68e82ed871cdae1878d35870ca2a3ee88d586fcbb686ec8ee33a897586dc07604061b32369a8b6a289d142dcef23f790b586bc86e24f496f7d3896e23d61ab0ad873a0be61a7228895d868c04a135619f01f888d866cbf637b61972958979864c126066618f2a68b6d862ca362db618721ca0ca244a1833f38ff9847cb2621ca11e832617f0b3804585ec3ee3c4901e31361773008891361c8ea25d4d7f3618b9e35f61732a68b7d154defa154860185bc8e2257616b2b3895d859c2ce09561636a288cd853d0063fb613f2cb826680688727e2501b3999019836da3a0bc5fdf1109fdd835cb322a38b6d82cc096302842d825c8e225660072c8a1597feca5237c5f9b02488917e2da3a8325f7b2948ded7d6ccae3415f472fb88897cdcda637b5f2b1cc9ff96b9c07601f89f50b7c2de02bc0ae297568b22189f1423cd5a42350b72d1a14d09fca9609f50af2a8a12542ae0d283650a72caa0b1427cb4e7e6509b2ca9f89398c64a39850932d79f5941ec9b27d150672d09f35417ca6a8355053365a095413ca7e6b94ff32d38ff1411c71a5a2502f1a1a13d40acb4280143f32f883f1346c3de34650271d59f793e3ca967ca436f2d3836d185c3d218546130f48611186c3d2186487b216887921fc85a21f43ef0f183ed0fec3c60fe495f2d1895d276c9b227649d326c89d10ddcb4e0dd43672d383650dccb4e0dc4e1f2d28e1d25acb4625a49672d18965256cb4625649632d189610fdc3c60fd43eb0f183e93d0cf8e3d04fab4118fa93a9d0463a94ee34118ee139fd09239f4f9742a8f953c1d0aa3c1502342a90653f3d07a3f34ea341e8ea13efd09e3ef4f1b4278f19404d09e4264f3b4278f39403d0ae4034fc742b8fc53dcd0b64044f5f42d8f5d239cf7223948ab3dc88a9407cf724174fa73dc8fa53a0d02e3a04b93429904e2e4501b4148b912b5d02a2b550174098ad5404d01e2b5500f4088ad528ad01228a500b4068a293efd00e28a4fab4058a2939bd00a28a48e73ef88e522acfaa22a400b39b800910fc3ca10f615f0ae836b2d38369856ca7e2d9cb422d953db2d393d9592cb5a59260e32a8a0e17f0c3e27f0488301a888139ac3da39a4c3f0f78c3d7dcc3de7dc5fa70f89fa57c7c3e27c75f170f79f1510bc3d610b442b0f58429222c8622224897218889534dc9c234d42572718255108c3d610844270f58425107c3d6107445b0f6845913ac3de13a4b732d48b71115c3da11544530f68451113c3da1134a0326e8a0127dc9ba27d49ff26e89fd23dc86a23d488f218888d224c862224497b2d589792dfcb522df48b721988b513ec3de13e44ef0f784ed13cc3de13c497f2d5897d25dcb5625d49832d58981261cb562614e432d68e4138ccb5a38c4e3b2d68e3969ac04a69a5a9f0f39a9d18cc3e218c46370f88635189c3e2189462b0f88629855c2ca7c2439f2d7839d0e4cb5e0e443972d783950e6cb5e0e64e372d68e3538fcb5a38f5fef36a9fed13dc3de13d5f032d79f01835c9a683561533828e0633b96467e38de50e8cb5e0e8614f0d98ace2575ffb0ad8f2329f8b420be9ffa3c8614b23a89416b8c8126b861470ad86f1592cdb2592614331188d984fc67a1a29d6184ecdea37ca137356964509fc31a0c8827e80d43432d7834184ccd9e37c4fd34118fd184bcd3a3794fb32288fe62338fb23f1612b0b2831d849cd9e37a8df23579645848cd3a37a611f6a288c9846c1b606f8045845dfb20bb611323a8b3624d610f0a3a045842cb4e0ac8369841cb2a0999fb5840c99682f600b0f5a0097c4ca860359f113edd09e3ed49d726c82667ed9f3e27560ff035875283c60fb215a0860be5adb2a182f93becefa6b6885583de0c22155fd717a8b467f54ee73e38ee583ccb2a09982ee7e79fb583bcf7621560eb3118d117f5c1b27f560e71ad831981cc72681c60e33698df1837ce021fca0152decb520eb8b79836cb5a33d8e3238e8db620560d731280d221c88d939ccb5e2048e71834cb5e33d81c638c8a5226060cf3f58fad832c9b227560c705783592dbcb522db5a7f0999a7d830ced63de5fd77f5885582fc8a223560bb3f58e95814cb2e814587b2ca987982dcaa237a60b309c987982bcd9e37a60ab09c8355829cef23d386f1399c00a40b8e65828c2b20bd609f053823904ccb4e2028131826cb4e20081313a6ced63a64fff4118ffd3aacf8e) (ReplayFast.packedGroup 6 0x64f998e0ef8186662999a211a43358095fa26395f590bc5a265841d702981d54bacb562d492f24bb898e4ba5ef3263961964fd98615598a5625c3fe62585566489926166993e649859616398d66479e7330d8e6979ac05e0fa5e1f2d58b5e7875e232d58b5e16485aa6679902787c13a02c81e51b9c6e667799aa124994d77bcaa237c595b19a867276146e71b999c612699491b9c48a1299959171c6e679a9dee1719e711b9c6e67bc859a78746e716485ae78846e31b98a261b84e8f2a8810905ac13a13c4063018887a3a381697bec0527be642b02f80b225e64270179ef9755dfc6224807e135488301388be22080da70acfa63a152574959c2a19f9d55495c6521939c11494d2564948045908ca5a38c8e3630d86fa11646ef01c822a1bb641f33c88ae25d641b2fb807e2255d4b2a8828e27e9d4a27f62c3264a2c1866cbe68664c132ef8c11281ca062888b663ba8369905cd8e3128dd58e5ca9603c828a0c55de76d09d3e1529e5175ac4ee13e812e1625d4b36982ca748cdee0c79d1701f8bee2245a731558086066480710d880676b5a6f69c9d6a748847e69b5a7369c84661259a8169cdab211a9db5698c9a28e55a5f698849211e84aa6975a63698849e11b9a71698dd166985b5775485426d55d3704b8923248818d6d3db4e7829d7e1409e4d6d3db4e141852a74d5b4f75285127795b1b6c69d7e6dc852e7935b1b9059b4e14a9b19905c54214d9d49904c6d20948635903c46e11e9d3d6e0e40e9049e1a1479b81904c5221539b35903debe77f85266d9640b2ff8425889ca668896343299a341901c79a429640305782258ffcc06108469335186918d3e34e3bb62237cc83593d0ced6888469381f82724008f421a463fb32884ed745c48674563f70ada3ab29fa3a979ede7a8fd9d5e19e9c0d8fdc67619c9c3179ede7a70a868a755624f02082a10d7cc36893434f0d38ab60d763f32588aaf2ab8b658fbce3a38f8db27fc41cf07381ca01146ef049818d0f4c12e06343cb0f283d21bb63eb3bd8fe23bc8b4e06a88a23efa3e72af895d8f8cd2a2fd8d798f7c62a34c8d2e38d63db35e8c0227d63d7003818d0b5df020b583a24248b0a22c89790b5ca560b5897a8f4c8f201163cf163877d0e6db460d29e410b3c2ce0e6611b1379dd97d5cfe228a439b84682ce0e7839a0b59f558f2e02638f40ef03d80ee011635f021a35d8f1c12607663c333d88ea34489763188c6e294a2d93c8c9ae3c863bf33d8d118eed01e3c4639721c88a22c6a3958edcb0624d63b33008bb5070c8b2070897974bc53274b42cf0cf82ce0e562b78ad88798ebc4321bc61670cfa1658c7c1568c74e833a090598eac2622c88ec73b1a0558e9c12e8e8c072063639f238896185fc2d685f4f3f0998a720ca8f3d512c2b60ac94498e6c58a7dc85798e5cfe68608fca8e4cfb68e3cdc6232638b2cda039870cb46228a1c169fcb2a0ad9a7d8e1c32a84263132a280ce86a5f978c483753cfc2ba7e5a15d1a3c9da3cf868d8dee37a8e2a38677685426ca638b140852e14a9b318e1c5121459b418dee37a74f9b121479d258dee37a6c3853674a6383140853214a9e0d8dfc5121469e518dec50a1419b158ddc08e8dccc0610b636f20087ea20195658dac2b27e5a1098d9c0923e44f230338f21309cc2a3098a5d8d8cb1a27654172998a7229a94158d7cbfe15c842d8d6c1c60e4482b2d78b5a20a42f70ad82f58d5c872832635335193053ffd35e39193553cfcffe3cf602f0ad860a1fc8d96837a02e1ba630b098a3098d3ced60d6634b0aca2063bc8dca7fda0198d1cee23da63433baa2f10a9c0ca0bb429f0a980160a7633f0358336845506726a815e41961533678e368548e3d8cec32a82663375918de58cccc2e116632f00481018cacd3a2a6a0116abc2b20ca8a720998b2a83689da3fb90027df8ee66ab83658c9cf723b4618729aa1858c8c36a68d89d98c7c15e054887a3e980098c6c086062631732884f18c4e1d6259630f2b88b6d8c2c71e0bd63073d18ebd8c0df6a38c62ff03482218bec86e24e62f722881ae25962f32c68b658bbccf625d62eb21c9ec98b9cc227fc62e338d8e3e82b8df23828e068b7cc222fa8bb58b6dff238c62d70cea2d31fd836d8b3c08610b62cb7dfa2058b1cbf63248bb5885c1aa88589618b0c1aa08662bf06a8365881c33a88162bb0329f298adcfa63c462b32fe88918abca9e7c8629b38c8e3633687be8a689658aac32a04c62a70ca83698a8c8b6297629f06aa1a5860cb263f9a182274629b3fa8efe0db62973b49f7e3f5a21f88783658a4cfae232628f21c9b858a2df7e0db62872e98d798a0cc02222627f0b1810589ec12606262770d0827d89cc32a0d5626f2388f7189ac08a22362672a8a25a2968319898cb0a250625f228a095896caa2895cc7637c62532258bfa250624f02c8459868c8ba31188c2868624b3ba8b65891c0fe0c462433678e3188fc0fe0c8623b28d8a560c748e7))) (q (q (ReplayFast.packedGroup 6 0x6494563672856266143eb01683e605383ee15785820fa9a122d68b5e2088e1667e859e65f43eb2d68b5e16b83e9157cb5a2d78562157999e16b8822664455f2d58b5a2d788227db999216799610fbc05a54a859205383e613685821668b562d699fe1639f6e65d43eb20899f903ad52a66d405b03a98a603a805a2d58b5e157998654a99b617085b66398bba65940eb01680ea0fa8b562d68b5e20883ee16485aa16795dd138cb5a2d7841b1f887de1f195650fbcb562d79992165858e63c8bba65d43eb2918a4a2d68a4e2d78a32628859220898b503ac55e03a92ea63340eb2d68b5e3858822627859e62e405b2bd80ea13f863a2d58b5a016841a0fb80520fa8f1240784e2159858a6338c9633f98c62f28cfa3038846630456703a805a10683ee1388b562d7812e15981ea07e81de7c59901159c4fe016841a0fb863a2bd80520fa8f023c58f063ca80ea13880c62d58b5a2d785663288e1633e8aee30384ce180856e54988261b5907210fc09e10f55e32d68b5239295c33949849549c84e67948472318c5115bcb5a2d787e21f79531159c4fe016841a0fb863a2bd80520fa8f063ca99f22118601138c57e15e8b562d7856604981e607780b208b991e16399210fbc41a01680ea2d58b5e0fb857e15e856604984e2079986202c858e61745672d58b5a1599f6e15b98e216398dd15bc59690b4567667859664044e32d58b5e57043ef106805a0fb856663398522d58b5a2d79f6e62785a2622813a13843ef106805a2bd80ea13f863a162812e0fb8f063ca856e4bb988627b990221185a26608b562d7860206981ae54984be341484721199e14bbc12e7c549ef2d58b5e138456f2d58b5e67c986e385997216898ee138c0a607943ef0fb84e22f599ed106c4fe2bd805a15b95e2159841a27b44e30f183f20fa83ee13880662f28bd64bb507365c884665a4c8320c883a67549ef18e85a616c89ee63f8bd632083ee3c4907232c49ef2d58b5e0779e1e08a985d106c56618e89ee13f8b562d785a616c95fa10681de07a8601106c0520fa8f1241c841a63f55fb57e98ee21198e957ecb562d781de08b9e1e64755e3016856e2d58b5e16685a616c95df65898e22eec0b204981e527bc3c613f8f2e3c283f20fa83ee01480662ee8bca2f78bd64bb8566166999664299a224b89ee8d952ef4bb9a0915bc05a2bd84fe62c863a15b95dd4bac5a616c989e787988915bd2ea0fa8f063ca884e15b52eb2f798d22f298c62f898be014806661492ea623456f2d58b5e15b55df62c863a2d58b5e0fb8f063ca884e15bc60216c81ea15b441b2f5841954acb5a2d78821016caf603a84fe18e8b562d798a666c952a15f99860168f1240795de67385ca639812607980b216f9965577cb562d68b5e33f8c927db8cfa67199663038bca31499c216e88c66399866570c22a077552b6298af603a84fe159863a6728bd60fb8f1241c9d6a31f8cb1547ce16132414b2d68b5e547814a57b405b0f18a462928a4e28c83f20fa84e266e8066674892e016990d4bbd8826459a1668192eb27ba41946dc8226544af703a8af662699462d48b5e64683be08b994a16598d92bdc0ea626994a46d8aee6578af6169994146dc56646d8d0a385cb562d68e1546dcb562d791b663681de08b991946dd9421689949385cca26634af778798da6528aee16c995d2bbcb562d68ca23088cf903ac3fe91183fe03a85562bb83d62d58e4658a91c658f8ce28778ca26334aef2d78b5254a8b565888b5a58e8ce206c98ce6228adb04e9f1515bc1de622414b20295c103ac3fe38580ea62c8b562d498ae63098a6211960257e899657c40eb4ba8e1662583fe10584120f58af62bb8b522938b5e2b68a3215b86961ac86ae0ee83be63282567f680ea08c889605298c225098be011890246d52eb6258b522938b5e28c92ea1ab92e14bace1662883fe62c92ea1a898aa1da95e94bad8ae6148a4e28c92ea62352e30c783b9385d8960ff8b5215a993e38599b24b895de4bb99a61da95e5577cb5e2d4952a2d5962208d92f206a98e604981d54b8ce1615a993e62583fe2d58b5e58392e24bb823654ba43a4bd52e366c8b56669876a90d95e24b88186670898e57752ef6198a4e28c92ed4bac31e4ba560f38598962d58b5e639822e07752ef1a899aa0c7990e4bac2ea4e84e17625999a385a43e0ff92ee9109ef24ba8b562d781de63d52ef2d592ee061822e58598f6268960d910c1864bd5ef308b9ef263d643f0ff9625385d99a64f83fe90fa4429118e1658961df2928a32587d61e37c56272d49635587cdea3179f8d385c33a1ff836e7df90323bd8fe22d5a44a3628e16589961e26b960d587cb562928a328bca1de587644b0ce87fe0db8efe4308e021668e1d752cd6e75264472d696418bcca668bc64430ff95e9385ca1e2678e16259643f0ff8b5e54b643b06a962990dcb562d7951e06a95e1666c59664f598f30d8cf9220c902220593f15a98960ff8b562d48b5e) (ReplayFast.packedGroup 6 0x79e9c3e1909c19547da5e69b54738b28fed4badd6a15f4c832ca8c814a6cb5a26f88663c1cdb63c1523f7919bde1659e0148ad22a3948e4e4a6522b48a8e4648f52e3262a2e946ddb3e6d8850e6cb509b21a88668bb50732c6a2228bc501f0cd8a453ffca9227d4f132a889be2198da63c1c2ca2974f031e683360d54e178019f328154c9b8d08369320c2720caa3212eec7a22ee4c730b68711319c3fe1354bbb09c8b2a4184af783da10506ec1ba23c89792bbccda3118d051ddcb3227d47731dd8ad21dc4a4f3198c71291ca724264a333088c9a2ed49ef2a68d9e8b8492704ea3151dbc00e00481e51b9d7e633897c51b6c1ae56645c3021a40916dc12e13a459f2fc8086109456708d83bd158cc2e11443ef37d8f11067d6723939679016c5660fb805a1588a4a2d48a4e2d78a320ee859e06745632d696263939641067c19e0c7405b0fb8b522d785620ee85b60168a4e28c86ae15b831d158ca4a28c8df215845af0cea109167cb522d783be03f83b9164ca82698456f2fc84c201e8425067c6b60674567649885264a44e31ae8de90fbc5660fb419f37a8561016c05a2d68b5e06788221388a4a29385b615b86961c241d720387fa555419f06786e6016845e075856e16b859e16485c265a998265884a62bb9979170c5ae2119e21075c82a067c6e601681d61b6845e16c85960678e1630d998a11584a202a9861067c45e6788926128819d075c05a1b985c22938a4a1c386a229186a617b876e0758a4a2d68b5228c8dea27b8af60d295165468e465444af72bd996a62b847608d98692bdc472128989e08d985d291d91211c990527bcb5a2d48ffe4d6492768384a667846e754a84e266d45632d68b5215895e26138e4e61045632d68b525fa97de39197e1138cb5a2d784e215886e5211cc36114419f06798851dbd91e11c99291b6c45e2d58b5e1b698e60778e6a30b99c666a84ae619823264946db11786da1db98fa30b845602a98ea12898551dbc4a663a46db1178b562d781de39a8c2e1b6823264e84a664a46db1db86da61f476f12a84a267746e71388b5a2d7955620397611b6c4a612a986915bc45e66d99da11c84a2129856e65d469b01d8105170c5b6016414b30b814916dc6e61a685c216d99a91a6c6e6117994a653847212899420679859170c45e118848a123996a067986916dc466125845e1b99966067986516ac0aa115456f114844e30b80aa61f455f02a844d075d9d666c81d611c9971075c45e66c99d612884a661b99ea067c0aa047cc2e115411712f8d1103adf06387405b03a952a01685c232099b220b99a9016d60a15b811603a805a0538b562d48b5e162857a16a855e0ee819e07580fe00b803a01084c6079892604745ab6498b5a2d788227dc993216a98d5067cc960f88b522d7855e0ee80fe13184d62f98c2e2ed861e06784f9047c11e16d41d733f951d047c11e16b81d5047c11e66d45b764099fe16a99cd15bc56e582856e2d497de15b8b5a16d97e9173ca765e845b715b8e465f88a4a28ca25515bc0ea15b882a16d8b5e17386131f987da1f39541173cb5a2d785ce5c587ca55445cf2d68b5e1f087d655945c303a85b754999b515bca4a293952a1c24567212884e66a455f2d48b5e0ef414b115802e2ed41170ff960a03a83fe045814a1e483ef675885266c416f3939635052cb5a2d49472393947d045c3fe2d68b525798e4e57b40eb2928b5a2938b5e04580ea0ff86961ab960a54a870a05b814a1f287ce54c416f2d58b5a2d48a4e2d78a3220881de64c83ba08c831d03ac0ea2d68b5e46d80ea652859216b859e651995e3859941045c1160ff86b2589960a28c8a4a3948dea58f411703a98da6528b5a2d785aa46d40eb05b811613f805a0f9814e16080ea0fb855d03ac0c618e9e6a3c08f9e2d48a4e2d78a3266180ea16d92e2649416f045863a13f805a79a8f023c5816e2d58b5a2d7882266da36e07599ce3288cfa3858c0e10f9965075c5d617398e6787996505bc11618e84fe0169e6a3c18f2a2d68b5e081882218084e204799fe7c58e1604e997616898f1047c5b216998f27879975045c05a0f9814e0478cae1598582075816e045811a2d68b5e20889ee7c598f216b9901075c1d654a987216b9f1662141d72d68b5e04e985620885aa61c416f016814e0f9811e32b805e18e84fe79a8f0e7eb85821598b5a2d781d604e882205b890a15b85aa67d456f04e98f505bcb522d7816e07a81f20ef98d5075c63a79a8f0e7eb805e2d58b522d7856e05b81ea07c83be07598d515bc8fa242890e680807e2248b9a13e4567016805e18e84fe79a8f0e7eb811e619856e159890a67045672d48b5e159816d15bc11604689ee63945631fd87fa56143eb30d8455047c3ea672805a0fa8562047863a13f9e6a3c39fae0178a462928b522938b5e28c986615b816e23e99260ee83be03c99c2241a2b266e45b718e86b61a699aa67499a61db86da347861115bcb522d7856707a83be)) (q (ReplayFast.packedGroup 6 0x8b2c71a215629f5f58e4e60f60a73f59f7e82958bb17fa2fd5a2cd662a49689554d8ba55458730eb987161aca8261a6297299a36186aca6686a586f29a986d622c22a622590332a9901236ca86236628b266a3e986cca6a86c613f29ca13d836ca728364fb32628fb18a1c6a689ccd2a3605ffb28d9ff937bcc6a37b625f906807e2258c0237b62535eb8e4e601623f1d0871e5ca62375f8a22b393984d889c58663d85796c5c53e6c562232fd8d81221e372221842d6bddaf60819bc52e4cb9235250531cc9051887ca9227e5f2b0359f29885cc6a379616b3f59f7e06a83720db8a2285a567f0ac83714f3d67e4ec87224f359770699975636c08663662131fd96f9883ccf6831620b3348941087c5fa0875ee37b89e161439e5981dcc4a034a07623597ca227a055631c3e263161df1308d15875d73a351968d86acb1a2746177233a11f031831d831c8ea25f604f2d5a04d830cfd67df8ad22b2a21d415c1b24d34f973e59055829c1aa8858a22259600f0cea00d816c0c684a4aaf3bd9f7e3f890322ab895d40fcc4a2354ab738c8e3633687be816836e2ad8ace2d9903e258609723881aa887605b3bd9f7e3f890328fc605723aa2ed803c1a68b45fcf40a97ad7c1c8ae26043777c183757eedfee7da5f331e7965d7c3c2662765ef3053824504ac12a06641671e7816536ccdb238d4f932fe8f913fccd463fc5e6b28d8979788cc0a2255e1f27da1767f65dd70f883da1c558bb1f998b9742c32a098a3696a5df7e6a55b631e981656cfccd21625b2f228898a2335a8b0ae88028165a730ae880282684368295a6f0208299698df9e8285a1368482f9697cae6685c81638d5a130318245683c98e06ca39d682c8e28825a0703f8245680ccf65ec59ff26897a167eccae46d852614f9dd5176ceee3bd8f623c98772176860610c870d67de0c20d659f30ac82ba4f759ef057887241e59eb54294ee21c94f5679d3524d188724d259e38948939677c4d613182c68cc59db03e82860c44b932e4907d059cb2e0598359674d07637e86061de595b656836d673c5f20884a0335c88872218a0134dcd6234d59cb0568359671c0b2074594321c994266e59c32e38cf62b88ae625d8a5238c59bb262a25d66dc75a8da4d8706182452dccb362dc8d8566ae00e40e59a71e894c5668e28a3dd599b66689652f0c9f62f09fd9667c1aa238a2960d6599b39d8f85665ca6e351832a09c87a261e59931cb87461d693ad663c98e85b59831d5874656e59436509981662c87266059873aa9001660ca6e2c989d1659c1aa2389965636c556636597f2fe8889659c372875996523dccaa23d597b2648fe565dc5f2087596b7b2890e6db5967264895d658c9a6238a29d24cca8e24c567f1d3873a59f595f3fd89d1656df8208759537419f467424b8f33d8b8e2db594f36d8e31652c7e61f59741651c6d22fd95e5650cfe23fe593f2388fd63dc8a12825593b33d897d64ccb9a33384fa160592703582f9648c08663552572e5a285383dea219f9d6d2ecd2567589e761969c35261c45a22b8c362614baf2ec8bae21a8e0d647c00e064591b02981d1025c09688d59177ee8221644c08e10a590f0ff86d11b0e4121b0590b04981d1641c25218c444f113845202e8c39640c14613e58ff0f583de15e58fb0ff858963dcbfe10a58f328e8a3e1c2444328f8a3a1c3988e11058ef06a895d63ad43621c941d35dcb9a2ea8d750b4c7021c482d218c58e736d8e3d638cce206ba39d637cbfe10b58db04b8191635cc0610a44431108045634d8d213545af1fd85ad251ca3a25158d38848101633c1a6179821d632cb0638c43670d981a22614d7b3018d79631c3d61af58c3069836d1e5c79662fc4de1df58bb1f587ca5c55553184955255958b7003801207458b323881aa0d998af875895d3c7c7ca0ac85ae7c38f1d62acc6231b9ff1629dd4e6149de9628d6c235197d5627c3fe131589b21989be297589705f8182011588f0f883da1c355531f29551622c0a601c8105456c9b22c9900d455d156456804544ed13a44d8045039da8a23240e30a3a245000c0e200080e5621c2ca88f51771b486be34a863545cd17245d8045620d19a467804561fc7ce1f094b92dcca362dc58732dc8a3628f897a2c2839161bcb268d555531f087ce554414b0f6814961ac73690558672cba0c5618c2b68c2585f29aa11d578ca8a578585b2c6a225615c67a6565853140a37d5f9ca8a86a48ab2c8a271217c85e22a48332d688315d8c0ba908562704b9a71588ca9a82b43f30b6a20d0f1c3c60fc56172998b1a88a47772a38775583c6ba8dd4783181878213685861a58581580c98225f88b28f44db336c8daa7fc9f6a38e55fb26588a2256496f2c4813e25b55e71b486be34a8d75578cd8e1ce8dd50c8c3a60b083220d0a035577d23a394929120cc9be2198aa23678a5d20bdfce20b883272955877a69b5a2439e8d54aca8e2cc89f1383ce0e2c4526b29a8a8249a5527) (ReplayFast.packedGroup 6 0x397400311784fe0409c5632b9afe6be8086720853a7239b0a7288bce01a9a3e6fd804e0009c927f19e2224a89ca221863a1a59c86722824a34782ea09d8eae3ae843e37d9c7235384ba9454003013845e13f81027158cae6bf9afa0219c8214e9c8e6c29ca22f389ce10b8fa63a19c8a0ba8e620009c8623086967268bf28b3442f01384fe0409c5632b9afe6be8086720853a7239b0a7288bce1d888c27268bf210b9c8a18e86960ba8eb6721406b0409c5632b84fe01e856e7268bbe6bf9c826be853a723806a12d9c721689b9608aa27901ac4fe01e9b0a728856e7269fa21079c9218e86961ab9c866fd9c8a347806a3738e8a22e9c95040c5321469c81037c1020088189000c0de000809a07aa27a6e5652301fa2b1947cbaa360651b3739c89744e51a7378dd2744651b3728dc673665173739c99944c4fe2ff8cd58dccf962e05cbb2ea8cd5727c4fe0655b0b1aca3716bfdafe14f85267205aff727850a72e5afb6bf9b0a1439af9943c0fe7c26087821885562fc78e62f64b31f2833a92c64ef93b986d942c3f22c38e71941c3f22c3a1e53cfc7d61ca8f3d940cb2a09987ca1e4909d93fc0ce266821985fe17e297564b5928c7993ec8a2266896593dcafe8906093367a09193cc7a61788855832c26683264ef3fb8fd666e64eb2ca9f0d8b0c15e8258e968b0621f35ba21d939c072040a4e3008818d937c99a86964db2cb815e65e63272d28b2a26c83368418e028c964d77dfa2a5934caa281764cf0ec9e85932c0fa0c764c7069880e0db5f830318e5565dd8c27e09975667c32a057899266764c38258ed192fc4de72364bb03f831d630c7de63064b7215908604464b31d0826a8da4ea73a98f8592bcbee378591330199111c0c3e20f687018d8cbc68d86377238a37625764ab9198d01929c9a28bc62733698aa28388dea2faa271928c75209980d6872649f1f587ca5c3554300a80360764f071f787d21f195410b1cb5a3c140af0b180ad926c52674963534d6a3524d458a362897e1925c2ca0b08815085c15e8148216816c25a816649333da241923cda63cd633326ca1063b990097b7cca68fe8e31614dede8e098527765edf74f9d821439d29320ca720ac832a09ca3d28da866e320502f3749edd383e33240b8e0d7b7cdca7b7648b269887286c5a972839a963b460ab2caa0a925cc97207764872a88d9e0b08b5e0eaa03e2b78ae62ba8a5e8908c320e464830ea9e85870c8a22a2a1c24028dd239ea01d91fcda61c24077472a15601d82a176ec43676e647b3639a7191dc2a20c764730cd879e62f58635afa306618646f02f84550dcc7d221590860dc646b2a6a131919d646381a241918cf461b84ec709887423b1615f1c68efa857645f3328bb566aca76228899666a8b656b9dae6787645b2f98de57ccc7927cc64573678e3d702ce523939676890967919edc0a7019cfa19e9ccd702e456700866e702645719a868673764532fb8895913c90222f88797a1ca9e2df4e8b27387623a28d4d757ccd224f5c3357792811a2c0220048105198dcaa1189c79193c6621a29e861a0864e70c46639139d5e76186627565d5f1948686757644f7039c161959c197a1c68a70b865e712468b1a2867e1969e85912c1f66bf46df1e49659019c6de019806e71146df705806a75d461734786150fdcbde1a280660fd443f1b7843d911c2da8d9a4432c383a190fc7e642742f71ca82f50dcc1b20ae837190eccf6809a2d990dcbee31e642f0eca03d807ca868076297096a29580dc1c680d6423029a3c5872e1ca61b60973f59f7e0caa09562bc1b21f7836e28198ad89fc31a89f831115ac56a1674eb709289ce34782763ad8d51889c02600c81d972dc01204ea225716cb2e6044f4329e8b223d088a93c5c4d613280aa1164b8b72d9c5910fcf163e7843e2e2861570acbc6230800270a887963dd8f6161841d477c832477641701ea4132fc8429902c13a13a640734a862980dc2c20d08392090833e80d59131ae99118fcc13a13e634b02981026c5c01207645431509b1551cca722caa34a51c9f0d8f6ca962cea3da27e5de725d897e22c81d171ac0221155c5b7169c621299c69704dc121989d6d150e3f2150852a14b9b75150e3f26d4854277963f3151854a14c9b416c5e3f26c59b121539de56c5c53a6c563f37539b1e14d9d8172ddcb6124848a7365cb772d849a72962a330ea2a1664d9924f163eb36586f1329cca613b63d3098909d8dfcb462c7a26d258c8e226481ae258a37782ea07963ad8ea509636f26e89c23604a1336387366a249532848952403636736d8e4161ccdb613e8ca638c50bb07198720eb8ae22ba897a2b4ca560e44a270dc836e2888a262b38ad225a90ba387636323088798d5c6f60d76343189862a0098ba6116633370d9c3e1a09c118c8c336901605f817833e0c86317367a25932accaa13c630b099a36928ccbea28c62eb099909d8b8c33a1f2836d0d9c2aa29583658b4c2ca369988d)))) (q (q (q (ReplayFast.packedGroup 6 0x15a92728f4825a88791e509dc98e09d60432a69f21808cd3a5884297218801e01087760a595297e5ca92369989975bcd6e27f55272a589f527fca9627f465b79e9526191865a75b5f87130a415735cda62d782da6264af32bf8af22975a4f29da10105acc9605a58471e799c9385cb2238555c3570a23661155c357097e905dccce05d5a47301a28568fc1268f5a3c51dada3e691876a6935b170039b15647c126647a3c56f5c8a221c88e26cba0ce257598b3f3891541ec3362a18872057826641e59870a3a04159de38e662566f3348d0d599da6611d9d19598c2c2943565331d8d1554dcfe266e506f033906d2e4e4ea8328bda2e4548f3698df527fc28e27f53ab0a3a21d4bee11e9004df72a6a25524ac9928b0419f0678dc224a8df6597512f0338a820aca1f63749cd5397cb2a2a1a162832419f397967644ba172067512f06791d644b83aa4ea51d70eba17144bdbd60678a9a7c8965e599948e59892fa59b80ce269826666188528724e5f59d95360678a9a39791d52b1e28a3ef8ac68af4e5f594965e7e193aa44b819e835948e397966d7e1c19e42292f941bc74241b5c0b1d0826a8285bd7835819d59ac32a930a051594d662269948e0ca815e65d965d416cda68954e5f2ca82661f9a43e212905924ace1244b9676067965e24a92fa93393aa835875a523966e39795362de83ae2cd9651397c7de416492b067965e24a99c259a81ae17c96622669c0a3fa8eaa523a07a67396660339f222a793a924ac92a6f592f924ac19e24a965e2de8e5e54d5bd7067892a5988b6e2a78a3a38fa03a07a9bd5656c81263956530678f5a599965e1d6965124acae66538e3228e8929594d95a59b8872598492b594819e2cd96662cc99c259a8b7e24a81964be89920678b36599965e7e1872e523815e6d75f87384912e59d492b597819e93383ae24a948d6f5d65e06799c259a83b64be838a26687b606b9bd62129be1744d0063fb9989735c1aa26688a20aca1fe807595b735a2822228bee744567b0ae9f9556cc83665654930f683d6132548b1d18e81521cb2a7ce54832cb815e0caa34e4f651cf416884a373512f473912e524513306b9bbd44bc19e5888a9a3678df22fa8b5244c912e7c8841e31d96468499486520948a56ca3fe270898a80854934739491476c38a07751cf473819e2a691d77c89665473d1ce59e51d32948d9a86f51cf067841e0678a9a3678df2588966a7e1966226291d63d58d5e47491ce59151d70678a9a3678df231d95b25888bea2d4a36e8ff91da475a0237678d9e7fc9d665d8d7627e8ceb28a85f8759a819e5888a9a3678df23118d3a2cb80e65985ef71cfa065039ca6a21c898a22880e578dc72a69f598709980ce61b99869005db30ca8a4515ac32a22a8f6e0da419f15a819e5975d9f3688c5e37c5d677479e3676c84627595d1f7679d4611c9d1d767c4661229d9d788c56e0125ca33688d9a726cd168b18d11724df9e0bc50530ad905171dc71e8fd5673692855e71d565b730a022733564f0499ef515ad672597856a5939659702ccda33da2f659a565b367966247591da379a0b69198c764ea8cf656c875259a85ea702564f59c965e15a966247591da5968dde9198c768498cf656c964e59a85ea1cf9c0b2659e35596d672724965e15a965a5978d9e77b93aa37c8a3634e966247591da2999c9a3578d6a7da9c0a2c1a2ee59a899661682665235c9b593a3225235c977da8d11724d65e59b91d6476856a3678a9284e5c8b2c8832a892a099721c72a71c5c838e48fdd71cc2b6715e1067e7a0196fdc0568d85b9703f83bd0a5cd6e0a542e300b80420b898996c2ca9237c496703388a206b899a088a0ba2595aff821a01d6becd9e915a2e638d5adb367a46677b59a30359ad9421c8564219efd667dd966f085ba77659172978c320e84fb321c8fb14e5cb5a211a4f61134093024888d422c3b285c4ea73a9885541bc26a872505b0ca8a728c24fa7422a2193aee0de0cd879a3da8ee282a4ba72e98c793adc0d23a24eaf26aa2b93a2cb269224e87032a1153a0d9a22154e632c882620cd879a8454e5f835a4ce4ea965a523a50259b4df759e8e4a59d4dcf2caa2e9353cb2e6674c0b8f78bbf1f09f852e3ca7292c4b837e782f5282c32a8da492b4ea965254d8f3e59b489b2d1899a033a1c1221c0ce645a01d21fcce293b47632159ade8bc46af82a8ed23b58f463d78f7a1b88772163885515ad672394967510fca0a80c442f3569f69107cb8e33d82eb2b9a24109dcb1e2d9409b02688c20368e822e0424b77981dd040c97a33e406b2fba201000c002013c4fe1ed4003000850e1489ca9000c06a68f81027158cae13f9afe7209afa14e8086723800215a9fa21079c9a72486ae23084aa6fd9c8a0c482ea4e5400313f81027158cae6bf9afa0219c8214e9c8e6c29ca22f3806a68f845e000906e1ab8bf23029c9a72488c2013889a416a51a2e0404f01588c221fa36227288fa0a88032) (ReplayFast.packedGroup 6 0x7df85b283b602353187c62c38b06808993a5405ab753199a61f188121ec8e0a2c382da0e8a3f277f84de0678ff2545916245a8e0663996467da8cce3454ff353187c666987b22c38ae61d18e5254499c253b950280a8ff220483f20ea8b7a4db92ca8d280ce6ad4ff351581de90b936e8358ff2542602b53187c62c3a022204945606c9bd1808dbda06c94560b683a1121da921219e4d669c78a6695f0f2a8a0117bec60a79d5ee3156819d7b7c4fe8fe5e7b0089f1526fc9c226fa2dd78ec4b616a5dfb0e283b9757c4120674f930ff819d01fc07e3e44c532f2846e3058c51570d5c27575de305d858176dc08a9145b1f160819d67ecb3a250454f1419b75149d9fa1499b2a1489b41149c54e1499dd967edb5277a851e79451b767e91b61429df96c3db0e14b853e1429d396c3db0e6c785026ce5b0f14385326c35b8b35f9db67b8853614e9b8976de35217e98a1570cdc2570985639197dd768ca6a80a5d93096986d757d8565f84eeb3baa00d74cc9a68a34e2f2948e2e25d5c1b2b88975615d5c23938e4a6104e0f7ab884a7b246773839c1a6159c1619d9c49744d7ae21c97d53a9cea66735cb73929519716d6e621c96c9706ce0e615866619b9c1970ac6f68d050570699055704c88a8a0a4ad320c30a938a1b5286cb2a320495328689516d8c05670a5b3f0499cb552bc06e52b50cf0d890cd039cb260394eaf2c78ead6cbca728325b0336d9edd6accbd291346df1e986dd6a6ca7293a48f72c89c59170c572170414705188f532ac14632a568b2ce9689426d09a0075a8f17c85e65975a83216a31d66dca8a66d593f2d1993d62cc99262c5a772c9a1853acc1866cf482b3db986502ec82a11680ba3ac59cb12f85a9658cda230b9ded626db0a3604ec72c88ec5624c7a6672588301ca2795a0c542598c58a06754af2f8a2b60f1526b022892e8ac5267499926a76884a61289a8149ad26669d9d9212a9db5499d26649a847611e9ab149ad2666a3848678e526711c848211f9a99494cb9a947524f2f59ef91c7d4ae4f496820a782621e89c3510fc0fe395426f1e6860a1fb833a0ae871e8f48a0a2ac843d055cb2a055826e0d4524706c87de0db51ff0ffa23147dca6e26c8b462289d1147cca9e0ed51df36382b640151bf29c8b2a3bb8c568089f0d46cc32a0db40eb2028d9603aa2a9467cb360eb9f253ffca7666e8fd63ff421b4128eaa086519731da12d464ca5a896401f0079211463c2660bd518748e8e4e4a8511b2c89f39442c99689242977819de214a9d31007d23a0a59266446924e45a801e835a4ce461912249ca502497910a4675187835926a933912283592722cb917321c89d5007c01e83583361e490de6198ede3f3927221ca4d9007c01e497515b1d680ce84551571f198bd453c186757513b26f88662a582c5257c98a23888a240c904a3f58f8a66e895e16c8855446c29670c511706ca2d5442cb362de50eb0eb8f59439c7765839529433cb620ee50c7204a445007c862007886a00e8b367c88a8e678893633481892abc81239c82da91042970a59239197c8a22658aad196c65a79e864a1979c113ffd03209d4ec7892a2a52ebc01e010803a00b98810c0c3aa43142973b191220a58ffe2d48f1248242974998ec60a583023ff91222eba0424974baf1b5833a4f690ce37e8bae434cd9e68550cf42288e20ce8b463bb8ef6456924e3f8916a65887922cb935221887762cc825a90b90624334fff3ff9281411c5fe21542973ff8ec649982964a0916a43583aa2eb904647590dd411c3361e4801e00e904649790c72cda03d411c1ea2d188fa2388b2e619815e0638ed26248f713cec15e6c04baf38092a10a5d11a475a0420a590e6431910a44091161e4833661988723b78fce93643470e996610c0d2663ff91963b190ea010801e00b803a2d48f1245c8dc221889be810908a4639186434834644a8b2e05787920cd835a3b68ede3ce8fce9368872464877654a8f5a2cc825a0a38d3a0c08bae41191dd3ffd13a467913a45587ca0ce8e4e45391b23ff92a146ccc9a0aa88324a84fff20c82aa21989be2a882c636787ca2189a1649c8ae63ff916a096879215a51573b1912144ece4e4a88ec644890d70b088313b1d26681990d64a0a0663b1916a0aa8e4e44ea1063b590368bc914f4998996493513b2d792a2367989a2a492713b1d16a44e926681990d64a08a7e3938b224a88ec64539271454ced66d8514f3678f36479513b499a0664358a7245a87920cd8a4684182662ca9c5634e8eda3b589d61d49ff640d8de60bc8c7646f91b222fa2f1435c2e60a58a9a73591d6810913a435924672191f1435d0d60ad872a45350d747f90d641e91f5453c3361e4801e010803a00b9c564d492526199f9e807513b007804200e802e44e9156433915245382b61ca8a7280780ce21c8eca3eecfba6cb60670b9919e819829645aa50249c60670449f7e40c87ca0ac92664a08a7e09d925e45a87929408b22)) (q (ReplayFast.packedGroup 6 0x1e68b7680f958270a82d2293871e5f582726f35c2b5d7862a5ca860a1fb9e7d6c2db0a00e975d6c2db0a70a803a5f75c4b22897f9645cb0e2bf991570ae0d6479879a09882e638a803a0a7923248e89ee6f3cd7e1ec98a27125b0b479803a6c25b8386583a16c2ccf66c28e165d75b0b5f299b726597ad479c03a5b04eeb3ba8625423c01604146272c8902900ec03a6e096ea1898e2a47891e63818e526f396f1189c03a5a987b252899b64c19b825ba862654e87ca1e49ce20ee8e525bc82d22a8a3165a395ba4e59db9189ce525bc8d9e5a9879247891e638196461898e2a204968e4239cce0e993ca0ad9c566c296e5423d1e24799c29189d6a61f191e638191e259183361e48e0a2c38ae62d69ce291583a633b9f6a4f29df60e89f0228f82da189a09234e908e29196e577dc22e8fc8d162ff92096e0c03a66d93062b98b7a00e99b64c196a6528879254e87ca54e94a293393ca8358dce5b959b700e94a25a987921ec87c617c9e4200e94a266d96ea2c896a66e0953a8039df37df903240a96c96e0ce2a00e99b65ba94a25a9879247891e61ec88125a38e525bc9b827339c2b1ca9ada4f25b8300e91e647899b65ba8e525bc8e2a07a9ada0f059b700e85f25a987c607a94a21e487b267096e25b281ae26688a28dd96d27c8a38a2a79eb60ed88120ea968e4f2872a0ad88563df9ff680796c9660cc3a02e589b13e9209495ce0659151c73678a9a5888bea37c51c37d9a3c93fce0d60a74d7b1ef98e52f0c74270d42d33818db629382ca7758afe2d68aa23c489ee0b4831e0ef8c3a03f85a9293c2ca641870928cce06472883b64190751c7ca962f047170b083aa0e546333539735010c26266d403b0108e2a00e404301083f21ec99a618c885279045cb37c9dee2a683b90fcc7de1f1956100ec7b2669804218c88520fc8e063828e2600ea3f27959dda16f9d9670a9e2619286461909e5a7089d3e5838d7a10184ba626403b20587b23818e0a7959bc217285d27769d960f7987213b86f6111803a7898bb6190840674f46333829e2a1c79e9e38a88427a243f30108ff266987b20fc9ef654b43f30ca83f21f28e0a18c85ea1c59e8a38a9e9e1c7c59a16c9df68fc9bd11c5d1c24718e061d099824e88aa2591a13118cc3f238186321cf874266091c647093a23678aa237ca0b628c9ad918cc7ca37e9e8a3a0885638a8f767a78f5e172877d0fcdef657a40431ec8e063828b0e0fc871e36d82da20483a22938b628fc80420f081c608b801e482883a63d801618c871679c98e520ecdb63818e0a20e520b15e91b78de819d20eddd61c4870a11199062ed9df2161819e6e0852620e91b5010ce0a1c788122c382da0e8a3f236d9dd60fc99a61ec8e062b983a649587121c284467c7990600c80160108bb677c920a3959e3a7c9520b4828a968f69e1d482cd7e19d8406482819d495cdb63818afe2d687121c280b21159f1e6418b9630e801610a8aa249586757cbca765ff5f2715f98520675df32ff8bf619d59831cf998258f5b8b1cf85fe78a520b13f818a8de8bfe6e28525293ca4e1c788120b68db60fc8ff266987b238187c65e283aa4fa8742098870a6419c35293c71e2048b0e0b683a236d9dd60fc8ff266987b23818e0a2b98a4e4829f1e6418042710826209c943a50c83ae2a39f6227d9fda88988ae8ec520b7e4871d293c8122c382da0e88db60ea83a64d585f21c292825e28db67758e0637e860664183267108f6209c8f7a60c9f2e2a598422bc8c326b6471f0fc8ff266987b2381862a1c787be38a8e262939df21c6920a5e283aa0eb93ea4ca82b617ca2ca3df9ff6807976977cd9a63fc83f21c787be38a8e262938e0618a87b2394920a484920e6f3978d482c60a80a9e81293ce0638292064829df24f783aa0e9973e4c68e525d18aa27c9873e37c8a4e5755f2717c8b222158f86410902a5cb5df35c483361d09df25cf83ae4c685f22158f7a3b5a0aa835973977cd20a4818e0639497466f3d646344471f381862a0fc99a61ec9bce77c99a62ef93de1d0871d77cce0618a8bbe0e9931a1f185f27905bcf5c4871a66987b21c7de8a2109e290fcd9a61ec8b0e0fc871e5c4871a733471f3818b0e0fc862a3fc99a61ec8e0a1c79cc61829bce0e4839638a9cf68fc9c8e1669ca96f3c2aa0b093de1d0a3a91c7cff20cd8e062c383f218a99a61ec8ae6731860a5cf9f265d187465d1a03e3d693de1c7a1d62915ab717485be6f3a3f277c4ff366987b238194c63fc862a52d87c21829e7e38a9e826ad9456731a02b1f0860a79f838a6f385b2172a2ca1dca0233d78f756add4c618287c26698dfa0ce877a3e9cfa63da4ff31ec8ae63fc95166ada18e53194560ce87c66698dfa80881a20db8eee3d8877a181a02a38a9ce241d83b980acdfa53187c6515833a669a022068836e3bb8f621df916245a9ada4db83ba1d09cf61668e81808d45666994c61f1916245aa02238a9ada4db83ba1d085ae6e79cf6) (ReplayFast.packedGroup 6 0x27c8e71527da423698b628a79c3e49c9c5e5fd949e70a93523ba95a20b68812623a151527c7b6730949e0ee88128545cc31ed819e71bdb0292f5c5f1e497d570fd4322d8829e00e96e639c879a09883ba6f3c7b270159fb5e1980e690973a8a7943267e93520ad8b225f5872a6f359fb70a87b60679c2a7cc87ea67e8f623de97d66fcc72a93c59fb1379bf237ea2428fe883a67e9e0570accd245381863459fbe9069bff4e785816fcc7ea91c5bcf3c897f56ebd6e65ce9c7650c5b7b00ea2416d5c81236d9fde0b083a24248b0203e828688e82c56d4ccc29175b2b2a89d9e8969b296cecaca25a5b2b11585aa003a4756c8c7a25b95b134539fd23ac5b0f17aa15d6c2c2b21f7a2a56add14e7ef8eb1690d83a39497d567ec9965fd465710d865567de15246c4e2331d8e2144bc99a44b452b0e9852923bc8ee25f59832a6a1251bfc3aa6b88b751bec6fa1bf9fa1645ca9e0ea82c20c5591348391621e49231641d69e5b058d733c9f055aec08690456a70f883d6193569f52887925a9470752693b25ac96ba5ab96b6099867d0b4c7060b4936105bd60a05b96414ebce4e5bd52978a797cd36fc7261d493ad2b4c58e1659bad14bce4e394929514ac1c625f89822c28ad1144c0168934503140851214a852e6de45136d59e59140dd8675485366c842970a58dbe144850136fd69e75e4d233488dbd2e9cb9e2e958a76ea9d3e1659d29614ca3628e8c41530de1216c9bb9026c056026486b21a94c15a8c5a6763569f0a5850675145037818502792569b7199c8e5a5c50272a4867219886a25d801d59cc19e151d8521519672141853a74e567375385227494547614a38215198a5149c526067565b5748975581ca367de55d32498caa25e55c72c99da1552cd0e3088d15530c86625e801d52cd69a5a780e65a5549f006803e0a698c5516da9a68da3854e7c23a153cada3434527149939e516850a153545b4e79e0e14d9b394e7c53a14f850e6cc401700c801606651c31689d8d0a8c01a00f82a11a0c682470454b071897d145db0e145451b13aa40a050c1420e44517145851a152a499146db121469b29470d1c2750538f3b59fc9479caa234ea011309cc2631e51c3799851a77746a70b2a47d1a0c682762850278646831439d2d19fc872268961519ec21207e9af5195c0ca1cc9671194c2b229f8ec5192e50679c839d023c64a023867a1aa867d023c08e192c6521929cc61a0866619b9c5e6449cc9192c642192863e1919cfa719991270146537339cc259686521959c026449cdd1a0dcc2731866a6ff467f19f9cce7198672701467f1a09c6219f9c011a0c66619a9bf119ee00219e868219b9c6119edcde1999c6d023c08e19e9fa600586a5023c08e6418b9e10a51b3367803a38d482b20aa2a93f4cae638c4d2f334914e0618eb21619fbe64099f90ddc97625e8cda0688376387462b18aa40634ba0b50a4c2660a4a019086c21a8bc45176c39d4e77a85166d44fa70578ee23f4a1d261946db06986d93e8dfa21c34f6767d88553c1e0f6624478b3c187a21e294c13c1d49e1e496a13a1e49e55287c255748033c18e861fa88025554e878849545389d45a1d594b1290ca427d39f51388e1fa7288df124cd52a7e6893135ec7a209ca0aa2fadf3e61b48cf2a18fb67fda1ee23346a71a998d5076c13a0764a4f29382020849a29293da4207f9b9928cdcb269582066c14a1728593924e3939d285ca16571873a5814a171ca938e5744a0f12e9e71282cd727f649f33818e0a470494f3b48a0e935474f098874a3a147230cd8fa2803471f11187111c1c27209893fd15aca921c18d6637843272659f290b4c26a536426f1d3826a3519c3d00ec26e00e94e109bd1e600e975e1e687b209b856a0b082d23818e0a37e8afe2d6995a18a972a1829e821c787be38983266ad8f667698f4e66086e22a887225f8471f479803a5d782d215a995a5ca860a381862a1e687b291597e21c89e7515ac56a00e91e609b95825f78ae690b93422a7975e1e6832a8038eee3b598667c897bd15ac03a15a95811c1cbee2fa89f115ac32a2c88b4209b82d2479803a3818b0637e8ae65d7923248e879a28287be6b697e229e87065f5871e09688aa3d0856a3b48a167df8f7246c894e068897e5f24a0b00e8dfa479975e28c972a0b498e509bc2d2479803a2938e2209b8b225d795821e69c768f48d7a5ca426f38891e629382d200e97de5608ae609ba18e5f8426f5d7826209b972a2a2874e35e8a09388ca4e0b491e600e87b25d7879a656975e381862a5caa23e7be4a4f00e940928cc7ee3e9a01520eccf660742d32939b0a3888e2a479803a2c38b5a5d797de502879a0cd82d256082c20e8883a5f88a7a1c197d62a5991520ece222bf8b5a2a89fe90b4d1e600e975e1e69b0a5028a4e5f787b238a8e060d89c2a20e82d228c483b3818e2a5d7879a70a83362b997e229e87065f5883a1c74a4f6c28e2238a91e600e8e062b987b25d7940a))) (q (q (ReplayFast.packedGroup 6 0x7a0422a68d9e37da126460916e92891890a6c9ca0bd81ea0f0829a0a7803a46ca2421ef8cf6195836247381de4f282727d29b8d195c1ea0f0865694295f9195c1ea0f091aa276429b0bd89ca195829a4269fd234e9aae50e93ea3ba94190a6c6560d88d9e6858e060bd829a2ad8d6a495910243b91ed440c1ea043955a0f09a4a4e8a0220349101495cd6a31d949247bd09a43cc81627c4ab727291227de429b0d88d9e272a5023cf9aae34e829a3799a1647b9255195c2f607a83c22ad865655682f607a83c22ad86564f594164f787264e850ef43c872643b541717c9ca54f5c2f607a83c22ada1fa31d8c0e4e687b677a8cee344539b2149ca9303cc76117863a7339cda1ed86b213f9c6277a8bca303a1792adc9ca9429fd9195c2f607a83c22ad939a87e87925c4865657a539b1e48d3a5c4884a69f4ab729c8ab634ea1fa4e64ab72919f1e0cd872a5c442f74f582f6272829e46c87be0d883ba47385de00ea24233d8d9e5058ab609c9bcd2add3c24ef93b606c89962ad42f74f591b20bd881257ec3ba4e291ab272829e0999c022149bf90bdd3d60bd4dbf0cd8d790bdde820bd89db7a087b227693ca1c693dd276c9ca0a79c3609c93c90bdc266505803a8908cf63368b2a36f8d3a276987a3fb90022b383363f58e7a0bd97025c295fa5bf4dbf379a1fa00ea24233d801e272829e1ec9afa72596a636f91a94f5c9ca71593d64269fd234e8d6a3579f66804879255695ea1d4a049804c9ca4f5909a7f48d5e35a8d3a505832a76c943a447941a8499f6a28da2422c1a2ee50b865f06c865e4915f673678c7637c949228d9f6a87a9ef94f5e01234e9f6676c909a0d88816447a1511b2c6ca4f560233579cce1ac93a244796462e260130d88d9e2729a164268e067de600317a83717dec29a8cd5c572729c567de9fdb4269fd234e9f9b7bd9f997f4c29a7f2cde63178c6a5919ff28715f9b4e28a460cd95617dec816466909a8545c577d89c567d9c792272955a1b798865c49c2a1ca82b65dda13e5da5f6336782da2049dd665699f633d801d7d5c1763415f1f69f8a460cd9711725d09a367941612c939a4fa911e4e8941a6be87c617a8de21d88a3626589a250ba0565085c57505909a7158d6a3579c9612c939a4fa911e4f793a25069f6a84985ea1f187268908a361d88b06265a2ee50b5c974268c765249c95715c9ca379a1fa0a69afb31a94169199afa33d87be12c939a4f793a250b941a17a872626587614e6d39a575971283f972d4e6c2661ca82f60ad9ff67158f7e81c95e912cc4b250e46cb1c993990a6c3e2006803e0f5829a1b247171c593897c1c27293b494f0ca894d7c0dd6a7c9494f82a894e4295efb7fca2417bdc79255840bf0b08b5a02f8711431c03a39c4b031c9871a56d40bf02fa1e64318afe30e8e6902fc8120b08c3679c84560e880be2c082c57a7c6e216387717a0c7a264143932ba83916a5c32a2ca83566a5987979fc7925e25e5b0998a721ca82f67fd8f7e81b5cd72a689ef36782da2049cd677589ed64dd32a7219319621c7924ca56e75e0976a93b977512cd78a721973d0fec3fa12c496f2cf896d556c7924fa4f831e896e93c9c8e206ca29a288a1d91c5d562721954d177c7a24f244432dd8aea1c5404360e943211097d664d98865569db6670801e1d680c25e1926e568981e3c78f826c2804206c80c64d48ef65b98e823f88f2617a85e258b819e78e89f2205989e10c84467fc994e5fd8cda66e85de60384da0619cdd78eccce31b8d15556c7c61f7955964dd93660e5e270578f6564dd4325f5844262180c264d93525e18f8317c99c21d687c62158f823a8981e5fd81ae6b8c0ce266822164dd9c22a283ae2dea38a2df8ae66b8980e28e8e32336981e5ce97f62d182b636388a226299ba64d9f55737d14e3349cdd787cb462a2a31226688a23af8fd68f991dd742c74274259db0ad872a1f6a0f93a6ce9a6195887392983d110da4260c427b06ba4f9030c7925e140470e9988628da24603f82ca0d099da09e82ce11080461bd81be0305e0f0cd87920d65df73a8a40177acc760ff8f150f4c3d215f5dbb05d8d0d388ca9a388567b228898a06c967964fc99264f5db70ca83365565d8b6708d4e6075d873659a71754c652753c9a25fd41670cd8165360cde63668d811ffc33a38087fe0dd4db306a88a2266a299250cd1624d9db625049f327c8db1751c34e089ce9a0895d3b80898bd74acf7618284369185c5f2d7a2d23c4a4d1527dc5e527a29e74a9a416cadb2a0098455717d786717949d74bccd245381860e98d09717dc5e5cea29e69092728c597d61f0926e58b90ae1c9a07210d96e63dd860a9184c037ef86d230095e574acdb60b28b5a2a8a2d23c4a0e26b6a0ae8498c6a33da36e749e2723e84d0b3429cdd73ec7b20234d0b091823e9068ada3425cdf7ef8581732ccd2453a41a3455cc33d7a01567ed73a88695a1611c336611549f67e9786527980d70fc812) (ReplayFast.packedGroup 6 0x46347630ad872a84f464b4e2875254b431365885a900fc64a2bfa4ce1d8803e0c4878a00e89ca2fb95aa0ca8c0282a8db63b48e367df87be3424bef0c4803a39c8bed342d8c28d4894d300cbba00f97452fbc03e1d8978e43f86ae5d1476300f83125bc46af18286ad1c8c8a22628fd685b46af0cd871a1e886ad1bfcf023b48f463d79e9d192c31200f8b2a1928d0a1bf96f209c87a256a87225e346ff0c4803a39c864a342831200f96f21e885f246a91825d190fe1c68761192c31200e803e19286fe56a96f20ca87a282a90aa3b49f7e30046ff0c490c5192c31200f864a56a96f22ee9745192cafe00f978e0c487b21e282c20e989ca2ca851a74b96f2610981609c91ea3c0451b06784de14643132bf8bee0c486fe2a7803e43c864a7c899c256a81a60ca91be8b88eee3b5986660551bf5df8d4e5dc464b2bf83129338d090c4c3122bf8bee00f8b2a43c978e0cd87c66108a664608b6640c9f7e3d7a00e56a88126748e710e7c8e226398ad011c2ca36d988e20488b60e9839e19281c600780450c4c03e4718d0a0c495aa46f981547aced640d91e946fc03e6108a665e387c60cd8b2a5ff91ea2688872197903a281982a3ed8cf683a88c9342c03e4d6431300f91c646f832a5e383123b49f7e8b89246068a20e60a431300f9842299832a2bf90f22ca83560c4825a5ff865e60aa056883823288e4c0349198290c4cb2a272835a0d5814e0969a060c480f23008cd2342914d300c7b6300893e332842665151c72bf8bee00fa50a0e993593dbc32a7bf8f6e6244bef00f90f200f97462bf8bee2a7803e47191ee4d695aa7c8948260551ef9208afd471cbee9338afd462ca6a67b50f31e4978d2fbd1aa471803e4629c325d195aa4a2832a7bf82ba1f59f7e3269032460935a47a9816334914e3458bee43c51eb92997fd471c03e462819e1e98e861ed881645d9e4146fc03e56a51af26a815e41c518b00f918a46a90fe2998b2a5d1928a4a4978e0cd879246b935a17c91822d990721d89032053815e1c98f5e3f5981658f8cd20ff85828f084da60a97fe1df81ae2b2a1a546bc03e5e387920cd92924a28a662bf89ca26c83a674b981680d982a09d903240d904a8df8ed63e2a08a81c825a891963d46ac03e610518b00f984206787a62bf82c200f978e1ed8336137851a0e9935a0569072460c9ae5ff451b1469c8d45dc5e2067516f0318432131510f228898a61750ff1f187d25c342870a1a4c92bfc03e2bf943d43bdb522504aff00f90ee43f8afe670803e20482da9428e7265683ae2c38cda0e881a2443a1063b48fd660a935a93e97fd443d3265d9977e17ca4fa82e9ae1440c3ae94250ff00f910e50f50ef56aa5025e34aff00f943e2bf803e43b87be47395a943bc3ba43f90ed31cc7de3734aff00f943e00f8afe20491012bfc03e2d689ca4438db60b6995a39c8afe2c38c720e8510f00f910344091071ca9745440c03e5d19c725e350ff214883e72b50ef72988427344e3f0f0a50931ccaa67fa4bc32caa01a68e9b2d2bcc4f200484252adc0a607648b736d881231c441f1ed9e290badbc27f89dd90a6cd3a6578ed900fc29a0ba803d0e1c0721a2818d0bac9ca92082ea00ea242339841e3678b5a22d9a150bac41e007a0429338d9e42b9dee00d801a0f583de0ba838500fc03e0a641437c58ada05049db15f96ba161403f00f803a8908ce633d8d9e2d689ca14588b777ba0b62a882ca8b489be7494517367803a8908cee3398cf646ca3162a88b5a685a496145802a00682a20c79f5e0e98105145ddee33f8c6a82d8aa226f85161ec8a5e1a09e7a22d47bb4e69ccd1a0c57e6488585145c7ba10886560678c3e150403f42690ae644852a1458aa28c5836242690ae48182ba0068b2a418803e09683be89f403f3679dee14a85160d89a1642690ae0f783d600f832a2ca89ca1a08e3e1efa2a63bb9f7e3b590320d5825a45d87b670a927a492a4a649646830ca8e2a33f87de1a0a2a60678eee4e38581195c57e59c452b2d6a2d23c490ad145c9ca0bd909a46690ad0bdcaa27678d9e8c590d642b802a00699120bd88b633d852a8908e3e0418b0688b838a25f42f743590ae0f783d600680360b08d9e77ba0b62a88b5a2978af22b78afa8908cfe25083860e982f50e1c18e1459b1d0bde0e664b429b0a683860bd865617791b21efa0421078a9a588a13234e8c4625393b64ef80e64ee43870bd865600ea24233b8ce633691b2810841e2a68d9e2d68df658891c684c82ea85ca36e27691d60e187b229788b6003802210a818e13e92ea14949db4dd937e4e19f064e046570bd89ca0a78266810841e2a6962284c8d3a3119a9a4008ee68419e8252c87b22f042f72a68d9e0bd8b6e2b98e361ef865646fa3850bdc2f6195c41e007a0422a6962284ca12634e8c46443910603990fd0bdc65673582f50baccfe0baa18d195c41e0078a9a3678df6588a12634e99126a68a4640083363e291ae81c91e90bdc41e)) (q (ReplayFast.packedGroup 6 0x2bf478b12c800a00f878a2718eba216a042422948e7c3a0e234e8c463da83362458bc21f2894e5b395be3ad96d52f0d53e5658d7a563478b12c803e0028aa23e88f3e810908a1e28bc20b2948e7c3a0e234e8c463da9a96096831e03198066068e8a4d748ff2ca89b221c9da286c8fee4008f723b988fe0d64f6b57b976e5de8eb64cb4bc38108fa25d2981a520935d1e2e042422956656592da563833605798662f08ede54c8ea21e24f3f00f800a12c8fa20168aa22ca89ca3cf8f6a369a2d20b28f126129f0e838961e5e5980634e8c466a5825a472831e0ef80c608da25e330981a21c89a286c4cc3330893d3e8c7925e54f6b2ca8dfe7bf90627df825a3dd8c1e81c96413cfc03e00295ad3aeceba56b485b21695ae0ca984a5bd8a661e891e64294f0303fa1293b8c2a22b7a18d3aed74a2ee96f5216d5ae0ca885a810908a606935e39ed8060578c672699975300df52587485b56b8aa2612974a1f59efe3bb8c567678c02590872620984522164c03896a1fa2968d3a8a58c01307d192300caa292e83be7d74bc38109596563887229a908a4b689a62a89d9e46991a231da1fa7fe8d3a7e3a18286e959d2bfc0fe31948073688d9a05d44b32ca8afe2f087e6300955a12c8da63e88a9a8108b6e7678df237a8ae23118d3a25393ca4fa9122447941a5089f8e76880e63fb942e7df8cea2c0a2e112cc00a2bf8bc2300803e272881e12ca0422018c1e337e2828858889307c7e64f7941a50893a221c87267a948072a69d9e31d8df687e94923668805300c7e62ca8266393a5023cfa43e51697128ca9e7d2f0cafe00f88952bfc03e00295ae2f08bea8108afd2face4e5694bc300291967e64b03068897d2bfd38a562952e9289591225d44620dc26620d48772ee973d201cc764489c991abc15e1d845df1f487c65c540772c095ce1cf9685002c00a920807503cc3aa85c4077002803e17780763938a665bd97968c887c61ab8d3a7c3974901dcb2a01d984a5e296ea1f382723ae973e36985f2028873e896963501dc9ca4a0927a4d583a601d80f1177c5de39385de00282c22a8803e2ca89ca79f87e221d978a4a0927a0cd8e02225819e2018da67679f0e587a25a34e8cc65fe8a6a61e825a39585aa1c386061a79a461de8f6a3b89e0e0538589201d73e2069d9e77a9636114872620148970cd98468d198bd21dc00a4a0927a9349355177c00a2a88b5e00f8b2a1778da68b49c5e3c4984a5e5935e0cd879246b981a7c3a0e2896961e34e8c465908cc260189ae034907286c885f053a1ad1e2c5fe0cb45df00282c22a8803e17797965d2929e4a887921f0a05e4d7881a767878a59084521c9885b10d9dad1e2caa2767881a5e583362728c760a1a1fa77a8d6a1ed819e2259eba7ac815a60188ba41c45df00f98490f2d81a39398110ccd74210d96390a9d14e067400b3e891d600f800a0a991d60cc948e8108a9a3698dea37c8d3a31192aa508941a3ad93a10cce0420cc94225568b2a4aa93de4e893ea05787da1c985fe0cd8f650ccc3ca17742a755691d681093ee50992ae3008ede3a882a64f8948e4e985fe507832f26980d290042a74aba0423008eda3fda0425098b2a50783324659da1002e0422a6800a5238da68489a9a4008ee684197765daa4a257a400b00f832e1e28d3a810800a7a082a5093d7767219731002c24e87e8792002478b78d9a9a4008ee684197110cbe0420cb45df810942217792aa50693ca05782721d8cbea0d343cb8108a9a31da1fa34e8d6a37c9d9e52494224aa9122506815e29a8872269a182474942d0ccd3a650992ae2ca89ca50798ea2698fa63e1a0710a9e1fa002424f18ea1fa09397325cba4a2575424f2d28a7226c9e360ad878a1ca8d961f68bc23af8ec27fd90062168bda3d190b2315a3ea0f2824e1ba400b099800a5cc8332057834e3b69ff63fd986e57287520a943334c4a4a24b7400b1e2872a1f6800a7fd961a4d28f7e411432f2bf9749028c79283d8f01002ca720998b4a2ca89b278d82b61e2872a36587da1d88bc23af8ec239e900a2168bda21d8f4642c8ed61baa3ea0f283568228d1e0288c1e0cc832e387800a4068cde2174fa300f8fa23939e7e50e978a0998a720cd987a34e97fa83fa1fa58d4fa35e5944661283361e48a4634ea25287ea0fe59044b339384b137fd74a342ce4e5cf4c8b39394390cfc72a1c993a50c8d1e625340770b08b5e2a883a60c880760cfa35930ec2a21c3403369b808200c818d093cc1e09342270899845300c336841986650949c71e487a25aa483747388360ca8b2a0d58eda7fd8a72427883e82849174c292da1f2894d236cc46236461b2ca89ca0579c5a24542a32978c3a91b424f3478a722d28b2a26c8b923528dfe41f8e1e3e78c8a186824e405425354b872655340f30b08aa288b9f5e03c82a220682cd01dc2c22a88da671791ca01d89c60948fa12fbd65661b41e33658b4a8aa82ba0784aff60694461d898051e2ca72) (ReplayFast.packedGroup 6 0x2e4860a1c685f28b28f763e18f4641086e240a84365844b9356e96e210d81ae71e838a6ec48ff57a978281c899e06b99991f3de824ca92f64c1872674aa0711e5ce3e3d5803a8908cf60078b91145cf5623f43472a48d6e0a39d6e4ea9d210bdc00a60f800a00f93522f083461b587960bd85151e5d49e0578b22030978650c83361f0872a17c8f650d1df625ce41434ea828e75b8e567458de500fd1d600f800a1e5895e3848b5e0d18c8a0b083a60d087ce0508dfd1f3c3a67a087b238486d61f6881a738434725783463224797002803e1e58e4e79f4797393895e2a48bee1ec8c1a5e296ea0cd8e021f382621d0905a58d85ea21580a23dd88f63d79b121e5819d306ce1237f978a5ba872a80b4bef257a48e2fb48d321b88d12fbc95e35b8e1237fa1fa58d9052823a071257ce1202ee29e60c403f47580ba00f800a2578fa261291864a7981a5e58c1a5118bee4eb8e16268a2512fbd4469238d6e37fa1fa0cf8bee5904c1b0b083a689d4c0f2689f292fbca7e0ada0723df8beb7fd82fa035a251257e29e60d41438b48f1209f40bb367803e7d8909a25789ba2a48f5600e87b27a091b28908cee02e88fe2e482c20e99c7a0508bdb723858e72a4b932a4a0ae3598b9123fd09a2a4a0ae35988fd257c00a7d8980e030895e00e87b289098325e1883a6eb898e0e99ce9257c00a7d8973a030909a0bd8bc250c97861ca926e1f08bda2fa962e87e8d6a3578c0e753a1267da838a8018a365fd8982257981d2fae0723e19042753a0052f6e456336883a3ff97f52f0c00a60c494f09880a10d1c2c20e9828e7d742af1ca8752573403f00288fa46782ae00f919e3e884221ec83464eb979625394460b083a634b8519253ca921d08e6271d8dfe369a252035a25659044233e8a21e35b93aa87ea48e096944637f872a6128b2289497968cf96410d1d19e61242af7d8909a0ab968a3d5803a1ec9e82890894e2e482c20d183a634b84220508bbb7239c665a5819d2e4c03a8908a9282b8d5a7da91e2483911e71d9205253d19e3d5968a42688ff00ea2422a4a0ae356927a7da42af46788fa094d49e60c403f5279835002c2520ab8a9e7c8800a933803e4d695aa605832a057997626997fd185cb2a2fb42af00f800a18595a900fc25200f88fe920800a1f88b2a4d6978e0ab943e09c874217c80a1245c0ce09988a22668e5e751886e053815a24f877b334819d00fc25200283ae8e2a4ce2df8a6200f82ae5e3981636f97fd00fc00a00f8b2a5e494426069172600461b21b86190abc00a5e3943e4a1928e0ab461720d943d0abdc868c987ce38083361e4a1063b48f5e1df8c8e291877a3478eda3fd90b22ca8a722758bda2d28d4a2e4907e3648f9e387861630682ae8cc48ff002803e61348ef29a898a6f548772cda209216c98a759478b76499151d8cb4689b461b237893512cc32a0cd955d0c8ccea23b429b2149e89094c03e615800b00284b21e282520c8a0421d887e60a687a22538d3a7c3832a2ee973235e972d0a6c762272861a0a6968d186c7e6422a0423659efe0ae96d24c18eee3f18ef20ca8b4a26c96ca29a89a68a28fbe18696e22278aca0ddc8de0dd47631d895390a6d48e89c82991d8c7a209c908a81095924b5815e1d895890c8c78a00284b20948bea39387e63e0885a0c896e9216c8765ba482f6e5a1290a6caa276782ca3699b2a1c342531e28b4a12c800a00f882e810908a094832a1f9829a0b2948e7c3a0e234e8c4621689161e48e026a5825a39580c62f0934a23f93452f0df0e36982ca17f88221c2869e79049174ca976a3ad9775216cb2a4bd95ea58696120579da27cf9e0d0a6c03e00284b21e2882e094832a810908a2ca89ca207829a117885a1e4891637d8de634ea2822f08cc137dc7e62728c6a2228bc24c6972e17f88727974bc31f9832a1c9882a6799ea5245e0422459731216d7124ca976a5dd9efe17f80d22699df63bd429b00f800a12c878a20b82520ca908a810829a4bd95d657a961a1e488290a6c32a2a89d9e810908a2ca8c7637da1fa3668d3a35a829a1e48e022f0885a330d31a5cb98667cf9da1216c32a21680ea20a819e33690da4379f552f0d732496925e21680ea2ed819e3368cc6341429b2ca97125da97767bf9a367684253810908a094948e7c3a0e234e8c4654b95924b58eb656242538108b2a554829a117956256492d609483361e485fe789429b8108b2a558952e56492d656283361e4a1fa6198a6a21c829920bc4b21e2800a20b8bc23938da60ca805a3c482ca8b48b4a2a889ca79f978a3809f0e838961e34e8c465fe9a9609691ca39583be031823689788fe33098112f0c00a2fa87892bfd48e3b8870d245defe3bc8f4e365a04258687266a2485b0ca9efe3db8eee454934920bc78a00f800a12c891621683be209882d216c4b2002878a24586de2fa885a393832a5cf9636365872669c49172fa8b2a393973e7bf90627df825a3dd8c1e81c9635216cc76))))) (q (q (ReplayFast.packedGroup 2 0x35ba1fa6068eae59045170bd984a0d1ca9226e803e2d78d9e14587960b08a5e0d1889e7a0803a1f39f628c5a24246c8cda33d87be4c6968e575973617c873e26781ae66688551f3cd9e1e582c20d1803a7a087b22a489ba2d78a5e2278b221b5a31689091b24e58cda33d87be1f388fe) (ReplayFast.packedGroup 1 0x35b8141108c5162c882f60d18fa22a4803e108935e37f9446416a48e5e596f659083361d3442314582f60d1803e4d794465e59c765bd8422)) (ReplayFast.packedGroup 0 0x143)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,22859012653),(2,16128442909),(5,27425580685),(7,105667),(12,7473126096314509),(14,66975412),(15,8771854539981341),(16,17070924277789),(17,8984614882062993),(18,22181617672),(19,96813),(22,58550849),(24,923708835992394799626),(25,6909078241572869),(26,31326309005),(29,4041641213923721785),(31,16315023723145),(35,12943464939573),(36,28507736725),(37,28507736741),(38,2165426927223971337),(40,435058354578843878046228),(43,4439367835569164935),(46,34150131796),(47,2356399024336978132633),(48,14579820427805),(55,6062176724128388),(56,7506732205027985),(57,4088545417140809),(58,4476813809827357),(59,3500750621911618697),(60,33479278233),(64,4584082397618343054),(67,22588498057),(68,19662509981209),(69,31988207241),(71,31316856454),(74,2309849960703174187652),(76,19670830431770),(80,17139785609878),(81,27702433451),(82,8530729735639207),(85,9998206727889413),(89,19526681647645),(90,31854777999),(91,34150109224),(93,8530935482505890),(101,27425579149),(103,88108),(110,27835048587),(112,27836097159),(115,3735817413582200452),(117,21239726143),(118,14179201261190),(119,27690344591),(120,2290930479854796317),(133,352233648524714654401217176078),(134,1750392826890819592),(135,4902735617156455436),(137,435196650728413934655496),(146,8387783135665802),(147,3681346703027616281),(148,15421639006237),(149,12252775786643),(155,8595173534886425),(157,24202298039885),(158,22967089926673),(159,1968078748044876128906),(160,3843905110712587398),(161,7612285319457925),(164,785375704139084082193),(165,12942121672749),(166,6697958698940465),(167,28501422229),(168,4439367835573112470),(169,27566088748),(171,4041640379618193945),(177,8986886527348377),(179,3501489495608205956),(180,14588946967061),(181,3735819338133609604),(183,4439367835577029255),(184,4439367833563511960),(186,8386822673037360),(187,19248976242696),(189,2300662332473185698333),(191,31854777994),(192,30252809881),(196,17133742142089),(200,61709966),(201,1750639056302920217),(203,4902630614204955153),(204,4583551050282745895),(207,4581578658208313911),(208,11016496292491),(209,2356453350584797397533),(211,19524392069132),(215,32125832847),(217,5160506106352254490),(218,19662099985430),(219,19662099985422),(220,1425428597134090271),(221,501431491454226884990874646),(225,14041359653513),(228,15208520952974),(229,13078217176214),(230,3429360007815117333),(231,1750639056842407450),(232,13078081645710),(241,20075359784997),(242,17484865378369),(243,24060665864),(244,2180397364566133119620),(250,32122162822),(251,191269),(252,41452095),(253,20081801185813),(254,367136756356589566145079823364),(262,34132755007),(263,23101206576),(264,2300660467220428653085),(265,15691170269828),(266,15692244011652),(267,2356454091252603126946),(271,8772542816397457),(272,30248877721),(275,7825802244214951),(276,30917873831),(277,30914203270),(278,30917873286),(289,4185964470067024423),(300,17063668103707),(312,8777842679958165),(313,17142337858227),(314,45176458),(315,61429931),(316,31452124810),(317,62215821),(318,61429386),(320,8597928099768365),(324,7473129860442765),(325,2300660465432910660125),(326,3392769648278140987),(329,16243074618508),(330,17556934847129),(331,17488075866689),(336,16243072505901),(337,16243074091053),(338,16383071567505),(339,61953679),(340,923491852253352173572),(343,24471752329),(344,31320527015),(345,15414813334153),(346,17144227412181),(347,31317904009),(356,2183160955518882316),(359,16034767653517),(362,30914203273),(363,38401752601),(365,45176461),(368,31853726349),(369,16799546037364),(370,17144228168350),(371,14581571561536),(374,695086813195011162019746830),(375,17479207780927),(388,12528184492607),(389,1533938094539289620),(390,16247378187845),(393,24202294082065),(394,17135624611481),(395,11842739051140),(396,1903295973447884880401),(397,32528492178),(402,5921852606411294),(403,8597929985124405),(404,3418389980396057),(405,31724754084),(406,16791486146613),(407,1750498318817181210),(408,6626090876424741),(413,16792828323893),(414,9776969032201),(415,6677217972756),(416,4421844090102305960),(418,22586398345),(419,548644650502140644844564),(420,2182737021973579805),(422,11564908352134),(425,17136699139225),(426,64317077),(427,1533938094539286545),(432,8601642183781028),(434,2069319878216968860184),(438,27690279439),(439,23102519837),(440,10911423485731878),(441,8953900621160000),(443,27417975433),(446,4006810752265318055),(447,114040674303065866767379479060),(448,49901219),(449,4042698395979120692),(453,3284190116301782045),(455,8671255282406038),(456,28391767314958),(467,849632958894326690321),(472,7444245411029359130),(474,3392981441835988488),(475,27690344069),(476,11052161512006698),(477,30254925972),(478,62233132),(480,760321565868956895386039834),(482,3140005337042775218761),(490,4511953607518925965),(494,25274909244),(511,1912883895376754261526),(512,47791167),(513,8777914221419170),(522,1172757472211851555857),(523,2069932896708852265620),(524,17556937978518),(525,5849887816217),(526,17555600222286),(529,32125833383),(534,5851886384353833),(535,31729158669),(537,122051),(538,99982),(541,15489449941644),(542,11406618723912196),(543,4474267034227220),(544,553523687644518204576262),(545,739186787666307326478),(546,30657321157),(547,28507736708),(548,30655220356),(549,4581013916045557277),(550,1118156606040701152273),(554,9999035523676692),(557,34273578143),(563,7586881547922321928),(564,5915661191067503624),(566,1551522952028839123104264),(569,256661320673644413977103364),(571,2996110820121608),(573,30118296093),(581,968870541321480954982929),(583,4511953607518947994),(584,7188488948357770),(585,32123213455),(586,2784860963086856),(588,16798213057228),(591,31729223820),(592,16247380089546),(593,29175148198),(595,435058354578843878046233),(596,7516304312079519258),(598,11759150178276422),(599,30120410708),(600,3875720115796497),(601,3875719578923537),(602,11759150042745870),(603,1182800049685013090874511),(604,16450705760399),(605,31998186694),(606,27836124302),(607,31998186638),(608,31998184590),(609,7297070828166278),(623,8636626584839842),(625,8949216944880157),(628,11970670340647492),(629,850138489812765391385),(630,4259608950400701608),(635,8989156288065183),(636,17554119163042),(637,15147331848340),(638,16796599294612),(639,16796192172697),(640,8072368135432852),(641,1750639124755791386),(642,8072368540183188),(643,16455271533199),(644,21319292572191),(645,8738253811249704),(646,2994939356789273),(649,5156593958729039374),(650,7642263195390348310),(652,11013942452241),(656,1178151740606210692957338),(657,4087236378506265),(659,11014210888209),(683,34273574542),(685,14179201261193),(689,1018473647945519507741355025),(692,11426506760747),(693,7786519121491432474),(694,62740111),(699,61922921),(700,8248834239844517),(701,402001789234147294722585),(703,2301059110978654659734),(704,31998186511),(729,24202299093072),(731,59095256),(732,16385488820896),(733,30256742041),(734,30256742033),(735,59093152),(736,10033602097852948),(738,31181586473),(739,2995146326294041),(745,33349817000),(747,51199006),(748,6626916070092853),(750,6626504562786364),(751,1755833661215256374837),(758,12942120613927),(762,3887618703676202562070),(768,4493834069012474530),(770,617451154914107230924860981),(771,1750638918863966745),(772,2057554399915956258),(774,2069320298711446993433),(775,8776324537201300),(777,2291601657314299957398),(780,62754447),(782,2272956331815449743510),(783,32123213453),(788,24753123380773),(789,213845),(790,181077),(793,1389681615326159372),(796,2995146454743577),(800,3680612238407045764),(802,15413597209112),(806,1750392832935080982),(809,65886379),(810,53303467),(823,33475893445),(834,15417623740982),(838,16448427742887),(840,8953906156915894),(843,27564006033),(845,8813030684322482),(851,2784864855931409),(861,33350342356),(863,33350330548),(864,8777913559263412),(865,14110754415240),(876,2356472129819516875793),(883,2994940296313369),(889,65399016),(891,17144231348952),(895,17484859605558),(899,13494271379521),(903,13449173917031486),(904,17141399638690),(905,4473985939682913308),(907,17556672713919),(908,34291182830),(909,34291182782),(910,34291178686),(912,17557085609150),(917,17131724417160),(918,4511425704497862283),(919,785430348292074779144),(921,7298155903778819076),(922,30914203279),(923,7498148007314492438),(924,34291150495),(925,219983),(926,2345009025240892978193),(927,203529),(928,600638190020214928398),(929,8738252460687935),(930,2093335253306581512),(931,8775843361131652),(932,13096641922888244),(934,9610633040638993),(936,217873),(937,378389956819591828347912),(938,221969),(940,14112771098769),(945,1750498386051349014),(947,15240887951174664),(949,213789),(953,221981),(954,3417908541405713),(958,10102389892739120),(959,221983),(960,7612422758410385),(961,222749877562382120069116945),(962,203557),(965,15973836477092),(966,215849),(967,4261783715721736),(968,1750638641696484369),(969,2356472129889053720090),(972,33484826837),(973,33484810933),(974,3536461238472030737),(976,2183160609359280660),(977,211767),(979,215863),(981,34290903733),(982,59091616),(983,211771),(984,213819),(985,435058354614027574064140),(988,7444245549811274778),(992,7893681755683357),(994,222017),(995,14661582138504),(996,24337795628),(997,185157),(998,17280321821324),(1000,17471675595293),(1001,3958486748523880528401),(1002,7732335187937758230),(1004,850138490570293909512),(1005,215881),(1006,7659221030466258952),(1009,213837),(1011,217933),(1012,34290130141),(1013,211791),(1016,217935),(1017,5984022775561750540),(1020,30246252693),(1021,215893),(1023,7572182309449),(1025,7444104811786046486),(1027,7516303143849202714),(1028,215929),(1031,4087236386372121),(1032,201581),(1033,12527377609257),(1034,24202299085329),(1035,8600954972960825),(1039,3027448872040132006408),(1040,220001),(1043,3419217037377049),(1044,21320097878553),(1045,27686616591),(1046,33476931241),(1047,5912985871642284561),(1048,1659615777616837140),(1049,1750498175462418449),(1051,1533938095216669201),(1052,1750392832666121228),(1053,17549015999641),(1054,1533938094405071377),(1056,203637),(1057,600638190021158911517),(1058,33479275153),(1059,11564639916678),(1060,1792762621681473227908),(1062,130755),(1066,34291162769),(1067,8989152118129817),(1068,211839),(1069,7568867561991580686),(1070,30253334161),(1073,34273585311),(1075,21648949791),(1076,17557086366878),(1077,17556937981593),(1081,15490522110117),(1082,30254907025),(1083,2236207099733992899746),(1084,17058553428509),(1087,17066889347647),(1088,17553713610385),(1089,8738247345992217),(1090,10104592949878345),(1091,3665026476184084),(1093,38407009823),(1094,5119507910001701913),(1099,4262747667444241),(1100,9768783601681),(1102,17552106155673),(1107,27566103185),(1109,11056285351696922),(1110,292995180542371919839897617),(1115,22725807625),(1117,45122097),(1120,17058561827345),(1121,66684513),(1122,1533938090377750545),(1131,1750392626507691025),(1132,34290891956),(1133,12942391724172),(1136,3392699678536782863),(1138,17135753573012),(1139,2995146723179033),(1140,4494291604902610082),(1141,33479278225),(1142,14181890072719),(1143,3811435706829984263705),(1148,15491049798800),(1149,1118157802722487996950),(1151,2291601092023177007764),(1154,25277581452),(1162,34156414561),(1167,6909079045310524),(1169,19664390602266),(1171,10281332988987913),(1172,32945055924),(1177,31182098473),(1178,62229133),(1189,17484867479616),(1190,17552508808857),(1208,3537442621590114876),(1210,16249252829860),(1211,62740109),(1214,658677090913952324583963153),(1255,16240785823880),(1259,17478931743284),(1265,8738255421894713),(1267,6415945658826809),(1270,19662508932634),(1298,12528158519831),(1308,2292091768809470489),(1312,1389399799974607377),(1313,9998210889430041),(1314,572006982617041127355406),(1315,33479290537),(1316,60904099),(1319,14581570246685),(1323,2678969353654309),(1328,4294053208595128874),(1351,15965241806889),(1353,15146924716692),(1354,32808217284),(1357,29220562311753),(1360,27691655311),(1362,121063),(1366,10454100621848),(1377,4258307123239483448),(1388,378389938381259914091532),(1392,66711776),(1393,23380213668425),(1396,16451790002347),(1399,65111649),(1400,13237654558633497),(1401,4475607460997318804),(1408,4294723363639204996),(1409,33484296391),(1411,32928516757),(1413,6677218756628),(1415,4494256693794400930),(1417,27425327757),(1425,8989158574228642),(1426,8989228099029160),(1427,14038809517709),(1428,65394857),(1430,14252095658155),(1432,16243072505900),(1433,1736990112672209195556),(1434,1443936741721647121),(1435,62495405),(1437,823619611160608790232206404),(1438,1015996775757782990362),(1439,19662099984910),(1440,31724750988),(1442,33480354509),(1446,6626366317426733),(1447,24176261684),(1448,3392699685384774186),(1454,16035841395341),(1455,5588725115503012374),(1465,7262014209815572),(1496,2356472139665642200231),(1529,19257708261896),(1556,16386434642598),(1557,34156429377),(1558,7984500744212),(1560,572219120138842524627478),(1561,9997661133616145),(1562,13237654550507049),(1563,23376050819604),(1564,17555458446986),(1567,8949346196026908),(1568,11839114910345),(1569,9904344807952),(1570,22586137225),(1571,33065617046),(1572,5119330611738457105),(1573,3500891359399975558),(1574,16105633552522),(1575,12461489343624),(1576,17070931634752),(1577,6626366312708132),(1578,8989294794986146),(1580,1425851493430864913),(1581,21244223109),(1582,4902736169602916878),(1584,19662502638609),(1585,25280464532),(1586,34290130123),(1587,9575652814234124),(1588,8174409967804548),(1589,60661390),(1590,14041767813261),(1591,16310720350852),(1592,11760318409382417),(1593,34288008375),(1595,6019629290723229201),(1596,29175148210),(1597,3393051811661551748),(1598,8316455413437068),(1599,25278367372),(1600,104107),(1601,47217204),(1602,10877042236038),(1603,8597930390147732),(1604,83517),(1605,15483263068296),(1606,10877042234505),(1607,7262022546824845),(1608,16860475116173),(1609,5047132831447527958),(1612,15760022902922),(1613,3283692928193802768),(1614,34279888014),(1615,3811454284452924240913),(1616,2183831177381321289),(1618,4583551040603061791),(1619,34291178679),(1620,7473127158227012),(1622,34288004767),(1624,33480855193),(1625,1425851497592925201),(1626,3537446405188655676),(1629,2819220700668428),(1630,5984022706571452940),(1631,31865280709),(1632,8989156282296994),(1633,14661583975062),(1634,7659361836674353164),(1635,11758256690334734),(1636,8738255421866553),(1637,4263158916333085),(1639,6626366581143600),(1640,9856648233628182),(1641,17070645),(1642,3419216906848264),(1645,13040393792),(1646,22967089928777),(1647,15489719176334),(1648,66962127),(1649,11497396838026),(1650,31333109385),(1651,9575655494917128),(1654,1172955806864139891208),(1655,6415191363628680),(1656,7755157956270212),(1657,14595947268624),(1658,28507671068),(1660,24467488279),(1661,17556937735330),(1662,10077323415562299),(1663,7465763967638080),(1664,8988466238494784),(1666,5987717959399545356),(1667,11759152459979295),(1668,2585431585447359820310),(1669,17557085580446),(1679,14183630446221),(1680,33341620820),(1681,32939009701),(1683,11547633910583816),(1687,17556542155934),(1688,10033600883601940),(1690,18274600968),(1692,4155611589918234),(1693,1948551218563944980),(1696,472901975265379155712518),(1699,45113873),(1702,23380213643801),(1703,18274608136),(1708,11407237869474308),(1709,14596093074065),(1718,8989158027117721),(1719,181057),(1721,7755433908447369),(1725,5005812305239049),(1727,345333391439504313953297),(1728,34273581227),(1730,19662502640153),(1731,600638189952169164314),(1733,27686674053),(1734,8175715634696237),(1736,7471467680004637),(1739,11969020128410137),(1742,11760047558003726),(1743,6627054722293387),(1747,8175716446294061),(1748,8530935485400226),(1749,617573991800950806252696206),(1752,1894190602793263113),(1758,34290916532),(1760,7297071899817102),(1762,6619136785666577),(1788,5766898775221352985),(1789,22279223282185),(1791,8315422332229768),(1794,5047133657292357145),(1796,8777842688104645),(1798,32001859270),(1802,28507986577),(1804,65126595),(1807,8987709009642655),(1810,30089977415),(1818,30914203275),(1819,2355353026899083294253),(1824,3092013497195602152516),(1825,2995146326817305),(1826,3418942158421533),(1828,10033596720490504),(1830,8636832474039458),(1831,27418237485),(1832,8777915305133218),(1837,34123055644),(1838,16730702321836),(1840,7444243346351745565),(1842,14596089127561),(1847,7473197639869068),(1854,24203313205),(1858,1587558320749427225),(1860,28474378816),(1863,11429465846313),(1867,7473197636989585),(1868,3535753771460338188),(1869,7189384180866701),(1870,5786918890041530906),(1874,17139786148505),(1875,14581570249293),(1876,1957105229255617034777),(1877,15973573823145),(1879,24336730668),(1882,16249252828836),(1889,4472270938717722),(1890,1206282533853322580605457),(1895,65392344),(1900,4087236379032089),(1901,14589757504027),(1902,8531004201982626),(1909,16930540701334),(1912,2236206182255551399052),(1913,8388132642300042),(1914,8776738604931753),(1915,33484820633),(1916,10110297338570769),(1918,15418840658063),(1923,9998692604721676),(1927,2182526808952676878),(1928,16034766823432),(1934,60119721),(1942,1533514988054919705),(1946,29179614350),(1948,32122162831),(1951,15406064761373),(1952,24176261661),(1953,59064473),(1975,62740013),(1976,31854512684),(1980,21512917005),(1981,10866417482781),(1982,4602448914733434018),(1983,19662508932637),(1984,16249252825148),(1986,17132664728712),(1987,33484271257),(1988,10102938838250006),(1990,21491904553),(1992,59093197),(1993,16243074091068),(1995,33317503577),(1996,23101470237),(1997,17143959761079),(1998,5119331988141257753),(2000,12004196973291532),(2001,31328409797),(2003,8425243860378778),(2004,8777913827689634),(2006,62509165),(2008,34290888351),(2011,17486887361703),(2012,62215823),(2013,17075374762163),(2015,211743),(2016,17131724417033),(2017,31320001161),(2018,9893142582298644),(2019,4494221511301360290),(2020,34273584287),(2021,8776193013542550),(2023,146201),(2024,4439367835583073942),(2025,32930621074),(2026,203589),(2027,207629),(2028,9893138809500692),(2029,9998692604721684),(2030,4602273061315110050),(2031,55675557),(2032,24474904213),(2033,53578405),(2034,4602449322206653090),(2035,24202299080721),(2036,2356454054208233892504),(2037,729819512376408686106),(2039,16930540704391),(2041,12391577135651401),(2043,34289608370),(2044,8989294401258658),(2045,215833),(2046,65392839),(2047,5174288396266005526),(2048,1425428597134086687),(2049,24202295917081),(2050,16035842445477),(2053,5660817893913029149),(2054,9857472864203286),(2055,9856648229432337),(2057,8989020060222626),(2060,295535712162958065967576086),(2062,59095200),(2063,30256742553),(2064,65389261),(2065,14661852410516),(2067,8811239547181722),(2068,9997656972077073),(2070,14868008937993),(2071,3897948306243662481),(2072,6696446465954321),(2074,65398935),(2076,21998972464681),(2077,794261434094440005129753105),(2078,4902701257823887886),(2079,23380884744733),(2080,10913279717174822),(2085,7442766773364734481),(2087,19498864653),(2089,14538715573272081),(2091,34290919640),(2092,26488166565),(2093,33484826777),(2095,5912387943879447048),(2096,14539608926469646),(2097,31998188174),(2100,17557075345041),(2101,115413),(2102,2092913033848825864),(2104,33481125529),(2106,121961),(2108,1533514919464677896),(2113,9998211568384537),(2114,19662099985433),(2115,14661857919129),(2116,16248049867460),(2118,6626352332300333),(2121,8989155074337442),(2122,14868009003144),(2124,34290913496),(2125,4602449396168492194),(2127,1533938094002418198),(2128,5916926727877330952),(2129,5588619561984085017),(2130,16247378778764),(2131,6147068119103343638),(2133,17135753573000),(2134,24202299088921),(2135,600638189952170999322),(2137,23932512403),(2138,14536653850295825),(2140,65389216),(2141,794076782710791342316096580),(2143,595841864647958121852769412),(2144,1071499419523797518348),(2146,59095239),(2147,65389276),(2148,14041896262276),(2150,17144229513944),(2151,28507736713),(2152,11631872741957),(2153,11757088458445326),(2154,23380216818244),(2157,10465396724358),(2158,61710022),(2161,17212682104501),(2162,1533938094001367048),(2163,11839786261130),(2167,31719770761),(2168,10464725373572),(2169,17557083483807),(2172,15147331783189),(2174,65398953),(2176,30655220365),(2177,19670831480345),(2182,38401764895),(2184,16868814727348),(2186,17488064594497),(2189,34156376161),(2192,34291184366),(2193,11635106588817),(2196,66634312),(2198,33484788377),(2200,16247378228876),(2201,17133874524820),(2202,28507736717),(2206,11839114910340),(2212,7425597418674359364),(2214,1206513730503194565161998),(2215,34146927188),(2218,19670830431773),(2219,59087513),(2222,1750639122602799633),(2226,5766898775895075376),(2228,33468270233),(2230,4602343361617167522),(2235,34279888070),(2236,47270111824),(2238,15145852540997),(2239,4902736167321215502),(2240,4602484650471949474),(2241,159513),(2243,59093195),(2245,34290881177),(2246,11841933744778),(2251,10464724324998),(2254,38400704029),(2258,14176651124361),(2261,16449637535375),(2263,31856872077),(2265,17557083487415),(2268,22349963628584),(2270,12942121703469),(2273,19662099986969),(2274,59087520),(2277,7505286945907333),(2278,12942524358284),(2279,11759150178277902),(2280,14038137640073),(2281,14041762306697),(2283,5590347445312712214),(2285,17280321821380),(2286,185125),(2287,66965711),(2288,8986267379913378),(2289,14175577119366),(2290,4602061611485199522),(2291,2898338761752726228506),(2292,1659510224232135193),(2296,17075375794355),(2298,5588936221332884502),(2299,8988400770710690),(2300,61429391),(2302,62740651),(2303,16860476166309),(2305,32931145907),(2307,6625946055496231),(2308,16035841395332),(2310,31328406153),(2311,60661450),(2312,14175577119369),(2313,10280714513697293),(2314,27836108423),(2316,4042487288117362728),(2317,17073763355304),(2318,4601920599122347170),(2322,5639131145183759),(2324,31328406148),(2326,33484298981),(2330,34290913505),(2334,4261164706184730),(2336,59063961),(2337,17556945845913),(2339,33476144821),(2340,34291184335),(2345,24202297252425),(2346,8989158038144162),(2349,600638190227451559449),(2350,7611458537466001),(2353,19670824137745),(2355,59060881),(2356,4492423457056567953),(2358,11686650724760081),(2359,11757019067589134),(2361,14039212169865),(2363,3876132708717076),(2364,11263474170616349),(2366,11759150042456590),(2367,4902700979855825932),(2368,2995146320525849),(2370,34273575071),(2372,16317976496685),(2376,31863179913)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28411,get4 s28411 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28411 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf95aa50f935a46086510b7ccce0d1428b00f9841030c0c60be8a865ff40bf78e819d028c60a1c687c61e486fe028408f65690c636d82ca2049dd626e8a960b1929a02f8c326d540770b083a60c6405b367864a35b8d5a023403f002803e016a0d601d408f367803a8c0407701d908a810980e4d4815e568832a31997f501dca9a8358076023905a0b7408f01da0d6568832a023973a50c8d961ca9a7258b8c7649c926e85c9ca2172408f0ca973a50c8d961ca9a7287e962d01dca9a83582e20308076416808e50d96321f79b0a17a87523be408f2a6a0d62db8ae60c880c201d8da60b8808e810980e670909a8908e3633687be0cf828a50c433f33b8ce66708a9a416a0426038d6a3579f8e84c814a0f5926246e885a4904077835983e0c882e22a68b6e2b9a0d6023a04260399c201d909a8908cda3398cee0cf832a0a293d2504967a50a433f7e3802a0f680360f791fa4449262079872a06c83722b49bb50c8ca9a835a0ae60f42e383595a10b7d5a21f9943258b97f60aca3861d49f110a2c32a842a3d23bd96c654d96d9023cb162db40771f287d65c1405b00f800a02383be0168da601d833e10889ba2a482e20c8851610b91ca855828a39393ae4169642041873e64a82dd10bc32a2a48b2239393ae511905a271874e590432301d833e1088a920c882e30ef9b7a33d87b27a081de0b89b9e1b69305108c33e4d4949e26a815e76d9976568433f01d8da60ef983226e8a9256984225ba984a0cf943a472a15641696361cf992a02b8699108cf820ef9b7a33d87b207782e26e786da4c042e34169cf90abc1a66e7407701d82ae92382e10c8ce4e4d742e30ca93520c8949d0abe48e56840779239831016c08e00f800a016842201d8b220ab87a24c1968e77c9efd0abc0762c884220ca82ae1e58e4e4eb8dfe4d787d6418a15e09685fe307964101dc4220ca82ae3e080766528dfe4d596ea17ca15d01de3166de91b201d8cf61ef862a0b885f20ccc1a63a042e34c59b0e4bc42af0ab84220cc8b2239382e25d289c64eb94461f5a3d10b8d1b20b887be478852a44743334d5833237f92020b843333e087d67bf8eee3bc9f7e3b59ff63dd943a1ca96ea21582620d382060bb42e32a48b5a3679b7a82b82e20cc44230ab95a62a48e4e56b8bae4668d9e6dea0ae0ccc64a10b42af6c882ae568432305789aa65d42af4d4983252794825ce40f31f59085023c03e03c82ae0cc85161d0808e39387e6369864a0b286ca8b4832a2a48f8210896ea7c39d9e58d85ea3568bb61cf8e8206881b20c89821023cda60cc864a0b286ca8b4832a0238a9227187ce10893ae7c39d9e59098063568bb61cf87de17a8a763a0865e068832260b47cf02389c60b28da60ca8a9226e96ee1f7842258e873e17a8e8206c98262d582a220887111d0c51600f80f20ab8332023883a1d087ce23f47430ca89c622a8742612483b00f80f214582ae0cc883a89688ff393832a01d9636761973d20ec5160ca82ae00f80f202389c620e88ab22a93ae37f87d66c3964122ad94a5d096ee6c3963920ec03e03c82ae89683311f3ce4e31d949287e928272847432968b2210f825a4188dfd1b2c01e2d59f95192ca923598ded145c03e03c808e5698e4e00f95ad0ccc08e0cc85163938516271944629f93ae098874269888a9145d84a50e833f1f9833d0ccc08e0cc444f262a1a5108ca92416439f1ec9ccd0cfd6ea1459d090ccc39e56942af03ca48e016c0f2016814335b8141016c0f235b803e023805a0ab8e4e37fa1fa59094460ae9efe0cf8a7e2fa8ef10abc08e0e7405b00f83ba03c8d6e016808e2a489ba569832a652882637fa1fa11382ae71f83323659a7258d42af0ab86c9023ca924268f561f3808e8b49f0e84da0e1023de821ec905a46c87be6de8cf60ee88fe2c884220ca808e56e93ca20e96e1108d38a54e952e558864a10848ff1ec9e820ee905a1ef95a60ca808e4f095b65b7883b1d49fd51f3cf561e5c03a434462b01d968656da0025b7452b1e8a3d10e7ce4e56b414381a814103cc03e002839e60c8b22527a29e03c9b790e7c03e002839e60c862a14aa29d18ad83252795a25e194321f29d510e7d8322c8949e5e1a29e49c99fa49b9f7e42b903250c9d4e8564347105858103cd5a203c88390bddf8e87e40f30ca839d00fc2f603c82f60d1803d108c5ea253403f002803e0bd80c24d494325e1833617c87c6810980e2cb815e3d9872a1d4973a523962d0d1cb3286342f70bd8e4e002803e0bd895e2a48e1279f834610887b24d58dfe41696ea6e29635108c3469238d090d1de7e38486d6108881a0d187b25e296ea18a8bbd0d1c346108de7e1b593561088d6e50ea1fa58d80ca17f99da145ca865fe442330694390d1c2c205040a31c687c28b280a23dd8ab273042f700f82f62a483463e8851610887961f387b237f935e4eb905a6e296411f3dd4a37f479710882c20bd83463e886d605097965bd87b2182871a18a9e75) (ReplayFast.packedGroup 6 0x215819e17a8e7270f92f662a84061354333085864a4d795ae51197960eb82668418eda3fda38a601986e60642df3349cca0619bfd085c69219286fe17c800a1f78b2a0b78db620d832a0d881ea29b8632670909a07790560db8eee3bd8ed63158ea2624819e0cc845e6e683b62a782ca0859f226239bbe5b4980a3748dca0ff9bca2749ba662a8db252b433307a99c2415832a1f7836e3bd8ea23bb8ed61c68a9e7c883321e486c90ccc32a00283326198756586471b00293a255687de1d583310b7c36207a99c207790566e683b62a79f220b7884a6ef42df1f7836200283321cb82dd0ccc32a0cc46ff1a4864a20d832a5118a9e7c88e7a60646db0579d311a4c64a1a486fe17c9ef655883361c68a9e7c886da3a695911c6cb2a002938a099915a56246ff17ca4821bf87861e486de6449e8255692121c6971220498e670f8ce61cfccce10592e91c6d9c25e081ae0029e1e5da46ff0028b2a670801e1bf873e0b68db620498e639c9dd63368cee2b98dfa2c18e061d083361c6826684183224568ed221b97f264f869a5fb471b007a0d643b87191d0d3ea5e0976a09989165b9473f00297124f787c61d68af51bfd9c22ca800a1cb9e5a4fa942e1f1833606b88563c18f663dd819e053815e3f586fd1c6d42e25894211b2d9c27c897821b297751bfd42221d941a237a4dd1b6d9c27c8959a56486cb06ba0791a6db5224d469356b8fa21a4a4825114693002864a2ca82665e5833645698051a3c25a0319915192e0d600f8042192a4ce4d4464b835803e0108a9e192832a7c8983e60399c2057981e35381aa264884e56c465f2378b01192e0d600f864a01046338358632103800a00f80429339352392a0d600f863210380422a787a27c8983e762980d0e4c3922dd465b933935d18cc63200287461e8863a835803e35f87b21968d467a8465b835864b92095a118cc00a1d187a2835803e0108a6e2ca827235186921a386060f9863a0a78d7e196462b49181b20b8c2e23bd45cb682877515ec99259a454b01c8c8114bc32a62c452b2199601145d9a65a744b308ba2790c8cb2a0c8444f264a09510bc22a62044232ca9b2d015c0566ac440f66580090fcce52002403f370803d0e6ccee3398cf60078bb50dcccf61528b0642a434736891d10d0c86692a433f2a291dd0c8ca7227542e33f882890b7d54e18c97310abce4a002407782c90e5002c00a00f807660e427f0ae9ffe7bf427b36a9a15030cb827ed40a3162857a33184f901de0d601d408f338827901dc03e610803e0029a420c8803e88d83361e480c209f82c22a5807600f80a20b7918217c808e60598663b78ea24be408f00f808e43f80a2030807609f82c20b7974617c82ae5bc928a57787922a58b222ce89f65ff886e40a904a3e2a07258f8f8e8f080c666a98290abc7922c8803e8b28f8641082ad0b7c03e4d640a300f808e2c880c2096828e5bc80a25d142cf2828bb5023c03e030808e09f42af40a97fd023c08e88d427f00f807609f8e8656a97464d682ba4609f2e3b1427f00f90f201d83be0308a9626ea10e1ec833e36d82c600e95aa38c935a25c82ad01dc2e200f978e03082ce0e982c2661803e09f80c20b383a643c8a9601d87b27f09cc65bc860a5d142cf0308a960c882de0cf909a00f90f212c827e2058b2203097464a293da41889f27df825a3dda07258f80fe0b3a4ba10399dd0b3c7b230296f109fc03e0029a4203082ca0d183a68e5827e4268db62049dd60b3427f03083460e982ca0d0803e48a852e09f434700f95aa00f80c226e8a960cf82c62278db62d684b20b283720a3a4ba0a887120a38a9692e8b5a26e83462b98e2a2828c26344437300f80c226e8a960cf82c62278db612c803a0d1d0aa60a81b20dca2990cfc03e88a432300f978d0b8c00a00f9a410b7c03e56a428b238844d0a0d9de92e41c7723858e71e40c3030803e61541130cd9d3a93c40c300f943e0a28a7e00f80c2426833e12c83ba2c895aa4a281120fc82b23bb8ef27df82e23b59ff63dd90320d6814e07188561d4963e108982a33d90aa62a8d11071c85268441135e3811256a40c30308db6002803e01088120b69dd670c9c3e942995a39c978e0f08b0e00e87c60e881be06d822e2b682820d182de70987b60e640c300f90fe03082e203083ba00f828a43f95aa50f97460c882b28e1865229f8ef27df9ff63dd82fa6fc80c60678246061981626897fd030c28a030803e43f81c643c935a50f832246088566b7a005071c03e17c9359030c03e0a290fe0cf80c22c8803e5e3943e5d183220cd8a7e0ad88563d98f7e0539ff60be80c60c8823a091838a78b40c300f9746214803e426828a2c8928a5e3943e29f82b60d189f210b81c60e2982a108903640e8ed67fd9e0e0309ef110bc28a00f943e29f8b2210b842260a993a2c1a0d110bc85200f903640e8ed67fd9e0e030a09d108cb660dcc9965ff434717a917678e963d0cfc03e43c4323441943d0b8c28a)) (q (ReplayFast.packedGroup 6 0x10e95c217c93560dc982219295e20ff833e72182b6363927a70c8a8a228865a2b0a03218183ee2aa80c10fbc9b61a499562f783ee0fd46937fb8c6231b9fba76e465b2d18e6e28a8faa3d88fe23d486f216385a61689b3a1df464b2d182b63638a8a4258f463d786f2163877e2b08633712900510cc33e00f80be038800a394840e5cf85da5ba87c20ad8d8e49e9c32570875a3dd8f7e3d19ff61ba86f25f9860610c84360319fee10e841e3188c6e05d860f0e68d0d17ec33e038800a1d68dc678f803e02f800a394840e5cf85da5ba80e21f095c20cd87921d685f217a935610e837260897fa2d182b63638a8a22885fa5f98ebe3d18f5e40186f22b0a3cd17ec8a22d18c4603188c610784321bc8f4a3d48f6239d8faa2b08abe1df859a256433f00f80be0028e52103973e17696ea03882e672180421f082b6363927a70c95c20cd87922a2875a34e8d7227c881617e8dd642590a23d18f5e3e286f2215858e17c877e4d58aba2b083720cf97fa228982117ec03e02f95c20028e5249e840e5cf85da5ba80e20b99c860108d6235c839a83a45db1f080e20ad800a2a2986110ec0be58d441f0ff84cd103c00a02f8e525e243ef0fb8d51038c3f203843fb62a8c6e0e68e410ccca9620ba045038c00a39280e202f9e7d09fd63691e973d038c27e038833202f836a0fe82ca36d988e103841e0ca935617885ea067963603f8f8e10e45bb23489fd103c3320b28db662380be002841e0ca93561f7978a103963603f8f8e146843b10e97f9146c7b60679b02846443b4a083fe13598aa42a98220b7862a604440f1d58e8206881b2608993a33d98c90fec27e038833202f800a0fe841e1f793565cf85e217a8d8e1cb82ba7bf819e58d8ef20ff80fe3d3a3ae13143fb02f83f909fc0e209f83690fec41e03c973d09fc0be09f841e4d583fa0ca803a0cc80be5ba840e17885ea60c819e58d8a963c0825a1ec8d2e23d83563b490aa7df924660843fb0ca803a02f800a5ba87461f78e8206c90aa608427f107800a02f843a1f7973e363827e5ba860a5e240e302f9e7e107851a03880be07a83be0cc83fa0b2a10e00280be0ca984a5e287de60c85f263081a636d8b2a3bb8e821768ed61d584da13798667839636067981205383fe33485810fec0be0fe973d146c00a02f841e0ca8f825ba87de17c81a6522441f02f80e256943fb17c80f1038c00a39280e10afda9207b9bc1038c3f203883320af82c20e980be13f87a61ed851a5e242bf0da80e213f82be1ed881217887a6107883e79042bf02f85e21e9800a0fe85ba4c593220af872e0cd81122ac8f6516ec21602f85ba00243fb02f83f9107c5e21e984fe107442f10b81268c684c516ec72e5cf43fb05693550afc7d24c542171e980be5cf978a1f083360448ab208540e30fc80e20af836a0cc881241d861e1c088b601182c202f803e0679c326568e7270f8cee33d8b0e10583a22b680b20fe42cf3828ae644e8a960a382cd0fec01e8f19de10afc0e2431815302f9849038c33205483a606782be00280be79f973e5e2872e0cd83fa03f80e28918d8660c825a5fe861660443fb7c696350afc3a60af439f6509c8266e42bf00280be10e8f820e741530cc80be0da81525cf425306b877e2b2a4dd054c5ba002872e02f803e79f9c325e2935649e87d20cd85f22158f763de8f7e3d18ed631590123c69866604815258d9ca678ba3c20e29132608415300280be604872e1f48d8e0af85f20cd927e49d863a10da0821b8860e18c82522ca815678381523998f0e17e8dc635083f917ecb2a36385f918cca960a389fa5fe8d3a61a45fb61a89d23758bc66a045bb02f8f82002872e00f9c325ba978a4d5927a1f4860a0cd85f22158f763de8f463d78fd63b596be1b8a0161dc9866288843616e85be2b2981258d896a8f0982110ec7461cb96850dac0be00f98550afc43a0af433302f800a39494390afc2be1bc432323a8cf9093cb2a2cb980d03cc00a1cb80f1024e19e0249915085c5fa3c140bf0028e4a02fa4ce085824e02f865a0ca8a9e6709f224d3934a18a9345093c0be085a4ce92092d502fc64a09387de473864a0938896670832a50b80be508862a50640bf1928b2a09393ea0ca8896670942e4918eee3b59e0e0539f7e3dd81b255680be36d87de08583228359f2228f833221485da13684de737819d0ccd55a18c93ca192821609383220caa0d63a0a4f217a819e4e883fe0b740bf09387de19288960ca836200299f2205836a20d8ef27df911e44893de3d38f7627c872e284a4f202f93a10c8d2aa9409329093c64a00283321a4824e440938a5589ef6099875a0cda1060c887c63b5886e3dea4f2067914e5648616562424f1a4833219287160eba38a42e864a8358b7a2df8ae628e8e32336800a1b2826609396e61e4833672186165cb46cb50b941a508994221c898a37199511a4c332085864a00292aa43790da4ca92d6621875a64da0f284187c60318ed63dea4f2) (ReplayFast.packedGroup 6 0x75f9a6612b9d61125c49e125849a6b0449f7a5849e6a841bf06f9eda23f9b7526dcc162f28c4e8eea42525ccca638e496b21c80b923fc9067b4488b570817a31a889206fd96a24289026da4147345814683581be23fa04231a888a67a9e4523fcd0e06f814623fa0d679287a21309fbe6a49e4622f94ed258dcb654549174d0935a392935d051c7460518d151c6c3ba72a41472568d0e33b8ce61b78cf60078d9e06f99ae66c8c6a5919ff223d8916149871a7ef8145245ccee33d801e31a9ff25918c76339885a5aea1c642b936e51e94b61cc9e29220e2525fe446b11a9a910afc2be6d04853793848278a483b07f9bc11c5db921689c1d0c3d37203394f10c1c30e0c18a5d1b7c3d60f79f250dadcf2739890273a429b0f58c01070c022004810906fc6de1c5829a06fa0422a6a4ce8358b6e3458ae231a888a0da947a17a94ce534936253680d621c92e26ae94d601e81c2042436b0a681be81087168358d1631a888a2a68b6e2b8954a85c86de3439f265a083de32882360da8cf61f5848e518946a51992e251b436b51e8cfa12381c211541bf1b787160a68d0e1d1836a34583d64268cee33d8d9e3398b5a31a964627c9ff227081be1c69fbe20e41bf0f5909a33b8c6a7fc9646339852621696ba1679fba8718622211881662581be1f3483b20e814724f8b3e051471b3568f310dac7463438ce67c0414705183691c5c95e1b7d6520a644071e987190a6c29a23f840334387a2345429b23f829a149840234584c24e7440334388fe0a685262b6895a345a0d61309fbe1bf893e4ae88521c5429b34388fe20e829a34584ba1f3822e1b7429b343840233d801e23f829a1b78d0e20e8cf64768d1612e87cd0a6c3d627c829a1019a8e4ae4403117895a23f94e221485e217c819e24584020ffa4ce345a0d691484c212e8d7e0a79aa270d9ea27a69e9276a9e8e0278881257c95e17c92c9257d45e17b92b9256d4e25458e52544494f545951a39294e1245d2c64b38e4a4ae48ff34388f77c98ca27c04493124846211e9d7d124dd1a1249dc5234de061639dc122ad1766a39341225cca271a84f91d3c74e21c929521edbde1689dbd216c3d67e39921210cb5e85f483f461928120ec55630f483709a9c0520bc0f283887951f7c5e6196400308b8001196c65a4d047db6c08d191f5ccf60078cee3398b5a0e6a0267fc89c25d847d373b847a71e47cf1f39bba1639bb11f3c59647047a708482066db47a33088bf231e41032b68ca26408101175c5d66af820268c47971328c363c540f303c84d518cc79617a86311e5d34217b81710f2c90a792417b0f297bd05cc632582400705c800605e47933829ff28f28446205477f59295c11dcca3628e8c428b6475704e99c50e4c3aa0e4474f89497a51d1d4e21d0d5123939519036c0da77385a26fa471f7749dbe2739c1d1c6da2208380491bfc6fe68881f268c47176d69aa256182064b0452716185251bfc1fa0819af10a6c8420a646eb041810e2a880ad1b8ca9a37c46df1ee94e1164d7de5f897d65eb97ca16497bd12ac4aa11d9dc51b2c4726a846931289da918cc63258f465b4d68e524d5464b1929ac21289e95192c4aa1299aa118cce5258d461b6a1859668c4607530859a1659be917ec472758448f599848e1189a79176c23672a45b32f8806e21e8f9631440db16985b26ec40537b69d82084805203688be01a9ed1175c21207e9be114cc22e71e451b7469d9614c9dc910ede561759e4110ccc22672411b24094ad018c11a07d88ba2418bc60184417105987e53287da529441752f94e61fc94a90cfc33e103c7c61f894c90e4c2c20e443f74a993f203493910fcc3f206981b24ce43f34b481ae55c43ef53e887253c43a332599020dace5a13e433f52f87fa53942170028b2e5ef411326c84221868ad5000c00273c40df01c80dd03cc07263440e30999c05032cb9e72e40c35ac88725ab40bf2038a1900fc03e4b980d64cc403f03380ca57c400b03086de0fc80c200280be03882e60d883ba067803e5cf836a5e287b671b403f00280c206785e203c400b0fc80be56980c200280be00f819e1e981120678e52570978a1788519044c0c2067800a39480e22a2875a02f803e57082165e2973e4d581121f18d8e0ad83722ae8ac293c982218c8f750abcdba1c7427f2319e49044c7c604440c30fc80c1054c5aa08e40c303080e2002875a0b980be00f827e1e481520da8db670c82ae49e87c60ee95a631c9b0a3c780427df80c63dd885617a96360ff989e73484d61bd98aa31b8d360e6994d0abcdb665688120b68e729428cf67758b0e0f0801e27c83a208b841606d9931054c0e209f82ae030800a2a280be054803a39c96ea1f19d0a569427f02f9789030c40e00280be394973e1f0927a00f9c325708336038875a0b9833e03083ba20595a674089f209f8dc631b9cfd030c0be0028e525fe800a02f8e525cf85fa038875a10387920cd87c217696ea00f8432215a072))) (q (q (ReplayFast.packedGroup 6 0x5024193067920a6d38296049822a01c819222a88fa24b9d9674f9e4622e85b116ddb261639b31167c002036856f33f81be134816d121c4866d045636ae9ece2319ec913cc0020ba84f2155c55a11944f300082ea2ff83d6036886a32495c27d4846613c8af2004a25a637a1fa3cd960e02e8746002940a09985550bac0020368cfe13282e9155c716708453f2a48d5a378451b1469af112bc2365a642eb036800233f82be05b40db0ba80027dc80da12b45336f081f6792451b6d082026db44a71568bfe12944c7008a32d12bdd9679585d26f044ab0af9d9674f89b679344a710980120bf449308381f26f8448f6d09b261689af1122c2d21c1446b11a848a79287a66af448b082820e6a4446b6d087a668842eb11a82e911ec07a2ff83d61098e8e2018df106fc1be11e9d95121de462419e4911ec1be11e44831429a8511fc08615ca27911ec4aa69e446b11a9dce1639e1111ac59a5a844071019a926d0820a792446325d8e2e22ba2d9015cd120008bba2198cc6015895a002923110cd7a626297c110bcc76344405780980550f2cbf6916436b17a85ee4d042eb7659dda16f9e550afc492765a40e793414711a848e765409f08b809d046c6060ba409f02c838a642409b1929e4e78a84ae6a440030008d15003da926f09e2a7919e4e3748099000c002343800e12e88f5003cd0e051800a0009e72003843208e8119003c0023438c360f6809e339909a0478562225800e7c9a4122fc9ff20e6a1c621687a1027cd0e4bb809e0008d0e79c81460029f2616796ba15882be06195c2923a20205e874e48f42bf0008d0e30d85aa79c8146002816e4d085d622080d26a4418b175847e6a4411b01a9341027cc6a570406f838810d00be0e26588459000cd160008c7600b400300b809e000a1de5a04003345809e01c80027729d96051800a00b845e1308c6e746851a2f5819e04681ea0618552224806e76f411b000802e02784c27c9812e01c86de0639c32570a3c223f9dc1027c00269e9dca7658146002802e117811a5a09b26081853e1808f2a408809e23e890e7f19dbd046c02e0009a7a76584c60469dc20848532196411b0009d966ec8596763812e15584e9027ccba2e18cbd01ac6fe0af405762a8e31000c0025a0802e877805600083c9015cd16000968200b8c761309682014c48a1018659000cd1600b818a00081860149fc615584fe07a8146002845e130806a08b9caa1808f2e3ca9faa408809e73c858e7808056781409f6b19a866ae804a3218bd22408cb501ac00210b8053345818a000818613f802e07a8146002845e01a836a08a811a1808f2e3c29faa39f846202780524939d7a0159d750dac18a000818600b806a13f8146002847a08d836a5ef447b01a81ea051800a117811a1808f2e3c28e7e118809e014924e1689ba9118c462699411b7949d3e6a49e4a79188be046400316d819e0628002119418b34586de00b8c7611e8086062855612081260639c32570a3c223f9e061639e49120c02e021818a10bc556119418b10b818a04b846511ec02e31d86de7c9812e11ea3a270c95c28f088fe792a4221689be111fc83a792447b131802d11cc8c28dc9bf5118c3c66ae402f00b8461119c7ce6674463051843b00296090f2d39e14941bf121847a11d9ac100bcd160f2802e06f843a7e18bf201e9dca051800a11885266c98d0e7708ca224285fa119893e21889fe0a644675e697b62228996680446308d9c7910ed682746823619843cb06f9d961a49a7906fc47e00b84620f2847a11c9e96758856e10e81be01e9f8615b8bf267586de051800a119923a12089fe9149fc637a8b3a2718a42343448324f95865ef44671b781460028d5e35ba41a7329586119443b155822a1f343cb1189d3e78a84827939f862fc9e521b78146002843a48e85da1499b420f2893e27f8d0e3288c010f2c3ca5ef446705e9216591443b17681bd00bc46610e885269e807a65c996e7659dca1b79daa1299dc62fc856e7e184fe18e8632370810e04186ea050802e3769f529069dd231f8bce32c906a4208e923558d1e1c786a2769463310e8632765485310e869276545fb2fc954a31e443b119814600285fa11f8a0a10e847201e81060299b5a6f481f24d0443b149847e1b7885266b99b201e8bf204186ea00b80a63698d9e7d49bc2328881a10e4a0b119847e282847a11c9e96167855662287cd282c8521678556622999d1b2d34203497ad06fc146002954a345a43606f893e5ef45fb1008465122da927929b42082865911fc47e11d86c911fda9211f9e29119c4667659d1a1229da9119c46217e9d3d118c4661189e2911ac48e11a9d3d27fca927ef49d72b98f99273c2d24ec49c72baa261267cb5a01e86e9225cc3622541db02c81d923fc65a19cc67226b899a608467319c979e26797a519cd7fe39497f9191c6467b388c66ae464722e88be6b046436bc9bb26f989b66ea449f1269d5a1919c15126c64219c9c2d125c496) (ReplayFast.packedGroup 6 0x374802100bc06200380b231d809612d802e046822a03c411b0008062003809612d9f72482409731d8d120258c76135800e000847e046409731d84d687e80020f280620f680968d78d123578c360e6883e726411b0258c76135800e018835e11a905a4d189fe02ac64613c409731d8096344409b1568169025cc76135806200380b200ba1fa0d782464168a926919dfa63c406f0649a91008da927939e461218471003c022003806202585aa1578c3601b95c2046868a61c406f018802202580aa047855e003806d025c02201884be344800e000809619695c21248cf613d86727929e061659be1025c002018802212f84b6324800e1e5a0e220b84c6626406b2e581b5008c0960188002003806a06292f60468c961298496047802213e409701a800e0008cfe062809901ac00201a84f6046800e025818a19640970188c360008c9201a800e0f68cfe21a82f68d7882d01ac00e01a865a10b806a00380620f680023248c361968cfe21a82f606f809606787da8dea0b2065409701a800e19681be367800221a8cfe0188c360f6817614f84d6000800e334855a02599e648f41bf000886a33f806230d800e22081be22a9a9209f9e4d06fc88201883da0008cd2201817605e853e25a997e1584197065923e8689345065c1be79341172ff857233540e315c8195026c09a4bd400f00381160388001054c43a51e400f000800e04585c20188c3633f85aa12581720008cfe003806230d85aa090884683881522ab83b9054c002045800e0188c3616a8cfe170849605b4117045800e018815234441b72e88cd5064c482688415330b8151045c00e0188c3605440f70028741019c432268898e5e7400f000806600380e313d8119019c00e018811608e400f0008cfe1178062038800e1e584d603f80f6019819e1f684ae06440672ab8002018886a07a83da13f8cce33489f21f5a5221bd8aa608f9fba27884f608d8066629923e1c687ba2f8855103dc00233f800e13580fe03887962ab806230d8c9221a83da0bda1fa7268d5a06d819e1f680f506dc002334823e08d829e1ee848a701400f00080620388b5a33f8c36324886a11781ea0f68bfe12d81b60e689f27fc823a09083fe2708c3e33588fa24b87aa48f800e0df861a0ee82e66d881bf6f9859678240e30008cfe0188c36324886a0f69f6e57082f687e83ca7d49ffa37c9dee06d9c9a34a8d5a25e81ba28f84d62c280e203b41b712da35e08e41938de84b608e40f70ee9699038c29e09540db28d8a52866406300080da0388cf601880f606481b63338cca64741b703880da33d80f60648002018954213d909a07189f1064c00206480f701880e20368cf603d81b64828ab600080da06d8cfe0af849213282e906dc0f601880e200080da4268cf633f8c920f58bfe0e6a02627c89c206f91da06d899e10941b703883d600080da4268bfe27c81be0188cf64768c9280980f633f851a06d819e1f79ca906dc00203680e233d80620f5909a2ff89f206f91da1ee8ada33481b65ef856e26489aa5f041bf00080da155819e8fe848d03dc0020368cfe11a81be03d84ce0bac0624bd40f700080da01880e24268cf60f58bfe27c80f62b681c7476858d06dc3d64268bfe27c8cf6077838e0e689c2324a02633b9ff233f8b5a334865a14f896d03dc0022ff80da32485d6119855a2bc406300082ea07180da01881b600080f60ba80e2036909a33f8062029847a08c842713b8171018c2ea03d80e200080da33f842648282be01882fe008801205c8e8e84c406300080da109920a0f78cfe0af82ea03d80e24268cee33d8c9213f8cce33481761688172809a43216c8dc214f800a12a864201f887a16f80626c9442700082ea03d8bfe01e855610942eb0ba842a08b80e2036800213d80f61708cfe06f8cf63368bba3349636586962a3ff961110ac00206482eb00080da33f81be03d80e24268cee33d8c9208e824606d83d62ffa0267fc89f20e2876e10a81727e39fca68541c708a819103dc00203680f613d84d208a846503dc0da0ba80f606dcada48240f70ba80e200080da4268cee32483d62ffa0267fc839a27085d603f80f608c8c3216d892663782f607181b603b88421888d362a945b700080da1ee8bfe33f8cd21569d565ef856e12185b62419ce5175c00203684d333f84d10bac0020368cfe13280da0008c920ba855600045a37929be21689dc116fc5a219045b37939dc61689be5167c22a908458f2f69c79071c1c61c6456f2349e4908fc3ba08f45336319f8d146c4ca77b807a87844f37b59abe2309ec9124c51a124853112ac4aa6d044ef1f49ca9123c48e667850a76385a26ee42eb13b84650a5de0a1429b71064c4f611940e300080da33f84f20388cce33495c220f817a15b80a60ba83d615c855a11e880637c9d562208a92121896a76f858e78040e313c80020368cfe324892616781920f58bfe01e98de10995c220fa1fa300960e35b8aa202ea1e208c874600280e2)) (q (ReplayFast.packedGroup 6 0x64836e06f800a0278786835940a00281c607997a2486972248782b28aa8a863888ef257f9ff61cc9925071c00a09982420d382b608f917a45f81c684f873238895210d3c00a551848e5c64243002971e55b823f2028dcd075d60a1cc972906fc0e60278192002836e2a691d683581be4fc90f643e93fe4a993f621c8a6a05789a60758c7687e8d3a35a8df286083464fe41d74fc93f64a989a64ff887204393920349a2689a9ad506fe0d6475800a5f5809e06f8d3a6a690023b982660028786291834e0cd824207541bf027878687e800a00f82660c481be1aba1ca4b987324c341bf00281be5c6815e08f431300297bd039c36e2a68da637c8dea1a786b603982ca84a830f1c384be0c440e70db81920c3809e3698a9a37a869e34e8df2311a48e0028b522db948e2b78ae20df90f643e937a4ff93f64fc961e0ca95c60398fee4fe9f7e33a836630e437f9238a9a369878637a8d3a00297d60029db2560430f0db8da62a68dea1a78da60b68a9a2d48afd064d51a06494e1087c73203590528c182f9064c192933936e08787860db809e53d830e51286120df94b65319456365872a8868ef27df8efe3d38f76430a3ea21585a6387430f2a6a0d6369948e37a8d3a4db950a29c94ee515947a57182b21d480d63b39001087c36e4758191026ca6a026416306aa16a3a58162087419354692ca064847e0db8a9a02794e24dba48251587e612095028358b6e53b950a67a8ae226987b2531830e52d881e36582ba7b987fe2949c110c3df0e0b2830e1ad9f81120c7e62a6899206a835e3a594ee22898ba659947a0ae905a52d44172a18481064d2ca11f836e2a6809e1e1a0d606494da53389a603388720c3841620683ef6b3a19e7b9430f3698df237a8c4634e8e89064c2e60c38192125430f0b994ca54394f20c383ee52e82b61ca82be80785fe3b0947e315a1fa34e95c50fbd50e0fb82e62a68da65239c1251f810e1d49aa9064d50a0b98a9a2d48a7253b89a603385f267694b636982da523810e06444970eda1710dfce02531436f0df894e002836e83597d10dbc94e002837e0db933e02797ba93394061e197aa099800a12590ba5f186e693b4497185832a55f448f0ca8615122c9ca002826627344873369f590dfc94e00297ea253800a0db8916933a0d6003809e08597be50282660df986e3fb975e26c800a0cd8e0251c876256090ba5f244832c9826a21c9f8a702447f02794f50dbc36e09597e10dbc2560db97e911ec30a6b9436f8358d8a2d2825611e809e1e194e209397be5d797d65eb9d129208e020cd89b2269958204f8d4e3e998665f290be3b48e1e7df8f72336865e0db447b095940a095809e5d797be11c94e241e837d11ce0d6003446b2288a822d382ba3638ac642d409f8ab809d116c00a50242f30bc9db110ed51600297e1027c09e835842510cd50200297c910bd58210ac00a515442770a87b50f3c7921dc438f5f897ca44b95810dfd7ae6018e4a5ff409f810809d0d7e0a6386a1690d5df2228d99be8358b3680e88ea25098b633484b2678420b0ca82b208242f3372811d0afc72a0ad87c26bf40f322880ce2668e5d027c0f267082be03c8b368e2a0d65f8800e0ed87b6538940a4d0975e5f297ae0cd8b4606b809e7878dfa0bace725ca42bf03c99c20029f2229887b633482be53a92c64da94fe033899a06b99ce3a58e9e3f58fb693e8aee82f42bf1e1827d0a5dc3e6568aae22d9e3a79c427f00294c653b936e4b29502033875a26687c617c81ae3a940f309597ea095a0d603c800d08fc2b608f4257002896103ccb3603c9409090c15e5d4423f29c8266724834d089ca7209982f1082ca725218266724415b0568225079d5760029451075d31e00292b5071d56a002944d06fd33200292bd06dd3ce4f141970b990261cc9725027c78626c8b2a099809e0d585763b48eda3dc8ff6237a2fa108419361d83ce30e413f07597e904dd7d65eb88725ef411f0ac832a2ca82667eca019027c09e7ce411b363a145044c61e1c240f35388b2a0998b4a1e187b65d78cd238083360d5809f3b68ee63fd8111026cb263ec40977439cbe0849a5901bc2020839a19018c20a6bb40570cd975d014d026285402f002936d003c0425364003018800e0009e7202c811e34440232c78c0d000c06200383da000802e00884b67dc920a16795c270ca3c21bb402300b806200380b20f6800200880527dc920a642a3c65709c3233d995a1168b968fb809e7239caa1669cf5014c02200b800e01880027dc920a049822e57080523448be6015405302c80520d7402300b8062003800212e802215c81268c6812602c822e344835e57080539428cf6079402300b805201884ba344802e57080620f680022ff9c3227c8b5a07a800e02684ba11780b2324835e8d58cf60e68e2a7ee824670f81e6270813e04d8b12025819e335806e23e891e0089dfa0a582e66d89b6a1429e01025c3fe35f89de27a8f0277e40237939e2a) (ReplayFast.packedGroup 6 0x7c3869e1a9402b00a801e0e3804500ac0fa011800a00a909a45890ad00ac7b603e802a011801e0ee800a458916a0798056082a12651e86b23778b89079c04600280fa00a936e53194560ce82b21f2916a4588d9e3d59a165428e06326964653b89a23458cd253d405731d824500ac0fa0798d9e0158029079c7b6011800a531801e01181e60f0800a4db92ca088a50a52d4223011800a1e185f20af94ed079c0fa011800a458916a079881267d41e7011800a4db80fa52d837210c8f565428b1a079947a0c994ed079c00a5428b1a0ff8c7613594ee10980c667a99a903ec222011c0fa011909a48c90ad00ae3162a882c2435831a0c790ae0e9802a006810503fca6617340571ada0b5011c0fe011801e1e1805607997da48892265009fca923828234e82525f3420b36d9fca81a988d079c05603f80461e181e65d6a48e0a094be4f995da5559756082974d079c05603f80461e187b60a497e248e923253882a20a5a48e34e81e50a4c01e50190fa43d93920a8a1260a586b237783ba2e241e7079901e0a4a0050a8e48e7f4429367f949d079d03240d9f7e3b580b216b81e5082c0d6082428322d995a79c8aad015c01e5f7940a03e80fe1e181d65ca94e20ad8f565f580560e740ff0a080fa03f824787e949284c8d5e35a909a0e6824503fc0fa0a080fe1399f910a0cc7603e425355e9db253742470f3a24103fc47203f80fa3d597564f996fa0ad8c7687e8d3a1ac8b1a52f814f1358266031a0d903fc0fa5028f5687e8d3a53887860cd8a465f540fb01197e102cc3364464047370822200797de39494e25d7804610b8246370804e538819e011842e03e814e5ca801e03f82525ef818633484262758d160a380b21df425358297ae312975e1fd83362c88a7a1e189a22818f422d9825a40e8fb61239d1223240ff48c923a0ff828203f84d662a97ae65390aa33684323ff82de5ef414f5d7923248e86d688688163bc8f4e284829103ed75e011842e53883362c8801e1e1940a0ee85ae41382b23bb8ef23b59ff60d6814e03e82474d08eea5eb40fb48c923a29e824603182fa1d7960a5eb899626897ca8f097bd011d4e2013819e5d783362c8923248e87860b182525ca881201188b641d93421a582a25f591ae5ef97ae26b902a41c9032053995a2ab8cd23d79e722048db67f7907618782c20fe84d6160878203e8dfa4248ada87942530b182c2538804e067975e2c887860b393420b597d67f3819e4d094e20cd91ae5ef87ea3638b2229e903240d903a3d18f5e3f58ed63ed835a0538252582873610d86f228897ae1b289ae40f425333494e20cd923248e83fe5eba3c2160843213682510b5d4e22c89fce0a394e25d783362c8878640d903a3b58fb60d6986605397be29e8b3a5eb89ae0eb97ca334a1490b3c2c6013819e29e84825f5837274b84325ef8276263903640e8c563ed97ae74488a259d42c75388b22007940a0b193420f0a50a5ca82b61ce8f225eb42c748c923a013819e0dc84320b182965ca42c750294e25d787ea1ce82c658284360468f5241082cd0b1c2c60b3d9b680142c7013819e0ff873a0ad975e1fa8d8e40c903a3d19ff61bc916e5f942830a38a960ff80fe0cc82810a8c8121c08db60b08b5a26e8a960a8844620490761878db60b08b5a26e8a960b382c67e882868798c320b5448f0b28db62d689ba2a582c684a8c3a22780c61a785b9120c3a60b0998511fc38e5f7447300797dd0ebca962ce89f65eb886e228a1750e7e01a7e791190e3c00a544422300282210b9c8127759c3d088c01e256411f0ad8d8e22640e70a380b32ce8a01027cae636c401f1ec8222002801e48c838d007c43a088800a013965e039878602c801e0b9839e027401f002a0d6010940a670801e0028dce04787be1d792320a4c9f278e960902cc0b2920842d02cc2220028472088800a502809e10b822209980e667080b22de83ae2df8ae628e8e32336800a10ca4ee5eb40b3088800a013965e02c8222002975e0cd972a0a493410e7d9c200284325028d4e93393410a4c2b61ce82910e3c0e60dfd9c20079981027c222002809e5ef43670d997ad088c2221ec436f1f2a4b50d9d3420e394090d3c87229a88a20e7427f38987261cb9475090e3fa25c423f17a9479088c22203999c211f94c654094ee538833a18a422308880e66708f5a11f809e06f99ea54094ee2629d05088c2220eb9455088c24208880e62a69146450a125088c0e60908a9a08f83aa08880e691a8a9a1e199c231d801e257a12643890ca45291360af913d088ca9a27b80e5076c1ae264873a5f98ebe3b28f463f58ea2046a39e169822102cc0e6670801e22d8e726568aae0f68c3602c81da39a8e068f183fe778424351595160ea80e61e194e2670827d08fd12a449a125071c7223f041933fe8ace66240e7064800a03997e906fdf4665f8d15039c7b2064836e03981be920809e1e1908a0c481c60ca800a4d0882a5ca41c7002958106fc0e6)))) (q (q (q (ReplayFast.packedGroup 6 0x61819d114c52277744474ac860a4ad42d73288331073c2d6073420b0b5820910dc2d611844270b585310a6c2d60a644130b5a3ed103c2d67be43ff0b58c010bdc2d60bd43fb0b58699016c2d601643d30b588050f3c2d658743c30b599f505dc2d605d40ef0b580ed0d1c2d60d143a70b59ad90e3c2d642b43770b5a1250dcc2d67e343530b596450d3c2d67fc43330b58bb50cbd2320029161086c21a12743230f783d663f91b50b9cae68ed42df5b0800a52842d70b592390b6c8ba6b442d700291690abc84e00042875d5974e21c975109cdeaa713866a7b1425f34f8c11094c51e7774223150862e151421f0ad821d05cc1728e1421b2ec82d619a863e70341e72caa07e09c9f41060cd8237c41730ac8ef27fd8225028c02a004841206080a100dc03600683d60f798fe0638cd215f41573348b362508d0e5528c9e0c8414306a8469048c93613d8939039c6aa7e9831e009c02642340af9298c5a571406709c867d008c00a5d780222d881d600a991200040232d881d60e7806600881422d8800a02b8122055865a70c802a2a589ba0b08b5e2c889ae18990364128fc63aa80e65ef815e07982ae05c83fe0a18295079ccae3318cce246a0262388a5e5f288ae90e40e70a38a960398cd227e8d6218341570509c322a5a05d048c0220198b62075811305095c1019cb6201981d503fe4ee2bb910d02bc2527cc8001019c39e02b8dc22d8802a0009f32019865a00297d629e833600889ae189903640e8c563ed80fe5ef905e41995c605c825a0b640ff37095c270c802a334a07605c83fe03f8d764ba40ff334802a0b083fe04482de2ea92e9019cb62570800a5f5802a000838e0dc97be1649d12019834a58540af088843a00297d607a833600882c22d7839e189903640e8ed63158fb6048831203fa052571825a34e80ad048cb6200a80020e7862640c8b220cd8b4226c800a00882c20b997ea3808f7240d8ed605590b226b9f3223e8cd2048972a36587f238781e6086825a585885e0d4421b07a8b6200a800200882c22d78e5602b80c634e821a0d29859079ccda068895683197c902be1fa02b4123189903a3ed89ae29980222a8800a48d922e48e8da67c3a0e2416961e34e8c465828c7e61680d2097834a08688d6693812207942232d8802a000802200282224d042af17b832d03fc00a03f833600882c22a883124199d125eb825a86a89aa3958d3a031a1427cd4113204811200a83fe0ab834e0cc42e720c90ad0b6cd3a0b142970f4858902bcaa239582920a5807a041802618d89c236680ad088c00a10e99121e68aa25b0923a81740232d880220754133021818d013c04e04c41d7002827e000811b64180eb1e6975d008c0222d883c203aa50a0468b22196824210e845a1ce82b63c8839d046c0ea0468f560eb411b11682660028b220e7811a4d040eb2d895c22d8800a502934203a8b22075a29e35ba1fa05b888226ba2ba5ca41d703a8b622c8800a0998882046c9ae033902a616903a34e9ff687e81d60bb40eb2c88b6292380ba220826626b80ce40a985a40e8d3a3ed9ff62368de5008c376088909a0b680220e38372116800a5ef8b62002806680190323f58f4600a80020d399120e7824227c87be10e811a03a97c90b6c2da36d834e0b9438f33481864538d16552838e90d42230088b625704023116802a2d880020dd8b5e0088d9e426991208883120e98f360ebc00a5f543a7099867e0e7c00a5eb422300a8cd2061914e0888d16161a41a4e7402311683762d78b62002918648c839e8a78d6e923a1fa05b822205e88820089729090c00a5ca42232a489ba088966e5a28b3a0909f4e587439f00a8b6227282666ad817a19f88810e3c02a63e4377002965e00a8b62000835b002879e5d7434f00a8b9a1cf43332ed9ff28d98ca2324857d0c9ca9611e430f262834d058c99205842fb11b89b50b7c02a1b0411b1ce8119065c75206541b766481b50b5c66612642cf002840d0b1c02a64342bf08d85490a8c02a1b3429700a86c50a4c02a1b4428300a86bd09fc02a1ec425300a87ad091c02a47f42432928a41078c02a579414f002827d04cc79e00040fb6c0881609040eb0a285d23ff402b007802a11f4047380a2060ce8eee3d8915500ac02a01180b35fa800a546404739380fa02c8b4200a801e538975e560813e2088b223808336570814201197d65ca89b22998d960ae813207880ea3bb889e254900e0dd843103ec2465d780fa02c8aa200a804e067923a48c972a206a4d21fe93427679dea114a06258240fb03e80b339380b250294e22c88a7e00a801e570940a5ca82b60948c7687e8d3a35b86b205397d5094d72a0ad960a08797ad02cc0b2091ce4610e40b350294e236980b25ef82463cd97d5091c26619f97ad02cc02a02ca48e5f540b35d794e21e189ca02c8ed640da252801842626b9341088ccd206189c503ec2c203e41e722988e5044cdae04440fb7c3a0e236986b61a7830e3954047) (ReplayFast.packedGroup 6 0x659405006c0f20de838a00681ea6c5401b83580f207288ea90781ea00b8b36810801e056801a07484ba13c808a04883fa27082228138d3234982a2193850e1379e1677f82ce62841d323a8b36007a14a24e82fe7efa379056c8ea2cd848267840f303c81ea0d5411f0e794ed03ce0422cd8b6e2a781ea0d9809700b809500fc10e07783f200f9a2900bdf228e28a9e04d83b6810843a047802e03c800a670875a53b843226681ae17c89662218cda0ad995a52d411f03c800a04d92c900bc0f27c88a9e00b40f303ca0425f840f304781e603c81d28109f222a7a0d60108b2a67097ae5f2975e033899a179815903cc1e6074a0427c88a9e835811e01081362cd99c21de82125eb97ca03c81ae21b9e1e0b982e9079c1364d041d37c88a9e502411f7c88a9e4db81368e29f222a7a0d62cd99c2810801e08492ba00394ce53580ce26c899a52f811e0e2a34a6b39a9e1d99abd047caae04794a904dc136538a0d600780c20888b367c88a9e2dea0d604da04200381d250282f256041d3810843904de04210e801e83580c22cd8b7a7c88a9e10a800a4db875a08894c6178836d030c2a67ef8495025e042095403f00f83f501bc012835800601ba1722a6a0420ea829e0258a5270480c20b481d204d9c51074d342061d7be26997ad030c29e52692fe5ad96b25ab80c212289a67144097004806e85ca18e2b88ade2a68b520f784be25e838229783460f48c6a345406f004a0d6001a4820a7800e35f96c210e826e50240130048b360844013001801283597d5004c06e00440630dc8de5004c0620048006670842e5f894e25fa97be4d0815e069880e83897ae20989a66fb9d366df406f27280066708a6e10b94e25fa97be4d082160ca815e079a4c65b08eee3bc8ef63b58c563ed8ea2814825a74489d234e97ae269905e63382c6582406301880060eda1723d680124d0806e02582122df80b72b89e69025c3b64d0813a1d589226468a32499851d01bc06e04e8756646841e35f98a2025406f01ba3a60e980b66ba820e6e640b7080a44901bca4e72c9ba207e9a55018c3b612684be009ca362df40130078026018801204e98b60a58cfe0924013004823e25e40132958026018801e01b829600496628e88a360208b7e0c783b501bccfe0be40630f18451009c0b62fc98da67083de018818601e9f8601b87a20098529061d8da001804a4d0406f0f78a9a0be8ca20ff406331d84c2245804b018804a01b81f502dc13a02d4007001852204e818607f80b707480b686ea3f1105c00a4b2424b092823f2b882132db91f280e4187061800604e8b3623a84ea0bfa14907fc23e084a0d6001a4ce07f9f7231a8a9a0618522002801e5988d0e328829a117842e53b936e5428416528445f00294f508fc00604e8479084c00604e821212382fe34042130849ee2345421306180060078511061c0060848186001813a14888ea2b69de5061c22e061848e2dc4213001852204e892208b99c285c8255001c0061269ede25f400714899c2106800609541f707d9a2d001e18e2b88532835a04206fa17237088b22948522670801e14e823e117948e31d965220989867b884f6001821108fc53e002823d14fc00a4db947a67a875278c453b835a04200283b2896895e4b281be00294f653b99ea2699e6d14cc97a2b8a18e07f44ef52384ed148c1fe8638ae2907a0d685c83aa8108a9a42e800a67083de54692ca4db950a53d87e2148897e25e8ca253b99ea29480ce41b89a670494a26b582f6043452381094f685c83aa4db90ba4b2a0d60e294ee67a80ce26983ed07fd9c2095406307f8061147d5f226995f5114c01e150819e727808a84443c73258be611a40072139b667ac9d720019eb50bec98225f8a368c3406f01b867a012406f19e806d0b5cc220b542137989b4675082fa766405f4d4933221c9335001c20e0178be224183c61548f0e0029fae00141f708081f668741ff07f8451018daf608480610e9dcb26c181f26e840ff2389a7632b80fd039cdb62d682ca0cba3162a883a684c8ce67c389be0398c39143d4960029691114c67a6bd81ee6d2435b0d684527998506786445314e84510d6debe77f850e79042230d68221146c08601e8239088c222538450b7909b661429dfd13fc6ba691a165088c78e53140cb13f80c9067c4fe088403700d819d028c0a206745138e6819d055c15606742970a5819d01ac4fe01a40fb13f80f9037c4fe03744f313fa1cd01dc4fe01d441f107819d0b1c2c606744ef77a819d0f4c3d206742ff13f82fd13ac87606744e7276819d136c682067412b13f8129134c4fe86444cb13f8511005c4fe00544c713f95d112fc4fe59644bb13fa31912dcd2e0674247091819d05dc17606744b313fa00905ac4fe05a44af13f9e2112ac4fe8ff449f6cf819d126c4fe32a44973ac819d123c4fe249448313fa27911ec4fe13a447315c819d11bccc6067446b13f8cd5066c4fe0664463333819d05fc17e0674187)) (q (ReplayFast.packedGroup 6 0x4797e25ef84322a08b46228a0d65f59d120c38cda656972a36381a250283aa0e4a4ce0249a3e3ce9341068c9b20ada14e108412f53880df0c5811e00280de52d910204b92c9037c00a0ba811e0c580de4db99c210c801a53d82fe1f08d8e0ad81a243a92ca03381d9068c11e2288b4653d898a2a0950a67a89b247d9006371a291037d9c210c801a53d83aa0e4a4ce3d681a24b2950a23b80c6037878904bc81200299c2656844210c8cda04b936d0c5c1d200282ea37089590c0c4d60c280e90bfc3025d741d307497dd0bac00a0bf82ea54542ff0bf830300294c50bfc00a545800a0bf9f6252d42ff0bf826f0cb826d0bfcb620b980020ab878e3d5800a4db82b61ca811e5428b1a3c884160b68cde67a9e3109bc38e0b9424b09980f908fc24a08f88be09b42f30f486e10a8c2e60b781ea83580460b4429b0a682a237841837e18181011c04602c402f00b80b109cc27219b868670e42eb002803a54442e700e827d0b8d7de5028652560427f01d800102ac27e02a405b09f805905ac27e05a40c309f80c1062c27e062419309f81910b6c27e12d42d709f835900dc27e00d42af09f82ad09cc27e09c42cf09f8321065c27e06542c309f84050a9c27e12442a309f84e50a6c27e136429709f85010a2c27e1da428309f849d09ec27e6c6415709f815509bc27e791426b09f9ec9097c27e7b0425309f9c41092c27e792423f09f9a91087c27e6f6421b09f9dfd084c27e7a2420f2a7831504fc2ce04f420709f86f601642033818279079c4164d0414709f814506ad7b24cd97ba55b979a44b93f504bc5f22594077641851601d40eb09f81a9032c27e14940bf5028c8a511408337f9729000c27e000407703a94e101ac42e02c802e5f594e202f9409007c076006832e0078082032806a04b8bfa0cc8c9649a920904bc01a02080ca01d801e04b920a079a0d688841e7006952a1328201005c01a005412f0798081022d08a0a7408301d801e195968204b8082022820504bc12e0068199081c07600787760809252345954a31a8122016407701d84b212a8de501dc0762a68c760608c0687e41e7325801a079420300781a907fc0f656041f309f803a00099120f041d300894e1070c1c26b39ee62309eed070c1c26b288c67ba41c322f82d9064c50a07481f1046c11a1f885dd061d50600297d105fc00a1d1802e546415b6708431039c992039411b4f987fa50340fb0578b2e462986e21c8191039cb2e057857a113825a3f085c9016c05a0a082dd025cda61b8405f2c1a41e0d3405b0868bb100ec05a08082de046803a0068d9e2a6801e70480964d480e6431a48682b92aa0a7a40609a9c2e7118446002805d025ca9a0809b7a33991b204699c20078b5a93391d685c80962db905a2b786fa056846603e84fa05f81c208e415b08b876e8fc8159039c20246c811a00e881603982de00792aa83583b60a788364d4411b061800a046818600292320df40973678095061d162538837e14540974759a5e863403b025803a2a699120dd8515025c03a0028d9e2a6801a0169c12670801e53b843253d950a67a8b26025403b00699c236781fe080803a10b818653897ca5ef832a3c942032a6832e0dd41ff016801a921940a5d797d6538811e41e97bd016c01a3678b3215a89320cb8059025c09679141fb4ff800a4d941d3074825107dcc9211a41f314281d26d141ef09f9209079c3ca11a41d314d85066cd41c70a3952506ac29219d82dd067cc96944419740b9e963719ea1036c01a72740d39248b0633da2ee0d080da034416b2128001050c99a05041632a1821d056d8f6482415775a8655053c22e59341370f782d5048c3e234a833103ccb9e0a640d310d841100ac02a10940972648872025820607e81c63f9402f835800a53b801a1178e12095800a5428a9a01189a607a800a006887203c916200b843285c812286383b64db8ae203387e20fb838a25e82fa2948cea0f3402f29a8872011802e34e95c63fe80de3ee402f252800a011a1fa51e80d200b88ed03cc00a528887201189a6002906e4db915e45980f2048950204d842e0ea83920b081a223b80c67c241372388a6a21c8b2626987e663b835e06a81623fa8fae3f08fee3bf88ca24495c60978a25048ca9a011801a007a18e9208ae20488a527048e0d048c1ea25e98b622385f279b40f3002889e2888a1e2288432863a4822b8842e1ff94c5037cffa3f38fee3f588722c9997a07b8289011c00a4b2a4ce03c8a9a4758b6e2b8a0d600280de907936e10b950a0ac94c688180462e38ef25289ff613b947a1d499a253b40df38491d6106a4ce006812200294f64db950204781b20374123475842903cce1209540df0b8967d025c8ee07c8099006c1360259342006a38900bc1ae10c401b00b80f20c0801a007822207a84920378189006c01a00bdf2200b8a8e055401b07a801a120801e048819e05aa379048c1ea03c801a120830200782228788405014ca160538052) (ReplayFast.packedGroup 6 0x670800e7a18b7e34584022838f92208813e251807606d821100ac01e00696260058ae225fa4ce25e8a5628d8cea42e81ea9078b322b780066708b52345882204f82d600a82de3fc807601182d2094402b0f58bf200a8331007c01a5898086727818e049801d00ac0f23e48c25007c0162b8897a2948a5628d897e33a81e6062a41e2b783d60018d162fc83320078c7603c8299007cbf22d4815a309401700580063454017863801a005801e23c802a0798032130813201240332fc8c7a1e88c2a260402b005801e2c18afa0069fc60478bf286399c22d490ba6358c7a130851a08e962604a8f9201d882204f823e0868596087401f8628979005c006004a03a005822e2b680c9005c0122db8a9e80e801a00183b60728ada04c80c9004cd0e001c0120018cfe00382fa0e299c220840130018cfe047801a835997e67080162b8a41e25d88b200c8012007802a00d807631d8152115805a07990ba0a8813e0944037001a0d600a8d7e33f82fa6709f7209598a2171402b001802a31d8012005803233f82fa8358be6670801a0788246067840a134803601090ba079402b004801600c800633f8ae225d8a52907800e2da811e006a0d665f82fa2f999c231e815237a802a014846e088823e17d81e642e822e04f8191016c23e05185f611c82c1007c01200580320018cfe2b88976295800e2da831d004c0162b8a41e0018cfe0bea0d62f9801231e805a007808a3fc82829209de5016c0060068cfe0be800e0538ae225d8a522da805213881ed014c00633f9f720be4013001801a33f82fa003814e670801242ea4ce3fc9f72010c1ee04f81923e44013006800633f82fa003814e00580320798042920801207b803601d82c1010c1e6001801a33f82fa003814e0058032835829e7dc803707b82c20888f9100cc00633f8ae225d88b200382fa835823200d80320c2a1b500cc4c200c80e900dc00633f82fa00686ee00382322b8897622c8106043807a920801207b403331d84c27dd8059005c00633f800e0be8be62db8a362a7a1ba00580a608c810e86d8c6213080ea0488059005c00633f8b6e28d89762c1a1ba2a78a3e28e8a2e863800e0be8be66708b520e8801642e822e04f81ee064803201d8f922e9815205287120149dae78b84766a940330018cfe047801a835997e08f825e1668219005cb6e2a7a18e83599c2079811e006894e01083120098459003cb7e80e8a3670640070018d1200c8ae2005800e90a84d60fa401700c8ae600180360058d1233c8c92047801a835997e02a99c22ff81160cc846a208881a01d90ba8719d5e13f81e6073804900cc016670882200ca03a005800600690ba0e281e6038804900cc0068358d122db8a362a7801633c99c20038102670801a07b882220690ba00c820500dc3da0f5800d005c0163448cf2001811e006a0d665f80aa644822205d40170068006835997e04781c234499c2005813e2ba89c2835811e670801a2d4a48242e81e601b8c3201c83962da8a5e36b833e04680360c4407328f83822df406f2ba8ae26e040170068006835997e04781c22db8a9e00590ba07999c2006833e0c4845a00dc3ae009c9a609240170068006835997e04781c2670813d003d51e1338151001c00600380360f5847217080da00580ee08d802606e400f01c801a11880da08d8b7e0668a3606e4007006809602d846e118a0d601f811e050817204381ee0018d1233c82ce83581e6006806e0bd800e53886da5ef41732a79e862db830a2b880ea016a41e048414302d809607999c22d483d601e8d1233c817627081422a7a4827a18b6e0c281720298c3204183063e48d9a36b8d220b7843a209880209c819505ccae201e82a625e88b2041815b3e48075050c07a079810e8788f9201d82a502dc0b600681f634440b73448bf62ff80b5025c0962ff8bf61188d1202dc1ee09e82961318dc65818439025d9c202d8d12324802e3448cf242ea4ce0f5833283580c667080962a680f206040b7835801a42ea4ce03199c202d82320be82ce07b8c92001846a0bc809502dd0ba933a0d6670a17207b8006025c00e10b80b220394e205c940900dc03608a82362df80b680e403700680da11b8d1233c81427a1838600d82be1e583020cc805a025861e8f84143006a4e504bca762c79fe503fc00a256409f83599c25388092047809e03f83b656084322a781e6006824e00e812e061980e050892a15ea05a5c8412f079801a04b97bd03fd4e200e811e9338042006815a5efa4ce03f826650240ff26280fd027d9c2538803a047809e933804210c801a5ef8b7e28ea03a2b98e32336a4ce00e80de93b8266501409f0249582670843207994e2006824e00e811e02797d204b97b9027c11e22894e2079832a006824e024814244b809e24a852e15e812e03182aa096820e07e409f07999c2006803a04781aa5c7a03e36d809d04bc15e11388723f09979037cb7e0c38a3a80e8cda3f4409304b8316670801a037803a))) (q (q (ReplayFast.packedGroup 5 0x542401300494e200795120ec83aa079842e17c81a6001801a10c81de53d89926f1401f2d88001004c002538802e024842e0d883ba53894c60ce8006006843253d862a047400f7fd88ce87c82ed000c47e007800e256800200881e6560975e3ba811d003c01e03f4003004800e024801e256800a10e8002644847e090802a29e842e10c975e0ae87ee3b18996047400f007895a002843a003801100accf68ef90aa3438be6017401f007801200a82ae05a80920ee9ca500ac012007811e0b98f5607c8002088832e02483ba50283760158152035802a3798d5e35a80320e6985220586f61128036034803d00dc0c20288d062e28cde3a384a6694828a0a140330b98de635a8062339840d00ac2e637783520828201007c26e004c47e047800200489a226b817a07982220b6401300480be007811209f401f00781fe0088745007c01202f80ba007816e8bc904a3aa90327df95c22a8800200a87468ce80827c3a0e20b28d3a317985a02b825a0d2817a0c6831e030823603185aa12b9d1e6d7402b079836a069a2fd007d5c287ea25a34e8a5a616825a899843e1d180220ef401329d95c2004816e1d180f6008a00656090367228c56020905a87e8a9234e9a9a02e401303d95c20048082035801e856903a00a82de92380ba7fd874600882260ac958100adff6035874a0bb82621d1401f2c88745004c16202c400f003801253884325d797de074801e23e811e268802a07595825f7803643380322a5828e7f1a12a03a89e60c94037560a10e1fd82e100cd0ce2a5828e071a12a2b8823264e402b538975e5f7811e04b90363b5816626888fa07497d674481be01980ae19f826a7419e6e0b78d3a096834a0b182926e19eae05483e615984a269a40130018431003c00e44081d1003d4e25d78336560800e5ef801a5f78a7a2c88012442811d003d58202794e22cb97de29e800d007d7be00694e25d7804e0b64013445975d003c27640c90363f5898e06c9a0e663a0c2254400700480060038cea055401753897be0099409003c016079801e0038006012854e0324017007800e0058b3200199c242ea4ce00c80ca08e813a11e8f9200a4033933801642e800e2cc800667080ca3458d0e1008bf204d8cea2a680f200ac06a0b7401f0058ae200a897a22c801d00ac0a6007c07a001a1de042a4ce041400f00680162b8800e1bb897a28d801e08d8b7d007c01a00380068778385003c01a021801e42e802a134822e85c8006) (ReplayFast.packedGroup 3 0x5801e079400f003801f004800a00797de008800610ca0d65f580b2933940a099a0d65f5801a5ef887e047400f079800e005c012002801e5f7801a5ef800610c842e11380e63f09d12936400f004800a00797de079800e2cc97d60478012002801e5f7801a5ef800610c8992057809a005868e03e400f004800a00797de008801a5ef800610c81e6264815e085843a02c8b76502811e2a280ce00997d6003a0be3eb8fd6023400f2a380ce26488e23118dd20038fde3f299ba1218919008c002004800a0274013538817e004801e544803a001801a10e843253d811e3d680de)) (ReplayFast.packedGroup 1 0x120038002008801602c800610c800a00697be47581e6264815e06b98e23f68fea3f18eaa936811e7448b322dda4fe5024017))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  intro h16 h23 h62 h64 h78 h87 h88 h92 h93 h96 h100 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28411 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 41 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z921,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z921,Z921⟩,⟨(R u23 Z1589 23),(R (zp true [35,59,62] [] 0 0 (by decide)) u100 100),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z189 u100 100),(R (zp true [11,35] [32] 0 1 (by decide)) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1096,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1096,Z1096⟩,⟨Z1955,(zp false [6,54] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z363,(zp true [26,47] [16] 1 0 (by decide)),Z363,Z363⟩,⟨(R Z1227 u56 56),(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2206,(R (zp false [33,39] [46] 0 1 (by decide)) u104 104),Z2206,Z2206⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,29,33] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z592,(zp true [7,25,47] [] 0 0 (by decide)),Z592,Z592⟩,⟨(R Z1407 u92 92),(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 47 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z970,(zp true [11,59,62] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R u64 Z1634 64),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2626,(zp false [9,29,30] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1112,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1112,Z1112⟩,⟨(R Z1993 u104 104),(zp false [17,18] [46] 0 1 (by decide)),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2960,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z2960,Z2960⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (zp true [35,41] [16] 1 0 (by decide)) u100 100),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1309,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1309,Z1309⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3263,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z3263,Z3263⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1425,(zp true [26,47,62] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 57 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z998,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u100 100),Z998,Z998⟩,⟨Z1756,(zp false [3,53] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z285,(R (zp true [14,35] [16] 1 0 (by decide)) u100 100),Z285,Z285⟩,⟨(R Z1144 u88 88),(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2047 u104 104),(zp false [18,54] [46] 0 1 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2997 u126 126),(zp false [17,29,53] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z495,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z495,Z495⟩,⟨Z1325,(zp true [25,26,41] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3357,(zp false [24,29,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z755,(zp true [11,14,37] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1491,(R (R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1491,Z1491⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 62 5 (by decide)),Z139,Z139⟩,⟨Z1031,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z1031,Z1031⟩,⟨Z1853,(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),Z1853,Z1853⟩,⟨(R u120 Z2763 120),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z333,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),Z333,Z333⟩,⟨(R u23 Z1162 23),(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [23,39] [46] 0 1 (by decide)) u88 88) u104 104),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3052,(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),Z3052,Z3052⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1355 u92 92),(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3433,(zp false [29,30,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R (R Z829 u78 78) u96 96),(zp true [11,25,47] [] 0 0 (by decide)),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1573,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1573,Z1573⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 42 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z926,(R (zp true [11,35,41] [] 0 0 (by decide)) u100 100),Z926,Z926⟩,⟨Z1617,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1617,Z1617⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z193 u100 100),(zp true [11,41] [16] 1 0 (by decide)),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1100,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1100,Z1100⟩,⟨Z1964,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z1964,Z1964⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z372,(R (R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u93 93) u126 126),Z372,Z372⟩,⟨Z1276,(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1276,Z1276⟩,⟨bk43.1.2.2.1.2.1,(zp false [53,54] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3211,(zp false [20,29,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [7,26,35] [] 0 0 (by decide)) u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1411 u92 92),(R (R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2328 109),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 48 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z984 u87 87),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u64 Z1643 64),(zp false [3,5] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2651 u56 56),(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z249,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z249,Z249⟩,⟨Z1126,(zp true [14,26,62] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z2008,(zp false [17,30] [46] 0 1 (by decide)),Z2008,Z2008⟩,⟨(R Z2971 u62 62),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [37,41] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1313,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1313,Z1313⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3283 64),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1430,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u96 96),Z1430,Z1430⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1002,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨(R Z1780 u100 100),(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z296,(zp true [14,41] [32] 0 1 (by decide)),Z296,Z296⟩,⟨(R u23 Z1150 23),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2053,(zp false [20,30] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨bk43.2.2.2.2.2.2,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z505,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z505,Z505⟩,⟨Z1333,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1333,Z1333⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3378,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z772,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z772,Z772⟩,⟨Z1522,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z1522,Z1522⟩,⟨(R u49 Z2505 49),(zp false [6,9,29] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [7,14] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1861,(zp false [5,57] [46] 0 1 (by decide)),Z1861,Z1861⟩,⟨(R u120 Z2776 120),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z347 u87 87),(zp true [21,41] [32] 0 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1167 23),(zp true [19,26,59] [] 0 0 (by decide)),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2176,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2176,Z2176⟩,⟨(R u64 Z3070 64),(zp false [18,29,57] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1359 u92 92),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3451,(zp false [29,33,53] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,26,41] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u23 Z1577 23),(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 37 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 44 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z931,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z931,Z931⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.1.1,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1104,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1104,Z1104⟩,⟨Z1979,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1979,Z1979⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1290,(zp true [19,38,47] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3248,(zp false [20,54,57] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1417,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1417,Z1417⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 53 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z990,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u100 100),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,20] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u120 Z2661 120),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z263,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z263,Z263⟩,⟨Z1130,(R (R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1130,Z1130⟩,⟨Z2020,(zp false [18,20] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨Z2982,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z471,(zp true [38,41] [16] 1 0 (by decide)),Z471,Z471⟩,⟨Z1317,(R (R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1317,Z1317⟩,⟨Z2242,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2242,Z2242⟩,⟨Z3324,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z724,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z724,Z724⟩,⟨Z1435,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u96 96),Z1435,Z1435⟩,⟨Z2435,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2435,Z2435⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 59 5 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1006,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1006,Z1006⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,20] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z300,(zp true [14,62] [16] 1 0 (by decide)),Z300,Z300⟩,⟨(R u23 Z1154 23),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2060,(zp false [20,57] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1341,(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),Z1341,Z1341⟩,⟨bk107.2.2.1.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3395,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z776,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z776,Z776⟩,⟨Z1531,(R (R (zp true [31,35,41] [] 0 0 (by decide)) u96 96) u100 100),Z1531,Z1531⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨Z166,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),Z166,Z166⟩,⟨(R u23 Z1057 23),(R (R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u96 96) u126 126),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨bk45.1.1.2.2.1,(zp false [6,20] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u23 Z2807 23),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1203 23),(R (zp true [19,28,38] [] 0 0 (by decide)) u93 93),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2197,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2197,Z2197⟩,⟨(R Z3099 u128 128),(R (R (zp false [20,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z559,(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),Z559,Z559⟩,⟨Z1381,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1381,Z1381⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3456,(zp false [29,53,57] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u23 Z1581 23),(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 47 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z936,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨Z1627,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1627,Z1627⟩,⟨bk113.2.1.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1108,(zp true [14,19,62] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1989,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1989,Z1989⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z384,(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u96 96) u126 126),Z384,Z384⟩,⟨(R Z1305 u93 93),(zp true [19,41,62] [] 0 0 (by decide)),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3258 u128 128),(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u96 96) u100 100),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1421,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1421,Z1421⟩,⟨bk109.2.2.1.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 53 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z994,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨Z1742,(zp false [3,30] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨Z2669,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩⟩,⟨⟨Z271,(zp true [14,26] [16] 1 0 (by decide)),Z271,Z271⟩,⟨Z1140,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1140,Z1140⟩,⟨Z2041,(zp false [18,29] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨Z2992,(zp false [17,29,30] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z478,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z478,Z478⟩,⟨Z1321,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1321,Z1321⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3328,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1487,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),Z1487,Z1487⟩,⟨(R Z2483 u104 104),(zp false [5,29,51] [] 0 0 (by decide)),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1011,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1011,Z1011⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,29] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88) u104 104),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u23 Z320 23),(R (zp true [19,35] [32] 0 1 (by decide)) u100 100),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1158 23),(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [18,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1351,(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),Z1351,Z1351⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3417,(zp false [29,30,33] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z821,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z821,Z821⟩,⟨(R (R (R (R Z1568 u78 78) u93 93) u96 96) u126 126),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R (R (R (R Z1568 u78 78) u93 93) u96 96) u126 126),(R (R (R (R Z1568 u78 78) u93 93) u96 96) u126 126)⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [11,26] [16] 1 0 (by decide)),Z178,Z178⟩,⟨(R Z1091 u87 87),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u100 100),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2819 120),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z356,(R (zp true [26,35] [32] 0 1 (by decide)) u100 100),Z356,Z356⟩,⟨(R u23 Z1209 23),(R (R (zp true [19,31,35] [] 0 0 (by decide)) u96 96) u100 100),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2202,(zp false [29,54] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [20,24,29] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,19,47] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1385,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1385,Z1385⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3463,(zp false [30,54,57] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z906,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u96 96) u100 100),Z906,Z906⟩,⟨Z1585,(R (R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1585,Z1585⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 42 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z922,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z922,Z922⟩,⟨(R u23 Z1590 23),(R (R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z190 u100 100),(zp true [11,37] [16] 1 0 (by decide)),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1097,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨Z1956,(zp false [9,18] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z365,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z365,Z365⟩,⟨Z1254,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z1254,Z1254⟩,⟨bk43.1.2.2.2.1.2,(zp false [33,53] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [20,29,39] [] 0 0 (by decide)) u104 104),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z596,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z596,Z596⟩,⟨(R Z1408 u92 92),(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 10 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z971,Z971⟩,⟨Z1636,(zp true [47,59,62] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2628,(zp false [9,29,33] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1113,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1113,Z1113⟩,⟨(R Z1995 u104 104),(zp false [17,20] [46] 0 1 (by decide)),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2962,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z2962,Z2962⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (zp true [35,41] [32] 0 1 (by decide)) u100 100),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1310,(R (zp true [21,25,28] [] 0 0 (by decide)) u93 93),Z1310,Z1310⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 Z3270 64),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1426,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1426,Z1426⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 57 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z999,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1774,(zp false [3,54] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z289,(R (zp true [14,35] [32] 0 1 (by decide)) u100 100),Z289,Z289⟩,⟨(R Z1145 u88 88),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2048,Z2048⟩,⟨(R Z2998 u126 126),(zp false [17,29,57] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z499,(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨Z1326,(zp true [25,26,47] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3359,(zp false [24,29,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z756,(zp true [11,14,38] [] 0 0 (by decide)),Z756,Z756⟩,⟨Z1519,(R (R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1519,Z1519⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,11] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u93 93) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1856,(zp false [5,51] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨(R u120 Z2764 120),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z335,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),Z335,Z335⟩,⟨(R u23 Z1163 23),(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u64 Z3063 64),(zp false [18,29,51] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1356 u92 92),(R (zp true [25,35,41] [] 0 0 (by decide)) u100 100),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3434,(zp false [29,30,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,25,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u23 Z1574 23),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u88 88) u104 104),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 42 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z927,(R (zp true [11,35,47] [] 0 0 (by decide)) u100 100),Z927,Z927⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z194,(zp true [11,41] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1101,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1101,Z1101⟩,⟨Z1965,(zp false [9,53] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z374 u16 16),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1278,(zp true [19,37,38] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk43.1.2.2.1.1,(zp false [53,57] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u64 Z3216 64),(zp false [20,29,57] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z613,(zp true [7,26,47] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1412,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1412,Z1412⟩,⟨Z2329,(zp false [5,17,29] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 51 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z985 u87 87),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1646 u16 16),(zp false [3,6] [46] 0 1 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2653 u56 56),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z258,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z258,Z258⟩,⟨Z1127,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1127,Z1127⟩,⟨Z2012,(zp false [17,51] [40] 0 0 (by decide)),Z2012,Z2012⟩,⟨(R Z2972 u62 62),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z455,(zp true [37,41] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1314,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),Z1314,Z1314⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3318,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1431,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),Z1431,Z1431⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 59 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1003,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),Z1003,Z1003⟩,⟨(R Z1781 u100 100),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z297 u78 78),(zp true [14,47] [32] 0 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1151 23),(zp true [14,37,62] [] 0 0 (by decide)),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2054,(zp false [20,33] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z506 u78 78),(zp true [59,62] [16] 1 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1338,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u93 93) u100 100),Z1338,Z1338⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u88 88) u104 104),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3392,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z773,(R (zp true [11,19,35] [] 0 0 (by decide)) u100 100),Z773,Z773⟩,⟨Z1524,(R (R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1524,Z1524⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [7,26] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1862,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1862,Z1862⟩,⟨(R Z2785 u126 126),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z348,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z348,Z348⟩,⟨(R u23 Z1168 23),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2177,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z2177,Z2177⟩,⟨Z3076,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3076,Z3076⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1360,(zp true [25,37,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3452,(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,26,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1578,(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1578,Z1578⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [6,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 44 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z932,(zp true [11,37,62] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R (R Z1623 u87 87) u96 96),(zp true [38,47,62] [] 0 0 (by decide)),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1105,(zp true [14,19,38] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1986,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),Z1986,Z1986⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1301 u93 93),(zp true [19,38,59] [] 0 0 (by decide)),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3250,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z3250,Z3250⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1418,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1418,Z1418⟩,⟨bk45.2.1.2.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 53 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z991,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2663,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2663,Z2663⟩⟩,⟨⟨Z267,(R (R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78) u126 126),Z267,Z267⟩,⟨Z1131,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1131,Z1131⟩,⟨Z2021,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2021,Z2021⟩,⟨Z2986,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z472,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z472,Z472⟩,⟨Z1318,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1318,Z1318⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3325,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1467,(R (R (zp true [28,35,59] [] 0 0 (by decide)) u93 93) u100 100),Z1467,Z1467⟩,⟨(R Z2457 u16 16),(zp false [5,29,30] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1007,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),Z1007,Z1007⟩,⟨bk43.1.1.2.2.1.1,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.2.2,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u23 Z308 23),(zp true [14,62] [32] 0 1 (by decide)),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1155 23),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2062,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2062,Z2062⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1342,(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1342,Z1342⟩,⟨(R Z2294 u100 100),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3397,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z3397,Z3397⟩⟩,⟨⟨Z808,(zp true [11,19,62] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1533,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u100 100),Z1533,Z1533⟩,⟨bk113.1.1.2.2.1,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z167,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z167,Z167⟩,⟨Z1067,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1067,Z1067⟩,⟨Z1913,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1913,Z1913⟩,⟨(R u120 Z2815 120),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1204 23),(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2198,(zp false [29,30] [46] 0 1 (by decide)),Z2198,Z2198⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z565,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z565,Z565⟩,⟨Z1382,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1382,Z1382⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3458,(R (zp false [30,33,39] [] 0 0 (by decide)) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z883,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z883,Z883⟩,⟨Z1582,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1582,Z1582⟩,⟨bk113.1.2.2.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 47 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u23 Z941 23),(zp true [11,41,62] [] 0 0 (by decide)),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u64 Z1629 64),(zp true [41,47,62] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1109,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1109,Z1109⟩,⟨(R Z1990 u104 104),(R (R (zp false [15,39] [40] 0 0 (by decide)) u16 16) u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2942,(zp false [17,20,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z390,(R (R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u96 96) u126 126),Z390,Z390⟩,⟨(R Z1306 u93 93),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3260 u128 128),(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1422,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1422,Z1422⟩,⟨bk109.2.1.2.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z995,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1749,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),Z1749,Z1749⟩,⟨(R u120 Z2672 120),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z272,(zp true [14,26] [32] 0 1 (by decide)),Z272,Z272⟩,⟨Z1141,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1141,Z1141⟩,⟨(R Z2043 u104 104),(zp false [18,30] [46] 0 1 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2993 u126 126),(zp false [17,29,33] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z483,(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),Z483,Z483⟩,⟨Z1322,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1322,Z1322⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3337,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z750,(zp true [11,14,25] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1488,(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1488,Z1488⟩,⟨(R Z2484 u128 128),(zp false [5,29,53] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 6 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1018,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1018,Z1018⟩,⟨(R Z1833 u100 100),(zp false [5,30] [40] 1 0 (by decide)),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R Z2757 u56 56),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z328,(zp true [19,37] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R u23 Z1159 23),(zp true [19,25,47] [] 0 0 (by decide)),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1352,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1352,Z1352⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,29,30] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3418,(R (zp false [29,30,39] [] 0 0 (by decide)) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (zp true [11,25,35] [] 0 0 (by decide)) u100 100),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R (R (R Z1569 u78 78) u93 93) u96 96) u126 126),(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),(R (R (R (R Z1569 u78 78) u93 93) u96 96) u126 126),(R (R (R (R Z1569 u78 78) u93 93) u96 96) u126 126)⟩,⟨(R u113 Z2521 113),(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z179,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z179,Z179⟩,⟨(R Z1093 u93 93),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1939,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),Z1939,Z1939⟩,⟨(R u120 Z2821 120),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z357,(zp true [26,37] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1213,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1213,Z1213⟩,⟨Z2203,(R (zp false [30,39] [46] 0 1 (by decide)) u104 104),Z2203,Z2203⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1397,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1397,Z1397⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 14 3 (by decide))⟩,⟨⟨Z907,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z907,Z907⟩,⟨(R u23 Z1586 23),(R (R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 42 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z923,Z923⟩,⟨Z1591,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1591,Z1591⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z191 u100 100),(zp true [11,37] [32] 0 1 (by decide)),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1098,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1098,Z1098⟩,⟨Z1959,(zp false [9,20] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z366,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨Z1255,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1255,Z1255⟩,⟨bk43.2.1.1.1.1,(zp false [51,53] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z602,(zp true [7,25,62] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R Z1409 u92 92),(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 47 5 (by decide)),Z35,Z35⟩,⟨Z982,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨(R u64 Z1638 64),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2648,(zp false [9,29,57] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z244,(R (R (zp true [13,35] [16] 1 0 (by decide)) u78 78) u100 100),Z244,Z244⟩,⟨Z1114,(zp true [14,26,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1996,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1996,Z1996⟩,⟨(R Z2968 u62 62),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u100 100) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1311,(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),Z1311,Z1311⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3271 64),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u104 104),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z688,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z688,Z688⟩,⟨Z1427,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1427,Z1427⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [5,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 57 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1000,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨(R Z1778 u100 100),(zp false [5,6] [46] 0 1 (by decide)),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨bk49.2.2.1.2.2.1,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zp true [14,37] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u88 88),(R (R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2050,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2050,Z2050⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,30,53] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z500,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨Z1327,(zp true [25,26,59] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3372,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z758,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z758,Z758⟩,⟨Z1520,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1520,Z1520⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z158,Z158⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1858,(zp false [5,53] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨(R u120 Z2772 120),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z341,(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),Z341,Z341⟩,⟨(R u23 Z1164 23),(R (zp true [19,26,35] [] 0 0 (by decide)) u100 100),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2155,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z2155,Z2155⟩,⟨(R u64 Z3065 64),(zp false [18,29,53] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1357 u92 92),(R (R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3436,(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1575,(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1575,Z1575⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 37 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 42 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z928,(R (R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z928,Z928⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨bk49.2.1.1.1.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,47] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1102,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1102,Z1102⟩,⟨Z1967,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1967,Z1967⟩,⟨Z2893,(zp false [17,18,29] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1279,Z1279⟩,⟨bk43.2.1.1.1.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨(R u64 Z3220 64),(zp false [20,30,53] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1414,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u96 96) u100 100),Z1414,Z1414⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 19 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 51 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z988 u87 87),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,17] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2654 u56 56),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z261,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z261,Z261⟩,⟨Z1128,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1128,Z1128⟩,⟨Z2017,(zp false [17,51] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2975,(zp false [17,24,29] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z459,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),Z459,Z459⟩,⟨Z1315,(R (R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1315,Z1315⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3320,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z695 u16 16),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1432,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u96 96),Z1432,Z1432⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 59 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1004,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z1004,Z1004⟩,⟨Z1782,(zp false [5,17] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1152 23),(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2056,(R (zp false [20,39] [46] 0 1 (by decide)) u104 104),Z2056,Z2056⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z507 u78 78),(zp true [59,62] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1339,(R (zp true [25,28,37] [] 0 0 (by decide)) u93 93),Z1339,Z1339⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3393,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z774,(zp true [11,19,47] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1525,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u100 100),Z1525,Z1525⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z164,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z164,Z164⟩,⟨Z1042,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1042,Z1042⟩,⟨Z1863,(zp false [6,17] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨Z2787,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z349 u87 87),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1169 23),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2178,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2178,Z2178⟩,⟨Z3080,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z3080,Z3080⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,14,62] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1361,(zp true [25,38,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3454,(R (zp false [29,39,53] [] 0 0 (by decide)) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,26,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1579,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z1579,Z1579⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 44 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z933,(zp true [11,38,41] [] 0 0 (by decide)),Z933,Z933⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1106,(zp true [14,19,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1987,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z1987,Z1987⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z380,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z380,Z380⟩,⟨(R Z1302 u93 93),(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2225 43),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3252,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z3252,Z3252⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1419,(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1419,Z1419⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 53 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z992,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u120 Z2665 120),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z269,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z269,Z269⟩,⟨Z1138,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u96 96) u100 100),Z1138,Z1138⟩,⟨Z2022,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2022,Z2022⟩,⟨Z2987,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z475,(zp true [41,59] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1319,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1319,Z1319⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3326,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1471,(R (R (R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u93 93) u100 100) u126 126),Z1471,Z1471⟩,⟨Z2474,(zp false [5,29,33] [] 0 0 (by decide)),Z2474,Z2474⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1008,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z1008,Z1008⟩,⟨Z1807,(zp false [5,24] [46] 0 1 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z309,(zp true [19,25] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R u23 Z1156 23),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2064,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z2064,Z2064⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z512,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z512,Z512⟩,⟨Z1343,(R (zp true [25,28,62] [] 0 0 (by decide)) u93 93),Z1343,Z1343⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3399,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3399,Z3399⟩⟩,⟨⟨Z810,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z810,Z810⟩,⟨Z1540,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u96 96) u100 100),Z1540,Z1540⟩,⟨bk113.1.2.1.1.1,(zp false [6,17,29] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 34 5 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [11,14] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u100 100),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨bk109.1.1.2.1.1,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2816 120),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u104 104),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z353,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),Z353,Z353⟩,⟨(R u23 Z1206 23),(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2200,(zp false [29,51] [46] 0 1 (by decide)),Z2200,Z2200⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z579,(zp true [7,19,37] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1383,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1383,Z1383⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3460,(zp false [30,33,51] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z904,(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z904,Z904⟩,⟨(R u23 Z1583 23),(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 47 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u23 Z953 23),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1630,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1630,Z1630⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1110,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1110,Z1110⟩,⟨(R Z1991 u104 104),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2946,(zp false [17,20,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u96 96) u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1307,(zp true [19,47,62] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3261 u128 128),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1423,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1423,Z1423⟩,⟨bk109.2.1.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.conC 9 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z996,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z996,Z996⟩,⟨Z1754,(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),Z1754,Z1754⟩,⟨(R Z2678 u100 100),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨Z273,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),Z273,Z273⟩,⟨(R Z1142 u88 88),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2044 u104 104),(zp false [18,51] [46] 0 1 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2994 u126 126),(R (zp false [17,29,39] [] 0 0 (by decide)) u104 104),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z488,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z488,Z488⟩,⟨Z1323,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1323,Z1323⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3339,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z752,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z752,Z752⟩,⟨Z1489,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),Z1489,Z1489⟩,⟨(R (R Z2485 u104 104) u128 128),(zp false [5,29,57] [] 0 0 (by decide)),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1019,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1849,(zp false [5,30] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z330,(zp true [19,41] [16] 1 0 (by decide)),Z330,Z330⟩,⟨(R u23 Z1160 23),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1353,(R (zp true [25,31,47] [] 0 0 (by decide)) u96 96),Z1353,Z1353⟩,⟨bk45.2.1.1.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk45.2.1.1.2.2.1,bk45.2.1.1.2.2.1⟩,⟨Z3420,(zp false [29,30,51] [] 0 0 (by decide)),Z3420,Z3420⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(zp true [11,25,37] [] 0 0 (by decide)),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨Z2522,(zp false [6,20,29] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z181,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z181,Z181⟩,⟨(R (R Z1094 u87 87) u93 93),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1943,(zp false [6,51] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨(R Z2839 u87 87),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z359,(zp true [26,41] [16] 1 0 (by decide)),Z359,Z359⟩,⟨Z1215,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1215,Z1215⟩,⟨Z2204,(zp false [30,53] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z3105,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1403,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1403,Z1403⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨Z908,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z908,Z908⟩,⟨(R u23 Z1587 23),(R (R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 42 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z924,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z924,Z924⟩,⟨(R u23 Z1592 23),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2575,(zp false [9,17,24] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R Z192 u100 100),(zp true [11,38] [16] 1 0 (by decide)),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1099,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z1962,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1962,Z1962⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u104 104),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z369,(R (R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u93 93) u126 126),Z369,Z369⟩,⟨Z1266,(R (zp true [19,35,38] [] 0 0 (by decide)) u100 100),Z1266,Z1266⟩,⟨bk43.1.2.2.2.1.1,(zp false [51,54] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R (R Z3153 u93 93) u126 126),(zp false [20,29,53] [] 0 0 (by decide)),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z609,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z609,Z609⟩,⟨(R Z1410 u92 92),(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.2.1.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 48 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z983 u87 87),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u78 78) u100 100),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u64 Z1640 64),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2650 u56 56),(zp false [9,30,57] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z247,(R (R (zp true [13,35] [32] 0 1 (by decide)) u78 78) u100 100),Z247,Z247⟩,⟨Z1115,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1115,Z1115⟩,⟨Z2000,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2000,Z2000⟩,⟨Z2970,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2970,Z2970⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u100 100) u126 126),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1312,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1312,Z1312⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3274 64),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1429,(R (R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96) u100 100),Z1429,Z1429⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 57 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1001,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1001,Z1001⟩,⟨(R Z1779 u100 100),(zp false [5,9] [46] 0 1 (by decide)),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨bk49.2.1.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zp true [14,37] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1149 23),(R (zp true [14,35,62] [] 0 0 (by decide)) u100 100),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2051,(zp false [20,29] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z501,(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨Z1330,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1330,Z1330⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3375,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z764,(zp true [11,19,26] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1521,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1521,Z1521⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z159,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z159,Z159⟩,⟨(R Z1038 u88 88),(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96) u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1859,(zp false [5,54] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨(R u120 Z2773 120),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z344,(zp true [21,41] [16] 1 0 (by decide)),Z344,Z344⟩,⟨(R u23 Z1166 23),(zp true [19,26,47] [] 0 0 (by decide)),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2175,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2175,Z2175⟩,⟨Z3067,(zp false [18,29,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1358,(R (zp true [25,35,62] [] 0 0 (by decide)) u100 100),Z1358,Z1358⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3439,(zp false [29,33,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1576,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1576,Z1576⟩,⟨bk49.1.2.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 44 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z930,(R (zp true [11,35,62] [] 0 0 (by decide)) u100 100),Z930,Z930⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨bk49.2.1.1.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1103,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1103,Z1103⟩,⟨Z1975,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1975,Z1975⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1284,(zp true [19,38,41] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3237,(zp false [20,30,57] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1416,Z1416⟩,⟨bk45.2.2.1.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 51 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z989,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z989,Z989⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [3,18] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u120 Z2659 120),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z262,(R (R (R (zp true [13,61] [16] 0 0 (by decide)) u62 62) u78 78) u126 126),Z262,Z262⟩,⟨Z1129,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1129,Z1129⟩,⟨Z2018,(zp false [17,54] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2976,(zp false [17,24,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z466,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z466,Z466⟩,⟨Z1316,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1316,Z1316⟩,⟨(R u107 Z2241 107),(zp false [3,17,18] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1433,(R (R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u93 93) u96 96) u126 126),Z1433,Z1433⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [5,27,39] [] 0 0 (by decide)) u92 92) u104 104),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 8 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1005,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1784,(zp false [5,18] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1153 23),(zp true [14,38,62] [] 0 0 (by decide)),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2058,(zp false [20,54] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u88 88) u104 104),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1340,(R (zp true [25,28,38] [] 0 0 (by decide)) u93 93),Z1340,Z1340⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3394,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3394,Z3394⟩⟩,⟨⟨Z775,(zp true [11,19,59] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1527,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u96 96) u100 100),Z1527,Z1527⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z165,Z165⟩,⟨(R u23 Z1044 23),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1890,(zp false [6,18] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2801,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z2801,Z2801⟩⟩,⟨⟨(R Z350 u87 87),(zp true [25,59] [32] 0 1 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1174 23),(R (zp true [19,28,37] [] 0 0 (by decide)) u93 93),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2193,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2193,Z2193⟩,⟨Z3092,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z3092,Z3092⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,19,26] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1362,(zp true [25,38,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3455,(zp false [29,51,57] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u23 Z1580 23),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z934,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z934,Z934⟩,⟨Z1626,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1626,Z1626⟩,⟨bk113.2.1.2.1.1,(zp false [9,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1107,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1107,Z1107⟩,⟨Z1988,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1988,Z1988⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,20,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z381,(R (R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u96 96) u126 126),Z381,Z381⟩,⟨Z1304,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1304,Z1304⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3255,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z3255,Z3255⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1420,(R (R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1420,Z1420⟩,⟨bk45.2.1.2.1.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 53 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z993,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1731,(zp false [3,29] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨(R u120 Z2667 120),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z270,(zp true [14,19] [16] 1 0 (by decide)),Z270,Z270⟩,⟨Z1139,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1139,Z1139⟩,⟨Z2038,(zp false [18,29] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2988,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩⟩,⟨⟨Z477,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z477,Z477⟩,⟨Z1320,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1320,Z1320⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3327,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u88 88) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1477,(R (R (zp true [28,35,62] [] 0 0 (by decide)) u93 93) u100 100),Z1477,Z1477⟩,⟨(R (R Z2482 u104 104) u128 128),(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 7 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1009,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2734,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z310 23),(R (zp true [19,28] [16] 1 0 (by decide)) u93 93),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1157 23),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2067,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2067,Z2067⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [7,11,62] [] 0 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1350,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u96 96) u100 100),Z1350,Z1350⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3412,(R (R (zp false [27,33,39] [] 0 0 (by decide)) u92 92) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z812,(zp true [11,25,26] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R (R (R Z1567 u93 93) u96 96) u126 126),(R (R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u96 96) u100 100) u126 126),(R (R (R Z1567 u93 93) u96 96) u126 126),(R (R (R Z1567 u93 93) u96 96) u126 126)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [11,19] [16] 1 0 (by decide)),Z173,Z173⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u100 100) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,29] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2818 120),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z354,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z354,Z354⟩,⟨(R u23 Z1207 23),(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2201,(zp false [29,53] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R Z3102 u92 92),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,19,38] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1384,(zp true [25,47,62] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3462,(R (zp false [30,39,51] [] 0 0 (by decide)) u104 104),Z3462,Z3462⟩⟩,⟨⟨Z905,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z905,Z905⟩,⟨Z1584,(R (R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1584,Z1584⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 47 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z960,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z960,Z960⟩,⟨(R u64 Z1632 64),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1111,(zp true [14,25,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R Z1992 u104 104),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2956,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2956,Z2956⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1308,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1308,Z1308⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3262 u128 128),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1424,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1424,Z1424⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 57 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z997,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨Z1755,(zp false [3,51] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨Z2681,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z276,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z276,Z276⟩,⟨(R Z1143 u88 88),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2046 u104 104),(zp false [18,53] [46] 0 1 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2995 u126 126),(zp false [17,29,51] [] 0 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z489,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨Z1324,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),Z1324,Z1324⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3353,(zp false [24,29,30] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z753,(R (zp true [11,14,35] [] 0 0 (by decide)) u100 100),Z753,Z753⟩,⟨Z1490,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),Z1490,Z1490⟩,⟨(R (R Z2486 u104 104) u128 128),(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1025,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93) u96 96),Z1025,Z1025⟩,⟨Z1850,(zp false [5,33] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z331,(zp true [19,47] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R u23 Z1161 23),(zp true [19,25,62] [] 0 0 (by decide)),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3047,(zp false [18,29,33] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u78 78) u100 100),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1354 u92 92),(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3432,(zp false [29,30,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(zp true [11,25,38] [] 0 0 (by decide)),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1572,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u96 96) u126 126),Z1572,Z1572⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 36 5 (by decide))⟩⟩,⟨⟨⟨Z184,(R (zp true [11,35] [16] 1 0 (by decide)) u100 100),Z184,Z184⟩,⟨Z1095,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1947,(zp false [6,53] [46] 0 1 (by decide)),Z1947,Z1947⟩,⟨(R u120 Z2867 120),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z360,(zp true [26,41] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1218,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1218,Z1218⟩,⟨Z2205,(zp false [30,54] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨bk45.2.2.2.2.2.1,(zp false [20,29,30] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1404,(R (R (zp true [26,28,35] [] 0 0 (by decide)) u93 93) u100 100),Z1404,Z1404⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨Z920,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z920,Z920⟩,⟨Z1588,(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1588,Z1588⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 41 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
