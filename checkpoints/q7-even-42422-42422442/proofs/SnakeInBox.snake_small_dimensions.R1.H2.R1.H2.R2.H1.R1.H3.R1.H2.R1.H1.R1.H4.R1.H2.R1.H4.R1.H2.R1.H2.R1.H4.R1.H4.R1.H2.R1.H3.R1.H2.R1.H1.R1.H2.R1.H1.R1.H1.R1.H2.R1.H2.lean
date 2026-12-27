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
private def s34880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 130849266139184) (lf 57349)) (node (lf 10805780625) (lf 136349106503696) (lf 10805780625) (lf 10805780625)) (node (lf 8523341879) (lf 1117005965339246664) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 8560054939110678544396) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (node (lf 89464347826477860678582280) (lf 8265096191712208519192) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 42336231399437) (lf 122605076414478) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718443) (lf 8781505941087655018510) (lf 17114718443) (lf 17114718443))) (node (node (lf 7600770206283894702214) (lf 819744752982736926) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449485351) (lf 98966650126366) (lf 7449485351) (lf 7449485351)) (node (lf 9003002018649834406036) (lf 14965735472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121032761) (lf 1062940782262845478) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282175639) (lf 15033983072) (lf 12282175639) (lf 12282175639)) (node (lf 846776247694688404) (lf 1116987273641410604) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056395) (lf 765686708812726280) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 1044925280483213348) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3539285) (lf 1062952873400696888) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 7526983234382605828120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 9372062995410194464846) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1044912086343680012) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 878301992559493136) (lf 2885787659) (lf 2885787659)) (node (lf 128654404575394) (lf 810742494416699420) (lf 128654404575394) (lf 128654404575394)) (node (lf 1062970472097464460) (lf 1062972117538930708) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852679219) (lf 738671708118220820) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389073414974177288) (lf 11275624488) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288670225) (lf 112160789856286) (lf 3288670225) (lf 3288670225)) (node (lf 2023635) (lf 127558314950712) (lf 2023635) (lf 2023635)) (node (lf 139654823035114) (lf 104464342564912) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 10330573028832560971784) (lf 819734300642738192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802505322675) (lf 116559775957036) (lf 135802505322675) (lf 135802505322675)) (node (lf 778319) (lf 855758701360300040) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 1071947978161651750) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 774702703623634968) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 122604673695752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835899561) (lf 747685508603494414) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42333143965709) (lf 927831143637172248) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 475164) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998050958) (lf 122606553006116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641205973) (lf 801722101290909716) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 918841538581725238) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177395601554) (lf 927833887450021928) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288921) (lf 720654014831771656) (lf 6510288921) (lf 6510288921)) (node (lf 25770786912) (lf 1062952876890751036) (lf 25770786912) (lf 25770786912))) (node (node (lf 3959660571) (lf 9150341744470226436112) (lf 3959660571) (lf 3959660571)) (node (lf 66524279119913) (lf 9150539922645040398388) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 8707529812508821061644) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 801734195516145706) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061863) (lf 83567716024344) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877828) (lf 1004400582834143244) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234301610) (lf 78069084061710) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891648401546) (lf 13086703644) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915460010125) (lf 7600815249972386922526) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 116009885696042) (lf 1745107) (lf 1745107)) (node (lf 16712130803) (lf 1098959680724140052) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108257235077) (lf 116559171977288) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864341) (lf 113260972589096) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007699) (lf 882793497022201864) (lf 1007699) (lf 1007699)) (node (lf 3244301) (lf 8560054952304818077732) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613777367054) (lf 918813493921644560) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 33539064504349) (lf 116560447045686) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 7010501415318493364236) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 8560136020396645777450) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1062952873400696880) (lf 1106053)) (node (lf 1008894837821472912) (lf 756688302966538264) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114325175) (lf 16643981384) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 801717702841729036) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 123155503644696) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 1044957718626762766) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718415) (lf 765699907515662356) (lf 17114718415) (lf 17114718415))) (node (node (lf 927828394254614662) (lf 107212987498526) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228210727) (lf 7822239229252087496734) (lf 4228210727) (lf 4228210727)) (node (lf 974937) (lf 116011630624816) (lf 974937) (lf 974937)) (node (lf 136905641238745) (lf 93469226237994) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282224791) (lf 16644595832) (lf 12282224791) (lf 12282224791)) (node (lf 1098981675319459988) (lf 1116987273641525292) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810525) (lf 882780298319101960) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 846766895268331556) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3473751) (lf 1062953972912341048) (lf 872488965)) (node (lf 95119098552453) (lf 9371657641756916432920) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 8707709956493916209164) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403029131) (lf 10939924496) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 927836086473162780) (lf 1417261) (lf 1417261)) (node (lf 61028331806795) (lf 116009886548010) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880243) (lf 6567788569145960087572) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724190736521) (lf 954857689941966892) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439150206995) (lf 9150593953745941037086) (lf 32439150206995) (lf 32439150206995)) (node (lf 1826967) (lf 1062972120223285308) (lf 1826967) (lf 1826967)) (node (lf 115457101795695841518534718) (lf 129753110380592) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88520954912905) (lf 9663905808) (lf 88520954912905) (lf 88520954912905)) (node (lf 855784546461073558) (lf 7822239241346715402292) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827023) (lf 1071931485487497224) (lf 1827023) (lf 1827023)) (node (lf 3424553) (lf 846767993437749286) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 9150359763266782461976) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302198343) (lf 122604673957896) (lf 5302198343) (lf 5302198343)) (node (lf 7449976939) (lf 1071944681774759950) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 13087473688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 1117004865827602460) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 1004396186532397094) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117027414004498644) (lf 846758097833099284) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 15944596496389) (lf 1008913531129298998) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638579221) (lf 927833887450136616) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272277) (lf 639585917098639368) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 1099005863165591656) (lf 3252619) (lf 3252619))) (node (node (lf 86871821664394) (lf 774698304637599760) (lf 86871821664394) (lf 86871821664394)) (node (lf 11511308765289750364200) (lf 136351522422836) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 106994141370981130044981282) (lf 87970325856268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 882798990016774186) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 10201022488) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 122604942393356) (lf 1663051) (lf 1663051)) (node (lf 1639370194860736556) (lf 801718802756026382) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 17043571204107) (lf 112163272884252) (lf 17043571204107) (lf 17043571204107)) (node (lf 846771849111306380) (lf 6715389548831227346974) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 950367284923760682) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 801730904363253796) (lf 17114783987) (lf 17114783987))) (node (node (lf 954846693886673028) (lf 139651063988296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987297813) (lf 9371954888128416448552) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007643) (lf 738665108900970504) (lf 1007643) (lf 1007643)) (node (lf 3457297) (lf 846766893926055972) (lf 3457297) (lf 3457297))) (node (node (lf 105014166282383) (lf 9664266256) (lf 105014166282383) (lf 105014166282383)) (node (lf 1423171021246464044) (lf 139650191573046) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 7852597349) (lf 8707601870102859120652) (lf 7852597349) (lf 7852597349)) (node (lf 3309885) (lf 8560145027595900534826) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1062957271447273520) (lf 1597573)) (node (lf 417827) (lf 83566776254488) (lf 417827) (lf 417827)) (node (lf 12819341473) (lf 116561923440716) (lf 12819341473) (lf 12819341473)) (node (lf 7449944167) (lf 882782497342357516) (lf 7449944167) (lf 7449944167))) (node (node (lf 684626317392527492) (lf 3244417) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127554691580040) (lf 86865311154204) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886871693) (lf 1004393986301149204) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960233) (lf 855771900063236116) (lf 16040960233) (lf 16040960233))) (node (node (lf 44531361898509) (lf 1008913529518686238) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449436175) (lf 1008893184392511518) (lf 7449436175) (lf 7449436175)) (node (lf 581655) (lf 129757338239024) (lf 581655) (lf 581655)) (node (lf 1121531563521933528) (lf 93469226434602) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31337759301653) (lf 6346364587667236257808) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633258023) (lf 9150503889449974857772) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820749) (lf 855758700152291336) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 9003074047650059616292) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 134148203872312) (lf 1409392645)) (node (lf 99517413499013) (lf 756688305114120216) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 139654620758136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 882782498147827724) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 878288798956634136) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416811) (lf 819754091852234780) (lf 59926672416811) (lf 59926672416811)) (node (lf 100948774286038799349235726) (lf 10738098256) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528305913909) (lf 765693304271880212) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 720655664502898824) (lf 878301994975412276) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 92487031301390908245950482) (lf 94569274638376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002143725928598) (lf 1071984269629177960) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 140204310388927) (lf 846774597218435122) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 720660063086346376) (lf 711647910793822224) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 12080070708) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12986944728738600517712) (lf 6936615359831718608908) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457327) (lf 7231970444888118886438) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 1035920284480454790) (lf 7527082313574408159256) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120453701) (lf 1004380791624548364) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 6936723447322287325198) (lf 16846266603) (lf 16846266603))) (node (node (lf 112711552835723) (lf 107213658325020) (lf 112711552835723) (lf 112711552835723)) (node (lf 59927477723149) (lf 14227767324) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750412305) (lf 1004406082137194534) (lf 53331750412305) (lf 53331750412305)) (node (lf 1103514964915290292) (lf 1098959680723943444) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801187861) (lf 10939334714) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 1144006672785145896) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272217) (lf 639585919246123016) (lf 15101272217) (lf 15101272217)) (node (lf 3326211) (lf 6936723459416915230756) (lf 3326211) (lf 3326211))) (node (node (lf 10478164998020038606868) (lf 6715425569931664982032) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33539064487979) (lf 12214288438) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 882793497290637324) (lf 1876163) (lf 1876163)) (node (lf 3227961) (lf 1071950177184907306) (lf 3227961) (lf 3227961)))) (node (node (node (lf 40134926016521) (lf 3342709) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 1116976278525247512) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 1004384090293698574) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900154029) (lf 855761998687174670) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5301739535) (lf 123158389325852) (lf 5301739535) (lf 5301739535)) (node (lf 8707709974640019669132) (lf 94568603549726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 1044951123436044330) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 1062939682751217700) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 13825761358) (lf 1237015) (lf 1237015)) (node (lf 134702859460787) (lf 98967589650476) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810635) (lf 747672308155727880) (lf 1810635) (lf 1810635)) (node (lf 3277077) (lf 1062939679261065252) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843104910) (lf 112159850332176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 13690830906) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 6936723446222775697420) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 9003074050948594499626) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1098976173398360114) (lf 1597575)) (node (lf 1466531) (lf 6346391613663047041048) (lf 1466531) (lf 1466531)) (node (lf 12752224416) (lf 139651667968076) (lf 12752224416) (lf 12752224416)) (node (lf 16577798375) (lf 1071933684510490636) (lf 16577798375) (lf 16577798375))) (node (node (lf 756688309946753156) (lf 878288798419763216) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7181131819) (lf 819747494782369820) (lf 7181131819) (lf 7181131819)) (node (lf 130306960629901) (lf 1004400583371014164) (lf 130306960629901) (lf 130306960629901)) (node (lf 1949932) (lf 738671705970737172) (lf 1949932) (lf 1949932))) (node (node (lf 26939175837705) (lf 878301994170105896) (lf 26939175837705) (lf 26939175837705)) (node (lf 11142328850567661961254) (lf 1116979577060130846) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1827033) (lf 116011093688376) (lf 1827033) (lf 1827033)) (node (lf 8523833403) (lf 1098971778305130538) (lf 8523833403) (lf 8523833403))) (node (node (lf 10330428896601853558792) (lf 83572547584016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407757334) (lf 9150512896649229615148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305037) (lf 7231970428395444469768) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 91263223595046) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 8707746011679214305340) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 92369177608216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 1004392885984198664) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257833) (lf 6567707501054132387854) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 89620398686232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 1116992771199516700) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717199) (lf 950352990869733412) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724918087123332661300) (lf 81367618945044) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 87970662154376) (lf 13087703092) (lf 87970662154376) (lf 87970662154376)) (node (lf 819754100241744018) (lf 9150395800859894513704) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120901717) (lf 6272523563778688778248) (lf 8120901717) (lf 8120901717)) (node (lf 1148553160883421374) (lf 127554087092280) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 972865490711134344) (lf 756683907067609104) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 31339772715033) (lf 9150503893848021368884) (lf 31339772715033) (lf 31339772715033)) (node (lf 1013431976714764448) (lf 6272559594774731063308) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309873) (lf 8781496947082539794470) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 98966247473176) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 1004393985764278284) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 765690005736996878) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 107214463729692) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 1144050653250650140) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 116009885630506) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 8707709960891962720276) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190675) (lf 123156241842234) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286613) (lf 112161460944936) (lf 33538930286613) (lf 33538930286613)) (node (lf 761931) (lf 666607517010395144) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 765702100364902436) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 819734301850910736) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550600218) (lf 112162400469046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 1098966279404814348) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 1062942977796014122) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 112160387203096) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 950352989393338382) (lf 13893197963) (lf 13893197963)) (node (lf 130307497500845) (lf 846754800640425998) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365063) (lf 878294296917508126) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288686607) (lf 7527082316872943042590) (lf 3288686607) (lf 3288686607)) (node (lf 134705007206549) (lf 1098994318964588586) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528440295481) (lf 801732003874881574) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691241495) (lf 14228414548) (lf 3691241495) (lf 3691241495)) (node (lf 103915996881045) (lf 7600878308063751618604) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 8560036922513145774088) (lf 2056415) (lf 2056415)) (node (lf 3408153) (lf 7010564478907416199204) (lf 3408153) (lf 3408153))) (node (node (lf 10805829785) (lf 113259361976336) (lf 10805829785) (lf 10805829785)) (node (lf 4228341791) (lf 15033172026) (lf 4228341791) (lf 4228341791)) (node (lf 6778560549) (lf 6936741460621285212172) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 104457765847088) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3539273) (lf 882808885621522480) (lf 90119)) (node (lf 123705863905425) (lf 9372062961325334003728) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216672799) (lf 13825065032) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443613413) (lf 8707628891700623392780) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 9150539907251877609496) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 950362884998135822) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943823) (lf 9002866869972572291086) (lf 16040943823) (lf 16040943823))) (node (node (lf 927820697673220230) (lf 878301993499017246) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228259855) (lf 9371756724247253647390) (lf 4228259855) (lf 4228259855)) (node (lf 9002984002601856041108) (lf 116011093688368) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8120901689) (lf 1071947981517602854) (lf 8120901689) (lf 8120901689))) (node (node (lf 10671546515) (lf 16643981347) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675319574692) (lf 11543199788) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 74770549178376) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 1062939679261130788) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1071960072789655608) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 7600770210677578252312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 139651802185806) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 7231970430594467725324) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 89619861815312) (lf 5033271307) (lf 5033271307)) (node (lf 1053936882281627786) (lf 819749693805658140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854107422429315212) (lf 1099000914557960212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 8707601874500905631764) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605750796) (lf 13087604776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1369121227708629008) (lf 9150512888952648220702) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728663) (lf 130856849883192) (lf 1728663) (lf 1728663)) (node (lf 2089087) (lf 107762877497392) (lf 2089087) (lf 2089087))) (node (node (lf 88520954929301) (lf 79168729743376) (lf 88520954929301) (lf 88520954929301)) (node (lf 100617327796375) (lf 123156845821996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1040479) (lf 882780299124572168) (lf 1040479) (lf 1040479)) (node (lf 3326245) (lf 801731996895559718) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 3691323431) (lf 7600833261072361553944) (lf 3691323431) (lf 3691323431)) (node (lf 1026937276495052932) (lf 122604673761288) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016041) (lf 765699907113009166) (lf 16712016041) (lf 16712016041))) (node (node (lf 42334217707533) (lf 954870333587488792) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416805) (lf 139646432919580) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998018190) (lf 1044957720103157796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641205941) (lf 7010564470111323176980) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220629) (lf 954863187500105782) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1008898681950650408) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 6051171642093026263048) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 1071960076145508412) (lf 3187075) (lf 3187075))) (node (node (lf 3959676955) (lf 92368640737296) (lf 3959676955) (lf 3959676955)) (node (lf 66524279119897) (lf 116560312827956) (lf 66524279119897) (lf 66524279119897)) (node (lf 876647) (lf 738678309214519308) (lf 876647) (lf 876647)) (node (lf 3506485) (lf 93462246850602) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 918817891968040984) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 122604942196748) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 846754799298150414) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 10939334684) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304812884133) (lf 8264898036627138740254) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728707) (lf 122606955462698) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 747687708834709540) (lf 17114800375) (lf 17114800375))) (node (node (lf 117110136316053) (lf 116561319460936) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661720085) (lf 9371873823335123632168) (lf 33538661720085) (lf 33538661720085)) (node (lf 679963) (lf 87970057682952) (lf 679963) (lf 679963)) (node (lf 3293453) (lf 8707628904894762926116) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572064459407374) (lf 927820693310603280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064438813) (lf 9150593966940080570422) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 7231862344203410636812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178813) (lf 8707709972986590625834) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1071960072789655600) (lf 1138821)) (node (lf 303139) (lf 774702701744455704) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 1144050653250650184) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 76969572433932) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919873962120) (lf 136349643374616) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827939109294114947140) (lf 1062972117136277518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485263) (lf 87970862727188) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 918841536971112478) (lf 1187857) (lf 1187857)) (node (lf 2886000655) (lf 100066161770526) (lf 2886000655) (lf 2886000655)) (node (lf 729111) (lf 122608700391472) (lf 729111) (lf 729111)) (node (lf 1121531563521933528) (lf 846770199171924010) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282159239) (lf 17046986878) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 11543314476) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 74772159791112) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 8560136017098110894116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1098982770468175928) (lf 1409359877)) (node (lf 125905692598437) (lf 6641584554839210524696) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 139652204838996) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 8781496932788888633356) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476770955) (lf 13087408144) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 1116987273641295900) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523139599) (lf 122606956314666) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846315699) (lf 6936723450620822208532) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417992845) (lf 954870334929666092) (lf 88520417992845) (lf 88520417992845)) (node (lf 32439284424723) (lf 123155906297886) (lf 32439284424723) (lf 32439284424723)) (node (lf 2023623) (lf 1098994320172548156) (lf 2023623) (lf 2023623)) (node (lf 140204578889967) (lf 130852622024752) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 119307817394325) (lf 6198817656675055681552) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220161190) (lf 8264961099116549947444) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2089183) (lf 1098953083654373384) (lf 2089183) (lf 2089183)) (node (lf 3162411) (lf 855775192826708006) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774343) (lf 94568200896536) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503843527) (lf 1044957718224109576) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 6936714440123032567822) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017453136196747268) (lf 1144021517937393688) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124849165) (lf 13690830876) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523155985) (lf 122606686961702) (lf 44535523155985) (lf 44535523155985)) (node (lf 1117027414004498612) (lf 855765297222058004) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 29139004497941) (lf 12215148598) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 1008898681950765096) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711885013) (lf 6567680476157833232392) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 6272640672762163413028) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 7600833256674315042832) (lf 33537050976269) (lf 33537050976269)) (node (lf 11511308765289750364184) (lf 139650057355316) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1892581) (lf 801728703997820940) (lf 1892581) (lf 1892581)) (node (lf 3506487) (lf 93463857463338) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3228021) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 1143997876692008984) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 1044957718492545036) (lf 5302231115) (lf 5302231115)) (node (lf 1639370194458083372) (lf 6936777490517815869454) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 17043571204103) (lf 113260637044764) (lf 17043571204103) (lf 17043571204103)) (node (lf 1062952877763674276) (lf 774706001218994206) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 1004410480452206634) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 90170691354660) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087250813074) (lf 954875284275494988) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93091568025198314593337364) (lf 136350717116456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608356753915930) (lf 6936714436824497684488) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522833) (lf 855774093315014692) (lf 3522833) (lf 3522833))) (node (node (lf 105014031999119) (lf 1143993478645612560) (lf 105014031999119) (lf 105014031999119)) (node (lf 1423171020843745308) (lf 136347495497786) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 7047258181) (lf 9002749775282748817420) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 8707718980185845383210) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1099008059235991600) (lf 1138823)) (node (lf 1351843) (lf 83567715778584) (lf 1351843) (lf 1351843)) (node (lf 12752224416) (lf 123158993305676) (lf 12752224416) (lf 12752224416)) (node (lf 7047274535) (lf 76971183046668) (lf 7047274535) (lf 7047274535))) (node (node (lf 756683911430455428) (lf 878285499884830736) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127554691563656) (lf 10603446300) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306960629957) (lf 950352989795991572) (lf 130306960629957) (lf 130306960629957)) (node (lf 15973843176) (lf 882793497827508244) (lf 15973843176) (lf 15973843176))) (node (node (lf 26939175854089) (lf 10940039198) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449600039) (lf 1116979577060016158) (lf 7449600039) (lf 7449600039)) (node (lf 974871) (lf 130856849883184) (lf 974871) (lf 974871)) (node (lf 136905708339416) (lf 1044928582776586282) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 31337759301641) (lf 684626312090026000) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 112161729380396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820701) (lf 74772159856648) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 765703199339659302) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 1062977062656868408) (lf 2483134469)) (node (lf 125906229502117) (lf 7527028270378879615000) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 116009886015530) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757367775272) (lf 8707745985290935238668) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 13624270987) (lf 878294296514854936) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898341) (lf 1116991671687872540) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 127558315409512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272316468) (lf 7010528441314304147476) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 79724123619464) (lf 107214463893556) (lf 79724123619464) (lf 79724123619464)) (node (lf 100617462112403) (lf 810740296735686696) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777753) (lf 1099008066416705644) (lf 1777753) (lf 1777753)) (node (lf 1148555360443678942) (lf 855781796473192498) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7969714099905612644488) (lf 9150296708473952649232) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772813353) (lf 1008905279020531764) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890961569) (lf 639588118269378572) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211569) (lf 846767994779959334) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 7822230218754297856024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 1004384090159480844) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 7010510423617259749390) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 94568939094044) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307651596) (lf 1117015860944044060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 1004407181648838694) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117027413064843444) (lf 7231970434992514236436) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 83417800140907063963435012) (lf 112161125400634) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412517) (lf 7600977385056530694184) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711884953) (lf 666607515399782408) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 747687703466000420) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020038606860) (lf 810727102596153360) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94902964506261946789871642) (lf 954863182198407222) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876131) (lf 87970326118412) (lf 1876131) (lf 1876131)) (node (lf 3277113) (lf 1098971775351783466) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 10201137176) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893214411) (lf 122606285078542) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 78070694739982) (lf 15906676941) (lf 15906676941))) (node (node (lf 5301854223) (lf 1335324) (lf 5301854223) (lf 5301854223)) (node (lf 1062952877763625100) (lf 9371720695450234617886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134705007239381) (lf 1062965521945559082) (lf 134705007239381) (lf 134705007239381)) (node (lf 9372063017957968363702) (lf 1071946882005975076) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2080579607) (lf 13826023502) (lf 2080579607) (lf 2080579607)) (node (lf 99517816152213) (lf 819749694074175532) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 6936723444023752441864) (lf 2056413) (lf 2056413)) (node (lf 3293461) (lf 1071946878650023972) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627843072142) (lf 9371864802941729341456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341815) (lf 13825065018) (lf 4228341815) (lf 4228341815)) (node (lf 7315693605) (lf 765688905688498188) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 97860293378096) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 882808885621522488) (lf 1204363)) (node (lf 1351717) (lf 6641539518842936737816) (lf 1351717) (lf 1351717)) (node (lf 1556640) (lf 116562057658446) (lf 1556640) (lf 1556640)) (node (lf 15638257863) (lf 1098955282677366796) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 878294295977984016) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 954855485616750620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062970472097464516) (lf 122605479067668) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1949928) (lf 6567779561946705330196) (lf 1949928) (lf 1949928))) (node (node (lf 44531361882121) (lf 107213658587176) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142328850567661961230) (lf 10603790366) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1777863) (lf 122608163455032) (lf 1777863) (lf 1777863)) (node (lf 8255332411) (lf 97867272699952) (lf 8255332411) (lf 8255332411))) (node (node (lf 10330573011789929414664) (lf 9371630615761105649680) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 93696104730988573316399126) (lf 113261241024556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832804045) (lf 846751502105542664) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 846767993437683750) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 1044938474622943292) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 6641602569237720039448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 1004393985495842824) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915945) (lf 6936642382528994508814) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1155085) (lf 89620398800920) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 12214255644) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 1004396186398179364) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320661) (lf 846758097833033748) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422724115) (lf 1144021519816441908) (lf 3422724115) (lf 3422724115)) (node (lf 1089971177462849698) (lf 98967321215016) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 5973385241) (lf 630578717843881992) (lf 5973385241) (lf 5973385241)) (node (lf 9408965512754617893054) (lf 130852622024760) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 972865490711117960) (lf 7527028265980833103888) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 66524279136297) (lf 112162266251316) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709958095008) (lf 666609713886167052) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162419) (lf 9002857875967457067046) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 819738698957897752) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 950352989259120652) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 6936741461720796839950) (lf 16040943787) (lf 16040943787))) (node (node (lf 774698310208405636) (lf 100066497314844) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 17046683676) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396576851988690042896) (lf 122606955397162) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986896951) (lf 9002857866071852417044) (lf 7986896951) (lf 7986896951))) (node (node (lf 117108257235091) (lf 1335354) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325524332597) (lf 7822347321140702724136) (lf 64325524332597) (lf 64325524332597)) (node (lf 1007709) (lf 765699906710355976) (lf 1007709) (lf 1007709)) (node (lf 3293449) (lf 6936741473815424745508) (lf 3293449) (lf 3293449))) (node (node (lf 10551960965571011592206) (lf 100065222246416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124557991190806554) (lf 7822347328837284118582) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990891) (lf 6272631652368769122316) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 1071950177184972842) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 9371864807339775852568) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 1004396184921784334) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1067481769849749676) (lf 8560136005003482988558) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113809185431687) (lf 774708756708950046) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485355) (lf 7822230222052832739358) (lf 7449485355) (lf 7449485355)) (node (lf 134704470204565) (lf 1099000916034355242) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131113) (lf 91270202982438) (lf 8121131113) (lf 8121131113))) (node (node (lf 10268893331) (lf 14227767363) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460773) (lf 7822239236948668891180) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728715) (lf 765686706665242632) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 9002812838871671652388) (lf 3424537) (lf 3424537))) (node (node (lf 10805829777) (lf 116557896908816) (lf 10805829777) (lf 10805829777)) (node (lf 8523341883) (lf 16643981370) (lf 8523341883) (lf 8523341883)) (node (lf 15906709733) (lf 7010528436916257636364) (lf 15906709733) (lf 15906709733)) (node (lf 3375433) (lf 5369167920) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 103359462211632) (lf 155655)) (node (lf 15100813465) (lf 139647641436176) (lf 15100813465) (lf 15100813465)) (node (lf 8523341855) (lf 14227767368) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 8781415867995595816972) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325703) (lf 3408255) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 1004406080526581774) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 9003056021156922195982) (lf 17114718439) (lf 17114718439))) (node (node (lf 927828394321764490) (lf 89620801339422) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449600049) (lf 819741997492781086) (lf 7449600049) (lf 7449600049)) (node (lf 9003002017000365523092) (lf 122608163455024) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643491687329514818043960) (lf 93469226172458) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282159251) (lf 16644333688) (lf 12282159251) (lf 12282159251)) (node (lf 1098981675319574676) (lf 918828887084433452) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056347) (lf 846751500763267080) (lf 2056347) (lf 2056347)) (node (lf 3440925) (lf 1098968476816965668) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 1098981670956531768) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 9150296712871999160344) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 9150593983432754987092) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 846753701128798220) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 107212047974416) (lf 5033517067) (lf 5033517067)) (node (lf 1053936882281627786) (lf 94562832187420) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062970472097415308) (lf 122606553661476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846332147) (lf 9002749779680795328532) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389090457605750792) (lf 1144021519011135528) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 113260301500446) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 950367286131720252) (lf 1827015) (lf 1827015)) (node (lf 8523800687) (lf 10738073648) (lf 8523800687) (lf 8523800687))) (node (node (lf 84122774184073) (lf 927820693310242832) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 136350985551916) (lf 105015642742935) (lf 105015642742935)) (node (lf 778271) (lf 1044909887320621064) (lf 778271) (lf 778271)) (node (lf 3162407) (lf 6936777503711955402790) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 7822194189957278826520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 1004406080123928584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117020816129425576) (lf 87970460073998) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 42334217805837) (lf 1008913529116033048) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350157) (lf 136347495497756) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092016033906830) (lf 1071979317867429924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641074869) (lf 801722102901522452) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15944596496403) (lf 954870335600754742) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538930286643) (lf 11274764328) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973286937) (lf 6124958618387998687240) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 1071961175657136190) (lf 3219847) (lf 3219847))) (node (node (lf 10671579283) (lf 9371702673355143708688) (lf 10671579283) (lf 10671579283)) (node (lf 66524279021593) (lf 9150593965840568942644) (lf 66524279021593) (lf 66524279021593)) (node (lf 942183) (lf 747685508469276684) (lf 942183) (lf 942183)) (node (lf 3359031) (lf 846770192460939306) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 927825091356999704) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 1004406080392364044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639370194860933164) (lf 78070694674446) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 918828891648401540) (lf 13086818332) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 92369580261406) (lf 130303739076749) (lf 130303739076749)) (node (lf 1990867) (lf 950362886877184042) (lf 1990867) (lf 1990867)) (node (lf 16712130791) (lf 765702107344224292) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283269) (lf 1335368) (lf 117110136283269) (lf 117110136283269)) (node (lf 64325524299813) (lf 116559507521576) (lf 64325524299813) (lf 64325524299813)) (node (lf 1007691) (lf 6125057697579801018376) (lf 1007691) (lf 1007691)) (node (lf 3375377) (lf 9002776810074652622884) (lf 3375377) (lf 3375377))) (node (node (lf 88521357582479) (lf 1008885487811231760) (lf 88521357582479) (lf 88521357582479)) (node (lf 33538661785629) (lf 123157516910646) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 738667310071709708) (lf 1876069) (lf 1876069)) (node (lf 3195197) (lf 8781496949281563050026) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1098981670956531760) (lf 1204357)) (node (lf 319523) (lf 810731499300290584) (lf 319523) (lf 319523)) (node (lf 140200551833759) (lf 17046683720) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 846753699786522636) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (node (lf 127554691580068) (lf 139648178307096) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344237589254090412032012) (lf 1071979316391034894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452495) (lf 801728704534691860) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9346855575561) (lf 927831144039825438) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449436199) (lf 9371765731446508404766) (lf 7449436199) (lf 7449436199)) (node (lf 680007) (lf 14965932080) (lf 680007) (lf 680007)) (node (lf 136905708437736) (lf 855777398426681386) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6715326495144419672198) (lf 17047249022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 7822338316140471222316) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321741) (lf 801715505831755784) (lf 6510321741) (lf 6510321741)) (node (lf 3359007) (lf 8707709969688055742500) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 1044942872669356088) (lf 2483101701)) (node (lf 99517145063557) (lf 6715371531134182948888) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042054213) (lf 136354475212896) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757368004648) (lf 9002857861673805905932) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624254603) (lf 107212584484888) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350187) (lf 11543085084) (lf 33538393350187) (lf 33538393350187)) (node (lf 61028331806735) (lf 14966587440) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224480056519836713138) (lf 765693303735009300) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417992841) (lf 11544059948) (lf 88520417992841) (lf 88520417992841)) (node (lf 92484965266054652776169490) (lf 136350046027806) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1630359) (lf 1062972120760156228) (lf 1630359) (lf 1630359)) (node (lf 140204578889919) (lf 134151156957232) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 119307280490633) (lf 6641539514444890226704) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220161174) (lf 100067638165556) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826975) (lf 720654015100207116) (lf 1826975) (lf 1826975)) (node (lf 3244331) (lf 91264834273318) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 819747502366670982) (lf 6715425574329711493144) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893165191) (lf 1062972116733624328) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 747675606690611214) (lf 7181262891) (lf 7181262891))) (node (node (lf 95117487743115) (lf 107212987154460) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723173) (lf 1117005965339246620) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412361) (lf 122606687027238) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117027414004367540) (lf 81369229623316) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 46731190542357) (lf 13087719478) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834773) (lf 1116985074618269736) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564368537) (lf 639585917635510280) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 747687701318516772) (lf 3293443) (lf 3293443))) (node (node (lf 10478020865789331144716) (lf 9150359758868735950864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94300641405253634983526424) (lf 100060390441014) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1925349) (lf 87970325921804) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 1044928579018031146) (lf 3178809) (lf 3178809)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061861) (lf 954846689523990552) (lf 31339370061861) (lf 31339370061861)) (node (lf 7181295691) (lf 1071979316256817164) (lf 7181295691) (lf 7181295691)) (node (lf 15906726093) (lf 8781451897892126474254) (lf 15906726093) (lf 15906726093))) (node (node (lf 2080514063) (lf 116559171977244) (lf 2080514063) (lf 2080514063)) (node (lf 1062944631225090188) (lf 7600833264370896437278) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 116009885892650) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 846766900637040676) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087049461892) (lf 13691543628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996995749) (lf 139649252048936) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827037) (lf 8560027915313891016712) (lf 1827037) (lf 1827037)) (node (lf 3178773) (lf 90165322580004) (lf 3178773) (lf 3178773))) (node (node (lf 8191075032088930599054) (lf 8265060158517142978576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12685058221) (lf 589882) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 6272640659568023879692) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 8781505956480817807402) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 855781789896474674) (lf 1204359)) (node (lf 1368227) (lf 1116976278524887064) (lf 1368227) (lf 1368227)) (node (lf 1556668) (lf 136353133035596) (lf 1556668) (lf 1556668)) (node (lf 7449927719) (lf 1044912086343614476) (lf 7449927719) (lf 7449927719))) (node (node (lf 756688309476966532) (lf 89619861569552) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1400875) (lf 1144001175226662940) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1004396185324437524) (lf 121509793800333) (lf 121509793800333)) (node (lf 15973843176) (lf 87970862989332) (lf 15973843176) (lf 15973843176))) (node (node (lf 44531361898505) (lf 13087522846) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449403407) (lf 10603675678) (lf 7449403407) (lf 7449403407)) (node (lf 103367511432038938879508502) (lf 134155384815664) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905574121688) (lf 1062942981286101034) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 31337759285257) (lf 684626313029550096) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 9371864818334892130348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241755165) (lf 1044909887320424456) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 765703199876530214) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 882808886426894396) (lf 4630618117)) (node (lf 125905692565637) (lf 7822176175558769311768) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 1004379691844468744) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757233557544) (lf 1062926485121794060) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476885643) (lf 878300893584719896) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 12080021532) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 130856850292846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434528969722038816768052) (lf 8707628896098669903892) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 87970662170764) (lf 954870335466537012) (lf 87970662170764) (lf 87970662170764)) (node (lf 133602945179827) (lf 7822230227550390878248) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510288981) (lf 5239505895649074839560) (lf 6510288981) (lf 6510288981)) (node (lf 1148555360443547838) (lf 1071954578587369522) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 972865490711134356) (lf 86871082516496) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 31339772813337) (lf 12080185396) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709958095064) (lf 720657313635139596) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244337) (lf 8560136018197622521894) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981061849222) (lf 8264952076524132401176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 122606285062156) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 8707610878401625505806) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 107213926793244) (lf 112709673787525) (lf 112709673787525)) (node (lf 90673421238057828838834188) (lf 15033171996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388905489) (lf 1044957720237375526) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023543) (lf 846758099175309332) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 113260637044794) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 8265060171711282511912) (lf 64324987412501) (lf 64324987412501)) (node (lf 1117015867454554264) (lf 6936642379230459625480) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663780156267462668) (lf 7600869285471334072336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550665770) (lf 12214403126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 1062937482385784844) (lf 1925351) (lf 1925351)) (node (lf 3309881) (lf 846770192461004842) (lf 3309881) (lf 3309881)))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 1143997876692123672) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 1004392886386851854) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 1071934784022183950) (lf 15906676909) (lf 15906676909))) (node (node (lf 87420906365067) (lf 1597468) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288686631) (lf 6715425577628246376478) (lf 3288686631) (lf 3288686631)) (node (lf 134704738771141) (lf 1071972721200316458) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 765703206855852070) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 1008922877850550356) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573477) (lf 819749695013699628) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 7010510420318724866056) (lf 1810587) (lf 1810587)) (node (lf 3326229) (lf 1098968476816900132) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140077751713934) (lf 8265069165716397735952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 14227767354) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852564549) (lf 6567806579146423091212) (lf 7852564549) (lf 7852564549)) (node (lf 3260741) (lf 846774590507466800) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335435) (lf 3473749) (lf 103359462211640) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 711652307900809240) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1540256) (lf 123159127523406) (lf 1540256) (lf 1540256)) (node (lf 15638257831) (lf 846753699786588172) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 774708755769425936) (lf 1006739467) (lf 1006739467)) (node (lf 129204227498123) (lf 1116985074618007580) (lf 129204227498123) (lf 129204227498123)) (node (lf 990904631520952460) (lf 950362885400789012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1933544) (lf 738671706507608084) (lf 1933544) (lf 1933544))) (node (node (lf 44533509398541) (lf 1008898686447255592) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288703017) (lf 1144001175227007006) (lf 3288703017) (lf 3288703017)) (node (lf 2023641) (lf 104459175182392) (lf 2023641) (lf 2023641)) (node (lf 17114816755) (lf 10737877040) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573028832560988180) (lf 711647907975233552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015642841255) (lf 8265096202707324796972) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160135106764) (lf 8560136001704948105224) (lf 123160135106764) (lf 123160135106764)) (node (lf 3227941) (lf 91264834207782) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 1062952873400860732) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 6715389545532692463640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276964839618) (lf 950352988990685192) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712016101) (lf 7010429358823966933006) (lf 16712016101) (lf 16712016101))) (node (node (lf 15944059559941) (lf 107212584845336) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 123151745237020) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998051014) (lf 122606552743972) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641320629) (lf 1044916484390125588) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 100066497347638) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 100066832859176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288969) (lf 6936606350433440595976) (lf 6510288969) (lf 6510288969)) (node (lf 8523817057) (lf 134151156957240) (lf 8523817057) (lf 8523817057))) (node (node (lf 1269787) (lf 7600815242275805528080) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 7822347327737772490804) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709958062240) (lf 6936642381429482881036) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195187) (lf 8781505954281794551846) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 7822239225953552613400) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1004396184787566604) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 7010528438015769264142) (lf 16846250155) (lf 16846250155))) (node (node (lf 918813498284261508) (lf 107214597963804) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059277) (lf 756691602709479454) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 950357389318963242) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 882786896194338836) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 1597498) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 8265069178910537269288) (lf 31339638464533) (lf 31339638464533)) (node (lf 761883) (lf 87970057420808) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 7010528450110397169700) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399830) (lf 1116971880478621712) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548349) (lf 9150512902146787754038) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 738667307924226060) (lf 1925315) (lf 1925315)) (node (lf 3440955) (lf 7231970447087142141994) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014209030) (lf 3219847) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 9150512885654113337368) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 116008006582286) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8707709957593427836942) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 878296495940796446) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228259879) (lf 8264952079822667284510) (lf 4228259879) (lf 4228259879)) (node (lf 9003002018649834406084) (lf 122607492284464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131065) (lf 846768000148668454) (lf 8121131065) (lf 8121131065))) (node (node (lf 10671562903) (lf 14228676692) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460757) (lf 9150404810258172526636) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 6936741458422261956616) (lf 2056403) (lf 2056403)) (node (lf 3473689) (lf 846766893926121508) (lf 3473689) (lf 3473689))) (node (node (lf 123705863954577) (lf 9150593946049359642640) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216705567) (lf 17046683706) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443580645) (lf 7231889365801174908940) (lf 16443580645) (lf 16443580645)) (node (lf 3408201) (lf 127550328602672) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 1044938474622779440) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 711652306021744664) (lf 15100813457) (lf 15100813457)) (node (lf 12819292319) (lf 15033172040) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 9002776796880513089548) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 9150593950447406153752) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 122605076611086) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911055) (lf 8781713106670514438158) (lf 16040911055) (lf 16040911055))) (node (node (lf 927828394321764486) (lf 89620801454110) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449485327) (lf 819741998432305182) (lf 7449485327) (lf 7449485327)) (node (lf 729159) (lf 122608297689136) (lf 729159) (lf 729159)) (node (lf 136905775554793) (lf 801734202898137130) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10671546503) (lf 16643981379) (lf 10671546503) (lf 10671546503)) (node (lf 1098977826827436180) (lf 1008900880974020652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956932425629850) (lf 855758700152225800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 7231970443788607258660) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1044939574134423608) (lf 1089541)) (node (lf 99517413531813) (lf 86871619387416) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 8560136003903971360780) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 918841536031588368) (lf 9597722763) (lf 9597722763)) (node (lf 128654337392778) (lf 918828887084204060) (lf 128654337392778) (lf 128654337392778)) (node (lf 1695823) (lf 122606687879206) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 6272640663966070390804) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605734408) (lf 107213926907948) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 32439284441139) (lf 116558836432926) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023647) (lf 1044957721713770556) (lf 2023647) (lf 2023647)) (node (lf 8523735103) (lf 127554087092272) (lf 8523735103) (lf 8523735103))) (node (node (lf 88520954929289) (lf 1116971880478375952) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322663) (lf 139649520484396) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843423) (lf 1062924286098538504) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 7010564480006927826982) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 8264916047727113371672) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 116007604191240) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 87970460139534) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 10939990040) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477755949) (lf 589852) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535523156041) (lf 950352991003951142) (lf 44535523156041) (lf 44535523156041)) (node (lf 134705544077493) (lf 9002812830075578630164) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46730922074131) (lf 1008906383028650038) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339638579237) (lf 918826688061177896) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120901657) (lf 6272532570977943535624) (lf 8120901657) (lf 8120901657)) (node (lf 3227907) (lf 107762877595716) (lf 3227907) (lf 3227907))) (node (node (lf 10671579275) (lf 6715389541134645952528) (lf 10671579275) (lf 10671579275)) (node (lf 11511025036863824265240) (lf 123157382692916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 942187) (lf 765699906978791436) (lf 942187) (lf 942187)) (node (lf 3408183) (lf 855777391849898026) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 1008889885857628184) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 1004410478438940684) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13429720636300764741676) (lf 1071934784022118414) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 112161125400604) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 9371702681051725103134) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728659) (lf 950363986388828202) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 90170691289124) (lf 16712130743) (lf 16712130743))) (node (node (lf 810731505810817156) (lf 1597512) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325524299797) (lf 123156577386536) (lf 64325524299797) (lf 64325524299797)) (node (lf 614427) (lf 6272631650169745866760) (lf 614427) (lf 614427)) (node (lf 3408145) (lf 90163711967268) (lf 3408145) (lf 3408145))) (node (node (lf 105014166282391) (lf 1116971880478736400) (lf 105014166282391) (lf 105014166282391)) (node (lf 11658617006051033448476) (lf 136351656640566) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7315726437) (lf 8560027917512914272268) (lf 7315726437) (lf 7315726437)) (node (lf 3277117) (lf 9002857878166480322602) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 107757508788272) (lf 1335429)) (node (lf 352291) (lf 819738698689249304) (lf 352291) (lf 352291)) (node (lf 139650796011678) (lf 113263388508236) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892455) (lf 855760899175481356) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 3211649) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 819741997224149020) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 1099000914155307022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983758) (lf 87970862792724) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854093) (lf 954870333990141982) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228210703) (lf 954849988058759198) (lf 4228210703) (lf 4228210703)) (node (lf 974919) (lf 127558314950704) (lf 974919) (lf 974919)) (node (lf 136905708437720) (lf 882798996190953514) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1253401) (lf 5829855753602429288464) (lf 1253401) (lf 1253401)) (node (lf 65424767508531) (lf 8265060173910305767468) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510321693) (lf 846751500763332616) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 9002857874867945439268) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 1098986069003108408) (lf 4630585349)) (node (lf 125906229469349) (lf 756688304174596120) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734143692805) (lf 139653010145376) (lf 46734143692805) (lf 46734143692805)) (node (lf 13282128667113555558440) (lf 7231979437793722482700) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403045515) (lf 734173610880778264) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131661) (lf 1144008871808172060) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465414) (lf 14966587448) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 6567806583544469602324) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 13087637548) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031319406406334308386) (lf 139648580960286) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2023575) (lf 1062977070374420584) (lf 2023575) (lf 2023575)) (node (lf 140204578824383) (lf 97867272749106) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 119307817394313) (lf 6715326490739862650896) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 9371765743541136310324) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 639588116121894924) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 1044926379994841126) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981128999074) (lf 810731500642664472) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1035941177349128326) (lf 1071979315988381704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 747675607227482126) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 92369915805724) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403915789) (lf 13825064988) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523123217) (lf 950362886608748582) (lf 44535523123217) (lf 44535523123217)) (node (lf 9150688575524852891828) (lf 1044916484390191124) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801155093) (lf 1144021519950659638) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299827) (lf 11274879016) (lf 64325524299827) (lf 64325524299827)) (node (lf 16711950553) (lf 6936615357632695353352) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 747687701855387684) (lf 3318163) (lf 3318163))) (node (node (lf 10478164980977407000588) (lf 94567664025616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11511308765289616048152) (lf 1008906378532044854) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1990885) (lf 846764700271607820) (lf 1990885) (lf 1990885)) (node (lf 3211577) (lf 1062942977795948586) (lf 3211577) (lf 3211577)))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 1008889885857742872) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214667) (lf 1099000914021089292) (lf 5302214667) (lf 5302214667)) (node (lf 15906726061) (lf 846754799298215950) (lf 15906726061) (lf 15906726061))) (node (node (lf 43432789811215) (lf 116561319460892) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062952877763674252) (lf 9150359766565317345310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762089264516544363790356) (lf 122606955659306) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783927) (lf 1044925284241702948) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087250813060) (lf 13691805772) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996995733) (lf 810742494819418156) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810643) (lf 6272640657369000624136) (lf 1810643) (lf 1810643)) (node (lf 3195157) (lf 1044925280483147812) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140627843104918) (lf 9150503874056812068880) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685050028) (lf 139646433034298) (lf 12685050028) (lf 12685050028)) (node (lf 7852630117) (lf 747674507178983436) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 9002866885365735079978) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1071954575231483954) (lf 1335431)) (node (lf 1400995) (lf 10200776728) (lf 1400995) (lf 1400995)) (node (lf 12752224416) (lf 9372062994310682837068) (lf 12752224416) (lf 12752224416)) (node (lf 16040927463) (lf 1062926485121531916) (lf 16040927463) (lf 16040927463))) (node (node (lf 756688309946753158) (lf 107212047613968) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3959791659) (lf 810740295393411100) (lf 3959791659) (lf 3959791659)) (node (lf 130305886822541) (lf 122605479002132) (lf 130305886822541) (lf 130305886822541)) (node (lf 15973843176) (lf 6272631656766815633428) (lf 15973843176) (lf 15973843176))) (node (node (lf 44533509398543) (lf 1144021518340046878) (lf 44533509398543) (lf 44533509398543)) (node (lf 11142112670088564097038) (lf 1144001175226892318) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 1777875) (lf 122607492333618) (lf 1777875) (lf 1777875)) (node (lf 2056315) (lf 1071950180540858410) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846101) (lf 7526956208386795044880) (lf 48932092846101) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 7822347323339725979692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 1098953083654176776) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 6936741474914936373286) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 8560172059089269456956) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 8264898033328603856920) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 1004380791356112904) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016103) (lf 9003074034455920082956) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 1008906378532012060) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 1004393987374891044) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724904574675183108148) (lf 801722100888240148) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87970662170760) (lf 12080930868) (lf 87970662170760) (lf 87970662170760)) (node (lf 133602945163411) (lf 8264952085320225423400) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973385289) (lf 720652915320127496) (lf 5973385289) (lf 5973385289)) (node (lf 1148555359906676926) (lf 104464342564920) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 972861642219094152) (lf 756683906128085008) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279136309) (lf 7822338320538517733428) (lf 66524279136309) (lf 66524279136309)) (node (lf 1013431976714764448) (lf 6051198665889813790732) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260721) (lf 8707709970787567370278) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79187223900077411688054791) (lf 3178861) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 9150395792063801491480) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 1004392886252634124) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 8781397854696597929998) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552868493) (lf 98966985670684) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 16643981340) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395921) (lf 1071979318001647654) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523817079) (lf 8560136008302017871892) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840616371454885892) (lf 116561319460922) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538930286629) (lf 9150503887250951602216) (lf 33538930286629) (lf 33538930286629)) (node (lf 761939) (lf 7010429355525432049672) (lf 761939) (lf 761939)) (node (lf 3522823) (lf 765702099828031524) (lf 3522823) (lf 3522823))) (node (node (lf 10478164998020038557708) (lf 98965710602256) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 94905178124558541550665754) (lf 1144014369366540342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 1071944681640542220) (lf 1990887) (lf 1990887)) (node (lf 3326265) (lf 855777391849963562) (lf 3326265) (lf 3326265)))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 9150503878454858579992) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 1004393985898496014) (lf 15772278987) (lf 15772278987)) (node (lf 15906480301) (lf 7231970431693979353102) (lf 15906480301) (lf 15906480301))) (node (node (lf 113809185431691) (lf 139651063988252) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228259883) (lf 810734798238023710) (lf 4228259883) (lf 4228259883)) (node (lf 134704738771093) (lf 1071979318270083114) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147449) (lf 91270202916902) (lf 8121147449) (lf 8121147449))) (node (node (lf 2080563207) (lf 14227767331) (lf 2080563207) (lf 2080563207)) (node (lf 134702322573461) (lf 7527091331768779194412) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 747672310303211528) (lf 1827019) (lf 1827019)) (node (lf 3375385) (lf 801730897383931940) (lf 3375385) (lf 3375385))) (node (node (lf 88521357598865) (lf 9150512881256066826256) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823216705591) (lf 1117015860944044090) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852564517) (lf 765688906225369100) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 103358120001584) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597579) (lf 3490133) (lf 1044938474622779448) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 711652308840333336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1597507) (lf 136353267253326) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 855760899175546892) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812045835) (lf 878296495001272336) (lf 1812045835) (lf 1812045835)) (node (lf 94569476931722) (lf 11274616860) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062962225558880396) (lf 1004406080929234964) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1990771) (lf 6936714443421567451156) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398537) (lf 1008913530189774888) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288702993) (lf 9150503881753393463326) (lf 3288702993) (lf 3288702993)) (node (lf 1777815) (lf 122608297689144) (lf 1777815) (lf 1777815)) (node (lf 17114816747) (lf 103364830920752) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330573028832560988168) (lf 756683904920027152) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642841239) (lf 9150539918246993887276) (lf 105015642841239) (lf 105015642841239)) (node (lf 794719) (lf 8781496930589865377800) (lf 794719) (lf 794719)) (node (lf 3260709) (lf 1044926379994775590) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 9003074060844199149628) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 774702702684110872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954875284410613892) (lf 1004396184519131144) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638241449) (lf 9002677718788222386190) (lf 15638241449) (lf 15638241449))) (node (node (lf 24740957921293) (lf 918841536568459288) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350181) (lf 136347495383068) (lf 33538393350181) (lf 33538393350181)) (node (lf 999912930287337614) (lf 122606552809508) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 134706483601589) (lf 1062930883168043028) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10403094675) (lf 107214598111286) (lf 10403094675) (lf 10403094675)) (node (lf 1089970077883973778) (lf 918826688061063208) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8120967257) (lf 630578719991365640) (lf 8120967257) (lf 8120967257)) (node (lf 25770836088) (lf 1044938478381236284) (lf 25770836088) (lf 25770836088))) (node (node (lf 2080612379) (lf 8264898028930557345808) (lf 2080612379) (lf 2080612379)) (node (lf 31339638497305) (lf 113261777895476) (lf 31339638497305) (lf 31339638497305)) (node (lf 843877) (lf 666609716033650700) (lf 843877) (lf 843877)) (node (lf 3227955) (lf 8781713119864653971494) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 100065759117336) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 122604942131212) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 8781415869095107444750) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046280383705464964) (lf 10939219996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 756691603649003550) (lf 130303739125901) (lf 130303739125901)) (node (lf 696403) (lf 1004400584847409194) (lf 696403) (lf 696403)) (node (lf 7986798647) (lf 9002893894868871446548) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516071190661) (lf 112163272884296) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 9150512894450206359592) (lf 64325255864357) (lf 64325255864357)) (node (lf 680011) (lf 87970057486344) (lf 680011) (lf 680011)) (node (lf 3178765) (lf 765702101975515172) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777399822) (lf 9664151568) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 33539064504365) (lf 113261912113206) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990851) (lf 6936714439023520940044) (lf 1990851) (lf 1990851)) (node (lf 3473723) (lf 846770193803214890) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605869320014209028) (lf 3416479) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 113259898847256) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921925) (lf 122605076348942) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735119) (lf 8781496933888400261134) (lf 8523735119) (lf 8523735119))) (node (node (lf 711647915559436422) (lf 878300893987373086) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288653839) (lf 9150395795362336374814) (lf 3288653839) (lf 3288653839)) (node (lf 8117540287063797563540) (lf 14160429104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306077753) (lf 855775199403425830) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893319) (lf 15033720928) (lf 10268893319) (lf 10268893319)) (node (lf 134702322458773) (lf 100067101294636) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 7010528434717234380808) (lf 1728667) (lf 1728667)) (node (lf 3522841) (lf 90165322645540) (lf 3522841) (lf 3522841))) (node (node (lf 15100813471) (lf 123154966773776) (lf 15100813471) (lf 15100813471)) (node (lf 4228309023) (lf 13690830920) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 765688907835981836) (lf 15638241477) (lf 15638241477)) (node (lf 3424585) (lf 129749620293680) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p34880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x368e1548d8b0426368c6cd82c5055a0b1c69f8d811b4e02ac84b4da38552362c8568d59215600c401c8d3f1b4642e46d382b1217942e624b90b8a1570aa46c590ab1b4e0b241588d3f217b3604055875ea17721ac85bc87310b542ae15490ad1ab208d410990ab1a7e011c11f837b06da36ac6c68d93216e42e423e84971b4617d43a590b4a173011c07180ab014e360485c8d5090d321a443e884ca1730be46c550b789d213ac6d184458846125c22250b5884217d42758434a15b084c0258379047d42ae1548d8b055e360432a821305411dfe43d87ba8eab1d543bf486f8ee621ba854c4230889427e0348530a12b1bf4359486d8fea1fbe431886c8e9704ec35082110fde1fd43a1874b0f761dc443683310d6a0ef40aa50898426011c1708236a107018c128485790fa1eca3a7c74f1b16084c8418d7710ae0944009806320b235441838da8a107362c109830105fe217e6d48d510162416242bcd8b0426175431082a71b5202c41838d508ec7093412780130baa0a9a3afc213053d1d3e6c08d8b20f20be43a780631aa11d3e6c08d8b042641e417d82510c4236a211ac213068642243af885721060aa411a823d001a1d8c6d5874f211e0b6c1718d8d1b020f446cd47638686215c1098235047a012c6ac800d21060d541b38d8d1b360ce416b90b0846b420c3058dab046a34fc17090aa846b420c15488570c0e1d8c6d3860b1b56217c11a85e50b960d0c8528da30842084c01a84890cce216c3a487f3086a41e427484eb04a2356400a816ca107215c1a18d8b042608e411b8607008e369c84a909e90af0d0c10990831b2642dc6c690871b560d8442b50839b2642a46c690830686084c8568dab06c235640a090b1067142b684190a91b1a0d0c10986a721620cea854d08921061d7c6c083d11b360b8c83c90a7850a1a72841c2d71b36420c85c8d8c90c31d4c4305083a14e050484150a78686084c85647a590f61e92844c3430426083c1088d811b1a364c84482d71b360d641ad8d591b5605048475089842236341a182132112215e6ac804b028242d23b1c74f213e1d8c6d5475f8686362c10988570ebe0aa411c82370c0e011c6d39095859234fa3afc34310ae084c3af8607047208f4171804b1b36420e8538d588ebf0d0c42b90a51b4610841098da70e9e36ac2f7885f213e1d8c6c09083047a009c023804b1a7e356405084890ebe425414d508390ae1d3c6d5909f0ec6360442f8da70bde0d0c8528da30426173c8418d3f05c2366c1a783671b1a35648589044a1070284244908305354296109804f0c1a08f284fc74f1b560d0c1098237009642946ac485f8e9e36ac6d383430426191c3258d810ec608dc00582a28ec70b5c855474f9b4e0d0c109860b047208f40138047009e012c69f8da31ab21d3c325909e8e9f369c2f884890842199c42d885f0e921d3c3f98763086a054406580a1213f42a46c04857a13e363442b82a91b2642de1a1821306920d2c6ac90b71b55215e84f8d8d0686084c85c8d8120f20a146c98da5068a0d241a58d9b1ab236ac025860b047e0b841718d3f1b4e02842f3864b05361eac3a188570cce11f424490731b4542e66c9834304260d141a4834b1b3635646d582d7216f012c305823ea15f13dc2988065884a019425d861f089d427e1a18213213e35640258141215e42d611f85cf067d42ae8558d9aa16719443298586a16336048588d8aa15f42bc6c0909f1ab205041a18d8b04260ce4858d07905ee0e746d050afa13e35640a0834304260b5c6cd90ada11e36ac855c35b1b25427e84f8d81211242a616b8d9b214f0d646c9508984260d0c84450a586c2364a851c2130c161a9c11f800d0679427e84f8d9305520a541ac8d9b05c20b8c69f8da70142192c14d87ab0e86215c83c82851b4a179c850c66708fa122484d8da2a13f364c1b08dab0686421e1099086a13b04ec196509b8846013c3068440a133108c027860d0885425e32a82a48ee71d3c3b9509590f61eaa3dec87d0f79129600982a2893f12942b8849e88eb11d4250509390721d8a848c8730fe5423e353833ea11b084c027860d0475422e3808d928f3b21cc3ce50899b260d241b08d8d1b56421e30586a7067e003411f475f8ebe1fbc06581510869421632d82a2a107199c3d5887b10ad40be2cb85490b6d365e3b28d8791061e32083c5150f2221e44134105820a004c0834d7f8d4e0dd43674d759b2e1174380902e9adf35d46b78d7b05fa35fa6bacd871aea0bdc6b84d8786120bd46c350818d4e17f43644d978e021bec6cb507f81621954153507d8c42193c347507b8b4e1ccc2c084bc9003219440050799aee362c17a8d80a0c3169c2a785b89a17169c8304d099a1634242985077838e009283ac345078d41ce21184fb0c121112838c6590cae161a837c0f1144541b641e863590fe2062319c6350b7e18ca835c59309de073c834c81b10f21e12833c58f039e16c4832c78310fe20f2831c46b09191cb62d585310e5a161a830c473097d417e2d385990b694176239849aa0b71aac19f50598cb60a9a82bc19f20ab1e344418776a0a7154c0dc50518f2a211444541bb83820f841eb41b18376147c0d8504f8c961992826c183038a07d2825c327072d41260bc81dca08f02a40568586a08b050419e504384160882820c04501b9) (ReplayFast.packedGroup 6 0x53485c4ebd9d7a38540e59006a2c711242325161901a1d92897c595225d42ae2c990aaa2bf154c387515d84260e0a8adc15121554566371870ea2af05440e8514d870645341c251558f221f241cc474d800e20e43a6515382e606728a8c06d033d41262d284032091453e26f814309e14536025823aa29716941ff90488ecf1e0c3b3481f908a207a3b5c7ed0ed545263bb880d9106203284bc03d01b5068610b9096833306842858198a28f100489c51458ad2156c0e8514389be14e40a886b10b2613c28a0c6290a8601c422484cf08c944fe28f852f0e1d1c2e37286370e153e867c98e4d06223e82886c53b221944f67db84871be144ee0be85ad03ee07b40dc81b501ea0564892513984860e623d8c8650f6144de0a681d0a26b1afc2f1450189c21402899d0e5033905960b283850d7e1b1c2f1416582ca0574012513183820f840a581d0a25f03040e7512d8f02074a1d5c1510b261ac485543a9875214bc1d5512b830244a62a681b48b73169c2dc50cb8aea15b486551278b4e16ea43ac63510e9449604380810049448e0e19121872e447e1eb911d8f8e446e43f87daa233137c21584ec8f8b220c3e25117864e40522dcc5510b71208e44188230a29445637486ed0bc5444e1928396a2232224408c8651021443e037819ea21b05340ce504b8db20edc825510b864e06ea280c1630a014426373870ea20f14440cd510580de066a881c6010471440629e84d90b611d3e270874e8f2f1fb43cb50ff8f220e5c3e4c8790f9143f641f877b90f21dea87dc6e50dc2178a435c87310d543462d5840b03de161439a50cf8b3e070c2d8883b110605cc1fc90ce8f1b43443c650f98a82167c0e1809903b943de38f871d0bc543d6272871d0d5943ce2cf84d30b6143c6188900aa1df13842cd8500a1db138428050eb8176074a27ec4e109f9210e4228842a1d3050419c50e783a243963c18778a1c706fc0b98dab03b9026682a819c812f025c0048098a10b18f484250e18d7a1b0c2f150df829a42ae26f90aaa1bb1c4c2fe86d0a1b7102c20b50d98d02435e34285e2a1ab154c0da50d3876a0e5a868c8831075433e3c681dca19b16b420390cb831207ba864c55320f5431e0e380f503d942e629d84df217122064418880a18b04340e750c3833e0d640cd4d37818201bc69b48199032430643f87fca117154c845481b90f2206a85fc371075942f643f8884a17313c40ce90b1903221fc3bc50af903221fc3c750ab89e2428640d88790f0a0742845c1f902fa06d2842c6e30b5618dc2f1871f0d021cca83dc181036941e627086c120e2178a3cac8450f2941ce83281d08f0721fc3c1502f83021bbc1d64dab83a236a63c688830f01369e2d3902e9b4b1b8c6d1c6c51b43152c3874d938a8216c26c6c1c703dd088601d82209ab302ac8424c498c4a188c2984c478dde1cd25c0c04501c52dbe05580da90bf182427d86d2854b085c05582dd05490cbe197907910be35441978d771b1608640589059060236a242fc32f1aee0bfc6c5432f9b16217c6d0839d065d249e32a80ab05be0a9242fcd8b10be0bdc6c0485790ae1e6a42fcd8b04320c14181885e90e3187485e47f78e0218b2072c0b50b0d0386070800b01c91f9e0b4818f079d1f8e2a981b6894b188432d84a504a91efe354870e8ea708643a947bb8c121b2a3d6c0ff00c214c23d5c51b0a3a41ea3afc8630fcd1d4e0a08377211d1d3e2cb8500886b108424484348e9320e43fb449981c6124424c85868e8b10842758432865f08641978013003609542eb8340865f08643a28255002a018c1a08d510bb60be419747458baa18841538da905f636023a1c20b0bee0d9410f45c78c9219921f3c09d021e031a197c2a71b010a6e02684fb02d90a6633785e2846b013483940a1924e1d3c85c82851b4a364c3af8d811b46095c11a8b81071642c46c680a107a20a646cd82e305c2369c69f85e705360f243e7874510b2428214dc74f21720a148458da481431d7c5c090b11b1a42e46c08d8b05ee36841d383a507160be46a882fb1b521d3c493822704560a146d28d93041e368c12b8235188e312405085c70c960cbc6d387bb05c60b943a18d9b1a7e1f343f183c907ce1bd437f81cb1b56356485786d281431d7c5c090b11b1a0e2c3a78927044e08ac85c82851b4a364c6c0820f1b46095c11a875305ca34fc050829b0f561eb43a187490f9a1efc1e4832f0dea1bfc34f86cb1b551d4e3a790a721711c563a988708e1b1c3428e8714924f1d7c6c08d8b218a249c8558d9a924f42e44938b6f21823682427c873109d2e0685c875f1b02362c10990be96df1d7c6c082f71b15249e5b78d8b0ebe36046c683d105ee36843a790b9050a1d7c6c08d8b04260bec17c8da91aa218840318255074e1a746d18927217218843a7822f050a36946c982130c9e178c3808b810d7a1c325b7c75f1b02368c11a90c31b1a0f445b750c39b161d7c6c090c3218b0bdc6d050c3a17243063af8d811b16084c1ce90bf85f60be46d48d510c4242f60318254a1731d7c83c50ab8822358a3afd0ab1b16084c3af80b11aa20c1c6d4865b05411d7e3af90ab8e9e0b6c85c80b12156429c6bb50b985b6084c82c8698a157362c17f8d5083d707ac07f4da39b16368c3038da7056236042e682a904260b2469f80ab0545)) (q (ReplayFast.packedGroup 6 0x2340d852338dc61cca238c08d0371001e2388006a46319042f1522f8c1a42a2916c4d70b6142061c09081071148ae29781b8a45305f40dc5225a44a13c2913c4ef244b18d4911c83d0b61488628884b0a43f0fd40e191aca43b159c0ed521b80ba0a3290cc783039d485e87e915a898b14ac262521582ea0ef48865213881a07ba908c3fd22f9483e35784f0a41b05cc077819b24171dec8ef52098a5e07ba903c6430e19481622480ef240a477a8d7d1af09e148163ff8464a4071ffc231510788ce11942759106a403039c0fa519ba33606628ffc17323fb03bc43b51fb812247e600a8166a3ef1b1438751f5910e05d43ab51f38e6a1ccc1f8867d03c212cc8f8c8110f25453e357914ea3df010c01e849ea3db126c0248442a3d7029c02480daa3d31bac19a86ac8a2b1454400846488ef11dc34184bca3cf00fc04851e58036059a8f1c5d70d9147862338819903213b28efc791101e21da8eec429093d476e83884b908f5476622384b4a3af05d41de819ea3ab112425851d381420a4a8e8c043087d473e3018710a39b029c071487b831621ea8e5c54f0b6947260b981bf03b5471e1bd8292a38b4444257448b885613bc245880b103946162c8842b230a13ba8e1c183004947063d1882f0c5946fe3048440a19f18d43ff877b09e2066c3578511219d46f635983c90e2a1f5a369c47309791b3636985cf0d9946ee2a785bca373410c42bc857064546de2b384b0a36b206423151b38c42095286fc79d208520b62ca814d221a10ac86f474d8e9a20b28d8c6ef0e6946be858819aa34702ac071519d8b2e15242da519b8dfa13c28cac04f0c1a08fa8c7c46b095d45ae1b98285075d456e2c791aaa28f14ac3895101809a1102871c6c50e19437e85884eea19f468c232509d8cc61a5283cc5ff087941ae1dc919aa0cf00fc02184fe9107062c43fc05f0a6121f621b84fc90f7061401248798d7641e243bc5a1233921ce2a6918e90cb154c8c348638b26456a42cc5a521c521562c990de8e970d2c3a5484b89be41aa424c59f20cd211629b916a90731b748a348378a82433a1b3c367232920d62cf9100844317e41104763842e1d8a419c5e70b8d10d62f88434894b085c25247ed842242720efc5a503bd0cc61088330865b08441964431884210c2219c4210865087e105821e844b082c11244b18b4212c2278c4df09e113b626f84ec83c716940f141db8b4a076a0f0c5a503c11ca62d18728896f168425b44b58b4212d2257c5a1095d12ce2d084b28447082c111421d8416087202bc7ed00ad20a642288288ea321143a84789908a1e22122c87304891f4643987d08fe321f43f847e590fa1f923b7c87d0edd1e6e43e879a906321f442c480b90ca202a3d7c8650f5d1da643287688eaf21e43ab47a990f21ea2413c87910ed209643f8824901321fc40447c190fe1f023f5c883104d1f6644187d888e31fac238482f8fd621523fcc7eb0ff1205641c88148eb720e43ad47d390c61f4a3b8c8630ee1172643d88490b9120b642585c88ad720dc2b5482b906615aa414c8350ad5209e417856a904b20c42b5451590521452402c82d0a291d5e41385148ea320ac28a4747904a1452238c80508e1015e3ab8056800f1d4400342458e8e001a106c20d048946b60bc81dd8b4a07728d5c5410b63167c2d851a98aa645ca6c6c5ad1b19469e1039126a1d3086487450b5807242d2438c21510e1420e10a90829ab3085c6ac507f842e41fa6bfc60b1afd423e10c908ea10f0dd484350a386ea428a82dc21920b5416610b9058847f084c11f423d842608f221ec4230879110e21184428d5b13943564239842608e211dc213047508de109823684a708541294255842a095214fc217053d16de2d385b684a30854128424f842a093a126c21504991416270850489ff138427f450389c2140a23dc42708f510fe211843e8883108c22044bf8b5212fa2dec5a70b79113e212844e854f085c15342a1842e0a82151c217054513062d484c0897b16a425e44c38b52130a262c5a909891cee2d5873a8e6716ac39947378b561cda19fc219067d0d0610c8340867b086419e433984320ce219dc2190675411610c9044a34b060482941f38b5a07ca0f6c5ad03d907be2d681ee83e316b40f847358b561cd239cc5ab0e7143d637490f4924f085c493504d8b5a41328b5c4d522d5468e313870ca3431c7c38e8685210a438438641f58b5a07d28cfc3f122f946760ed85670961466e0ba8d938a82167c0cf90fd1b25466623984a0a1f305cc87c519782ea0e628cac36106d23df28c9c6bb2109464688d878ea31f06d40dc815b2249431e2d690c6a31b06241d650b78dc61c4a3f9c667216e1fca8c5c6af0e194306224906308c643044045189830206da8c3c6e30e1e1c4c35e9084a30b2064230487590ea1c1207ac0f501f200928c1d0e7033146062398599093545fe0b1912aa2fb16940b981dca2f713348b151038426440a8bcc07320ad45de0a181b48fff21e43ff478b8fda1e2a8bac6270d352e3e2638b8ea17b1e143bd81988fb742f43ed51738dce1c4a8b8c71907ee442a8b7c0c11ba516ee2d381fd0b7545b619082431ded45ae31480710856119a623c5ad081a311a8b4c80d0ff513be26f84eea2cf03040e950b98296164c35890b88b6b169c2da51658b26) (ReplayFast.packedGroup 6 0x112423591c50e5103d697980f525e607cc0f8818720ed4c0e88a8738a547011c9515301814e040a90bd21722194bfe34484730d3612f431c863f0a564a026c9c4d91b254bf63448bbea5f718bc97cc82f0f454bde1ff92e281f7113407d84bea5eb17f434e52f3838a060c0f752f1a4d610c2977c3f502f24b1c0e187cb0f2a078a976c5350b1e1e3c6c387830c6a20ec0e784ef090a16c23e1d14302a20f8419387c2a5d7297c1938a68a5d31d6c42950df864617cc86f87b4a267052c2c7913322614b9e96392cb243d4b962c08736a387061c8e152e3829a14ec0df8098a5c30c9c1fa911f258d29b629c854314d94b7e0ba8173151d4b7690485b725b7147428f90d0a41315d42b9840b24124b662058734a5af0f845e852d58a3a1cd2969c599224d14562d084490a2921d629c887509e14b460df917ca59f151c03791d6a58f05e496352cd88f6161a965c7950f954b2607992a7a54e078a963c3f5209502660bc809923592a062248a808f871f0c1b552c58f3a1d82961c6d90dae2fa2960cbfd0e7a2fe295dd2bb25864b047e282cb1be54b0e15582c1057e37e2960c2b3056a383295dd2bb1ed2377415c8f56a5774aec6ed82c51eb54afe15582c3057e3f8a95ec2b3056e402295dc2af055a377a95cc13d03194ade8068e1b05723f4a95ac04b2567182c11f4b05880a0fec5824b1787fe0fcc2008b168c3714fc30d520d82e602648be50a9809a42a26c9c06f1b252a06037920c8c3714e42a38a808c33186c30c8530a563162c2784a6f8a6a14ec29b8a6e984b2a0c2a08c24891f202424752afa0fa1a6a951c60705ca08fa94bc2f51df1483e2d685ab081d467e21584ee9d0703b47414af381de2bca40fca050e7a27fa3e1c81f0f8544763588a84a15f05d46a0c32707ee1b748b8911d072d2bce6d68d410232391205ec0bd174127261f7841491fb052c95140bd817a292a44ec78303a502f605e81ff040e227455648fb82e648443c886fd0ef6443244ec89d15e205cc0df853b029a273c202917d0f221dec0cd806f171522764e4919f174a2dcc357889d15e623ec47e90ae913b227c44e519f95e227244e7889f174e1bbc2048b830e721a2408280ed07f21bf473849c9a33e2e942a789c9174d467e8cf8af0a343361c90f8b82a33f2dfc0b992150eee361c94189cea19f07445cec7890fc12ba63c6929082df0f14036819882d705bc006816a948f135c06088488e7f0ef457440bd955a02f45258a4717464a5c5d1814d0b262e2c86789cf03f62bc45ce81bf02e6467c1f886af03ba1c343c886430e7d433e037883509b2433a5cec14d0b262bc40df8173233e105435783dd0e1a074432187850e7f2cc43bd8073033502f605e8a4a88a31b8c39a91a10e7102f65238aad0b26053405e8ba3125a24bc5d3859f0dde102439a8739170615cc38b85810e3a1a2486c81c1173611442d884cd171511462c984df107620f43f587830c6a11ac0e784ef172602ec2148673094502f6556814d148e164c26f80bd17462e945bf859f0db248540ba87770ef21dec4118635107e13bc2d88451171502f65d18aad148e1bd40a68593173a0824496892f0e7e2e9c4e788910dc6102c8488b830e721cd40e0867d0d0a1a2487b8b9b0bca13440789291109220ec41e80c1017a203431a84b509de112421851af8c3a09525cec10b03f62e74578814d0b262dfc5c1921f0f1e1e446c386350ef620ec277819b0b6211645c5519f837e05342c984f110aa205c1ee8d8721bb467c20a50c580160242857c6ef08121cd438e854f21b92dce2a79108913f05cc0df853b029a164c8d784f1102e20846c3878b218a076a44ec9cd02e606fc29d814d0b26153c373870f0e261abc2fe91af09e2205c4108d870f1645f40ed8ba7039e0fc408687350e72227444f9286891714dc2454aeb83ba42bc27849c98a7605342c986e31392483c38749c9902e361c4e48af1243e2dfa4e4caeb16e627240b99282a55b011c06d52ab8cb60a8a954c3dd08294a9e8f884b4a54b15c42da50c38336430c0cf834907ad433e41e90cf107d4a8e1da819ca2a30f148a852a18f8a1dda94fd0d90e654a762138586a5334a645d1529b8c161b2294ccba7252f1cf45d2529587e21052949c4cd106d4a462c585b0a51f1a2425e528d8b1620d2945cd87107620d286ec6ef251243748ac52898dce456420487130e6a1ce436192878c2e43da942c7350e724564389871f0e3a185c2fe85e2a5070ffc07681e0a50343dc399527f838649f61fc81dea4f7011c11f52799b0e484293bc60324eb193c2f1468d8dde1a34937521d81de4874259527381de0482938c0ef03b549be20490f70e6948460e19210973b05d40b989c703f62ba2523ca47148a15045ce4a478a7614d4523526d80da41aa935c7f90f451a2e346868b0bc549a63028440a4cf1b641db8704a4cb10ac0a8884aa4c7154482f5049837e4122930c1bf03b9497e2278530a4bb1fac403525b8f02361c4069221a442076a92cc6090879495e0bf8092a4ab029c06d5253830206e2928d0c710e5493e0df81d0a49b1a24399524b88d61faa924c049087d491e29781b4a48b160c25052438c12110a920c449231d48fe2a9923d8c861c4a91dc4430c0a128291cc06304a947f622491fca3a7115c313845d23a548de3c685b0a46b))) (q (q (ReplayFast.packedGroup 6 0x2b762878add16820fb465d8cbd05d61a4417d8cc49683143c56e8cbb18ae16a42d68b41169204145a54b498a52146410081b9197a04a45a44b4b997a2d2617c8c74968332942d385ad168208245a3c12f05252d0666185a90b4e16b4652820901ae04bc6608c3908be2d2c5a38b4895bb143c62b8cbd168226ec6628add060232da5a9c30718e92d0616f8b410d2e2b8e2d485ab15c52d062d485ad167e31d4082812b19492cfe65b82ff19792b8e32d8cde95bb4e0c63a8cbd13760c1c66249bb8b5216ac32d86170d1d143e1139399044e143c16c89bb042616a439e8b6112462dac33f91f70cb631b24ddc5ad0b4e2b8c2d48b5d0b562da433f80f318da31444dbc0b120b126ae0828c508a1f143c4d58c5d18aa169c2d689b7041204b462f82f918a126de1138c550a1e0fb41008c690b520bbc4db86771376134426b8b52937716a42d38b5d09962d524dbc677137526ae1f6850f18ba089c63289ab06e631841e88b449357318c61a85290a324e34629450f98aa089c2d382e11356143c68289b715ba2d7c67e83d116852b762d685a715c616a45ae812f137e03bc63f80a7271d26de28782e11356315411385a90b5a32d44db8b5f025e2b949c989c2936f34142d48cfd07a22b745a089b701ae34342648b3e96bf3104294851916bd4e360db89bc996b143c62a85a90b5a31fc095810496bf0dcc68081b7192e26f60ca8a388e4b20ec948450f98aa4e342878725044e26f465a8b5f137616a42d68105190d26f62d489bd01ae04ac5a98c8709a62d2265ac0d713852d7e0958cb5190d2d1e2648b468e4b089c5af450fa71a26ac11393970e4a4e642878b5ea3ef149c28c8b5b96b61c4a5afc5a716cd2d6e387863721c1143e0e183fd03be361c41d8793102216a49cd86d70a1e2d7c5ad84d916912d6e2d485270a324a448fb8b5aa737070c1fe81df0f2e223438c82fb0e514d8e3629362a73316ac5b652918a6a4a42392c2271689143e28784d10e4a12d29cbc227272d4e569ca93978b5a2b929cac5a9272703bc5b04add8b5216b456e80ef16814e3617c89aa99bf188434749ab98aa089c639938d135630fc66f8c7b022608044e14cdf8b52149c29485ad0a3204ac053810100c6332467181b706e6337c1d79391871a2cf24d5c2270b5216b4097939101a226ac9c78c7a99df0bfc66449ab8b5216b467789ab01e626f2677c11719dd4e46097932918f633bc08b89baa71f016408049bb8b52169c4df89bd099226ea9c6c2270b52169c2d6820901ae33bc9c5cb6716c232d62648b5898e7336c16c8c5e98ab089c62a82d9195632b417d8cb5195a0be417a8c73194e4e263109082a70f00cc10e53838b5216b49c153858b5216b417b830319ee32349c1c0b100c604229bed37d1a4234041388cbea703154c389537f86b20d747c7537da6fa343c13a8cbca6fb09b413d8cc2872b1bec6874393872a144c1c9537b80d2018c25f46678066410a2e1d09b0882010c14945bf8b7e170c333537980f24dde3fc875ca15f0ed485753758a5e1ccc39a8621074a0952994c03d02524ca29b9c687089612f29b8c59b08e619cc9b7c43709354db62ff804308854d8e2a9816321de4d8c2815273899649ca8e7c5fb239d02be09f80af00494dae28385110b621e340ee53698312101c0fd81f2a6cf38347b482cf20114d9615082a701560bca9b1c6e703021c440db8d95808617fc2204d7985b2011c0714d6d9af23e047aa82671ad935e66ca825b04e635e26cacd9504ba3eba998c00f003a036a6b2d33104e2099413e8d64a6634cc413b825f1ae14cc69988d68a6c33dd41658e1a9ec33d847f08f8b0556401a7b0d361055a0afc7b053619ede0acc7e64de79bce3e2c71382c1200d379e9b08e15057e379a9b0c2cb058a3dba9afc38926bb05041a0533fa6ba4cfc6fc82b71bbd4cfe15e933ea6bb38a47c682b51fc54d6e9ad82b905963d8a9adce03056637a29acc00b003605a29abc009002a05a29aac25f04ca3da29a9c01f0022038a9a8c1a9011d4d3e020934d8c0e08ea4abc94512ae487c48752258a6a48929a5c7011c394d263808fd4a68f1dac423534583f207ba574c53515d14d0e1f08862a683030409342398c1608e299fc2cf1eb5227644e878e854b196c152533da46e076a7f5c2c91fd54cee3808fe8a44741940e951338f06488a7c8c29722653d967b28f9105623dd299cceff071a3cda99bc65b05414cc61358f4ca58f0ecc1218efaa2670c747ab501983864b1c1fa93309ef705d4763c54122653a6e80c8ec71ef60d8474d4ec786be0d747635019a0323b041b48f76a66b14e41d548758d6221d2999c60704714cc63e3911b07a548e62ca80c503a9075e3109238839b07342ae81d6a65f12cc996c5590b614cae39b87390dda43da2afc55f0ead4ca605380dca64f02ac06e53258096013c27f53238ba6003c2f081670d9643b2990c4cd22b5123e247883ca63f1e4c40887910b4a03bc22487570abe12c290cd2190f1d4c763c780c10b2a486298dc54703394c6630186caa62713f498990ec8d570cec35586a90e694c5e365860909fd4c5687684fd02824c4e0268166a623312412a530f81821354090530d8a5a061c25f847900494c2e26184c10a5a4c262c181f4a60f0be41838f16a60b0bfc78151c5808a012427f50778cfe) (ReplayFast.packedGroup 6 0x16ac2d385190e1e207c42e81cb15bb2b5c56d873d15a9217642e8ccd18c6098c0978c4290bb098413c8c59025e30ea419cc9b04c2324240fc5ab0b4e1fa640f8a008ebf34c413d8d228b8f188412743959a0a2b7411a82a9068631fc1378b691a261fa4687831119b631cc16d8d111066179c42d885d10d61d7c1f581cb192e0dcc1bf8cfd1a2a0e542e347e996d2344c11a826f15ba31fc5aa825705520d0c30e825100ba31041888c73013a00a40868c3707d6031c84987e8986f2da46898d01046a09bc2d485270b5614640e58c9706fe345438786fd186230d633f8c1e96d32b7463f8b55046a095c2d485ad15c6188466d824f082a0e7467e83d117e603cc58a4b638a4a313a5aacadd046a31fc6808ccb04d2343c18a830b1a2626ec66d4add846a16a42d680e7020a2a646658d0104ce2b725a9cca704c232ba59fc06304992b86096841c9533095c2d485ad153231fc08290830c3a343c680827f15bb31040968cac9533095c54c8add19121874128805d190209e461b4add84f6320254cc2570b5216b408290830c3a2a640968cb304f632ba54ccadd1532312a56ec27d04f2348254cc27b04fa310a3cdc2571a0e347c130827904f61e6c669485784de08d2287c61d0a1d09be9be8a9904de215c6804a99a6fa095c65e8cbf04c209e465b8525187109be12b825904da09bc66685251885215e12d827304ae4df4665852518811ede02e82508f37093c126861d00ba312a3a1c05d0499183e68d8d050c1e0984668460f84ae341468d827904f63114693852580ba0fa630e8250846b08d41f685250c1e0fa43a185a90b5a2d840798ae487d30fb420e823507da1494307879b138604b442b83e90ebe1edc11a83ed0a4a183c3cd82a90a4e146454f81cb15320c8c64b4857846a0fb4292860f0f360aa46828c4506461ed442b87d115b9215e292885695bb346c1a185270a321bd438783cf06fe065464f43e98a4a2a7c30785250a4e14641f48a9986fe1c3c42bc5a727321fde5b5873d16cd0fa611a81cb0a4a149c28c8c9b07d21c3c56e8ca287d308d40e5860f0c920aa41a185270a520dd457083e907a2483c64a9383075d1e6e2d485ad02164e540828743990a1d0c1bf8a9918e11d0e64085270a32323c3878adc8c1f0fb411a80bb05e60ba483f83ed046a02ec17482f30caa149415483430b5216ac3a1809d0fee215c4dd8ae30d1e2cfc3078033270e1e843d1879b212620bc3d98b5f1a1a343c08885ed0c5e03242638b6090af33146899387021e215a3fbc2a90e861fdc2d4867f16c11fde2d485ab0b5a2b9c0798b628e8731d463f93870f361ecc61a83228a4b0fb411a80bb05520d0c11382f305d214943a18b53270e1e8c3cd882f0f662d546468c8118fe1fdc644830116d20a1c63b4c35823a321a3fbc5ed0c221fda5b4cc7f186e04641914b5596a64e1c3cd87b316aa2d7e087832296bb014c03c4b5596a64e1c3d0875b006602ec2d385ad1a260c546658b49188204340298075031e32b4099820896a732f45a98cc48e874e0c058874305152d26143869a95c30dd41bf8c9895bb1bf45b54a9983962a7a4cfc8d1224a267a4d5c38d153119261f684148bcb042c10445258d2214922e3c6a10d65143e12880190bc508d61f68add0a1e0aa41a185a90b5608d42e385e5005a08743d1882f0c9226ac1798c6d0caa1a4463585ed0d1e183c5708c689357143c11a85c70bca19242d485ad015626ac0858113020a41646464b4180aa0832570c45f0c5d26ae15482350bca0d0c56e802d10ae0872324c2eb05d216a42d689ab014e042408280630256329c17a8caa8bcb171c11a850f0b5216b42f282eb05d226ac0538649021230fc03182f5187526ae2d485ab135641f45708c7b05ea31da570c2f919dd26ae67b82f9191919262d485ad16a917962e382350bca0b7c6368c350b5216ac2d6907d18b20bfc62880b10c9117962e3823515ba143c154834305e602ac2f2879b0f6626ac6278743191a0bfc66b85a90b5a0c8c07680f115c20a1c34a49ab815641623a1c5a90b5a192602c81088bcb087c32485f31a51171e1548add046a26ac5a482df0b8e1792324c20b0442087410f8743006e17b42f98b408bcb0d0c18083070bca322c2f98649043e21863d188610cc917962d485ad020a4e0c0948c3a8b8f0b7c1a185e5055216a42d683070b8e041408583228b8f00b410e87a310c2171c6454b49846a2d244d54b4b8bda184497d821e969316a42d682fb06020c1c6648c7b00c6029c08445e584160aa43da879d0442087410f802d006e17942f685f70be62d0416f82fb19d6325467d849709f642a25a0cb491a5d26ae11a8add05520d0c5a58b41043a1e6c3d989aa968317dc63785ed18d617e4633802d006e30d45a08c52935716a42d689aa96970d0c2d485ad043e1e6c3d989ab86460c1c08589aa8b8f17cc2e3423595ba143c15483430b5216b462f8d0516960bac66d82350f4620bc5ae8d13062231fc053810900c60c346654b5d8b5216ac2d686910c9e41f43478d0f1996183c2f6862f1a1a0c2c22f8c7f18822d5609481049697317c56e850f05520b7c1a18d110be6087c3d1886126ca191c332452595c60a3211ac20b0a4a149c2948519044208743a18d09006e345424b8235192d2d266268ca11a6634b45a0c4fb26d9)) (q (ReplayFast.packedGroup 6 0x2040698134a7af136409353d58d8e4f4e21b8504a7a31afc3564a0b864a0e1a504ca0b044e28229e7c0bf03a513b621584ed24814f368e280dca7971eac34485710ae612f49e4c52b0e654f1e07380bb026949062639240a78b035c09c53c3886e3282901d203107d4ebe05381388f7713fc3dd90eca4b703bc235925b03a513b69d784eca78310ac276c5390b2213b29ded3bd178d4efe302843ca77b1ac4613447b8cbe11ea9ddc4cb20c54ee681a84891c494ede29087328e9f15243a753b589aa049a70dc7650249365e2158bf48247365c09147ab8d121eac2da450d8b4a11ac07784cb1c36076c28693b3904a1e3a041c22701050d361c48603196902660b98099235a0d3487f53b1852a0ba29d7c8111039463e235880d0fd614348c753ad8d1213029d5c5d30bc21b2a9d4c5cd0cea0a9c17653a780e6067a9d2c04724350d8e81283631f0940ce2e885df0d951bce2ec85df0de634ca64bc5df0bba109c64b502d851621c41494e21a0663884244902ca7470eec5d553a18012037a9cfc0a7273b016407f539b87620ea4375833ea733013c91753978caa0a9a9cac43f087a426c02185ff05254e4e1908d48a71f1d5c415538d87860ef45d65385809608f21ccc7c507313f6e7ed82ad2045083e107821107b54e0e0259224a6ff03b40ed537d844e0e229afd35f07054dd605380fea6a3050419f534da13632829a2c24d049e019c62452fb8a921d3c8df84faa5c702dc15340838106091c14552e18426085c17452dd9fee0d347f952bd844e0bca95cc60704794ad63528720a50717342ed86ca966f10248d84a558b9a176c3644a37966e29541e08a36a4f30ea41d88185067d493e0b99270a48f0e841cf8530a4631bbc39c52278caa0a82912c607047d486e305823c966f0f0c1e28b36a427180c36451f78f221dec67b51db89aa112470d51d7863a3c7284ec627213942a68548292a33f30349088beca30b0fe442e511da23a29628b3c4090829454662b82272153486c048501980ba024a800c60b0d953fc61de91529fd7084c1c04fd98d6213c27e9c29707b13d96004800b01fd386e23580ef03b647c42584d798c7218fc87b4d6d9ee2336c7e74d65844e0a2a699c42509c614c2069c0cd01a60092698cf651a620b0c1558ff09a63404c15b8fd29a5f386c2758dba895b3fec73084ad200134b628b8523036934a628e92469a4f086410a83ae9a471484272833f075d34861578fea9a3f400c80684eb1d753456801900509064022689c03d0125236e26f85911049206647688ef0049118646e88db004901fe40c846080fb01f4000807e9a230604238490387120e0435383409203240448180249a1f244c48a80249a1b16dc28d851f097e34262c181ec9a0f16448cf450f842a143a5a5c27116953406193901899fb070c9704cfb8b2a459a47ec17511f933de2a39150996f15c465b4cef8a6e4612659c547196533ae01f935099c7162c9124cdf86c24dfa66dc2ab2579309630d8c24962f05e49414b05960a1c8c58b4cd78a8e475a66ac58f249d32b62d58cac87ab18241ea4cd382fa4d12666c06726e9332e0558d7894db151c5364cc98a9e4562110c1892425082e1058220886b00d421a4cc5829e15042c584f1102e361c8be4cc38a6a162c91344fb8a9213ea660c1ff25b932fe1bf92b4997b1bb437490f721b21cda257c4cd089212ba65dc587196f02cc8ed4cb587120e0435386c899671b641de8704995f07dc0be81b9218e4492656c4e3084a154c37185309957408470e84892035329e39e893a994b150429d8974994724e4358897c994315242cb84fc993f0fb420e4c9b8dc64e0264cc4230bbe17442a684ff09fa058c3654c978e42161a0d2c1a50a61325674d8ed1068e3a92648c5550a61323e6b28d6c991b190c1484c8ba4f2205a644c21b267e0b349ad4c87990a3f641618fc2990b0aac15b8ffe99031e2c0ea4c7fa6ca0baa575c59315d531ee2d584e3084a31a63778c6898ef400c73b82f91fb931d62138425251d31ce2c59223252131c60e18ae898df070442a4c6d8a9613fa635c55309c610943738c69830214c2633c17d21a931961f081c103a1318e8ad9065226131860a7814b11dd2ba657481dc95d705440df8aea98bf053c7604c5d83120ec262cc409205d315e113829298ab154c8ac447981ee11e425f44fb8b2e13fa1eac4fb08850f4e1ea856907a5314e95c813d0012059a628c63b2461215629d88548caf185c32b85e2989f153c3719284989b03cc07689ca989702c49554445809218142224c4580d6049a621c0090016042261bc29f0542002c61b4c4181e22c923fbc7f716d9198633085e2987f17541514c3b801e038a61cc047269930de2e6823a96d302ac14f4b638c02011c11d4b5585162cc25a9c61d049d2b8e1be870e9533248c490912490bb070c8be48578c020a24419c04104750e561438394903f1e843ad80748f371d6c3d0475fa5822fea307c98d0e7a2602294c3b925c50e5630e805d04a508d61f68529072a08d412b860f0f360c1417e82f70ebe333466b8cc904f626ec66a475f860a171c9c2460fa41e14a61ca82350a522a6412b830705f2183c571862119c6094413c805d187d183e12b8d230ebe09e45b14529846a0e5442b85290a4e0ebc1b9883306ea0c845a9860f0a4e) (q (ReplayFast.packedGroup 6 0x1ce2723c2f505f60be477d8f3b2712391a330c4e309ca15ec2be8660888717fc22154e98906116421854e78aa216f2436c4eb0e8a21b435a54e58cee127aa71c2431c8153860df9154a60b538479593051c915386a708307062a3bdaa70ce4506023902054c0db015207b2a6fc0130016024aa6ecf1f04b23bf2a1cd43915154d6e009800b011d4cfe99f935b05a20aec6ed54db8d420cc23cdc02f0f3601e2a6cc5ed044552ee1c694baa9af096c11154d58b0a07d2a69c689222a4a02a68c5ff0c89443e2a2910ea99f163426b91aaa24b03f489254cd838a07b2a65ce8f21d23cbaa64c2050b7148864068d87037e488292bc1b524ae06c2437c2e116c51ade09d84eb0d42055443786b682a704ec0a940df803e004406f54c7802a006c0814c8199022082a62c2010835238610982150515237647088dd07ea23323cdc79b0415530e2ca8c12a9832b2c2648acea67b06fc29f858f267952fe29f858f22663352a5ec293051a523602e82549d3b523474e54bb8f4a1dfc5a085c506614dde2f5845d00fa4ddc21852b9a5720bbc11b54b983f205f437190d0a96f4344a5ac51d037206d402c803f015d52ce02094b18c0208f2a57c1f9083552b6058829ea95748d404690ad051552a627384e102d9529e39e8bcaa94b07e4a5054a38d4e0ceaa50c407083544960be90c703da04dc0e29124a93f070c0bc83f503c54e161bf9384a93b014c014810d00f1517605882a6a6cf450c0a888210f160732645d36728b91196285851108c914062a6850091f714ec2c988fb191613c2638c17918e1526e19383b31f4552661d98243064e3e8a20bc407082d4c5e2a6859b262e43ba942c4090dde152c94254978e7a2f1aa4ac01304a1524e3688c6d0d95524616b829ea91f09c4333409d813a0322777c05d05060252775cf671f0209947a74e9d9dce3bac13d8eee86ab3a741aa8f84a6cf523c9b382bf058238a29b3d48f1c2e0b2c9b3548f859a0b3c1618e0ca8bb523ca2e8ddd05a24d9aa2ec2c728b9523e7b88de9058a3e32a46d48d04e209b479c548d9e4e09d478e548b9892497a32ec65d054152260a58858a90f138427286d0a90b135c91b8b169a1b1b641dd913883fb03f468681fd0ae215d425f94838a5a07b22b1c56303c515a62b48561020e078aa40c4d128ca141ca3fc83b03c151f622e8430a8f70e740eb547985b64892a3bc339067600542eb825486cb3b2476883651d394d0e0e09342a27744ec0e28caea8eb1b8c91f465f8cbe0a8aa39c14d241934461008d10a5374a6c1c2547198aa326c39a87390d4e17f432b546fa0b61cd2a36c18b075950d60a688588abb06043738d2683c307840ef850b0ab950a64068d872869141e3c994291022141c25a521d81de361c40691b707e21ce433e921c90fb1b042a5887c9a1b07f46864cb78b0632da958c5352561341e29b8d06a5c7197c97151078a8a441a4cfc8cf133d4bde1de92f6a64700849914a99811a2a6298fc4cf263d41de2639076a61b060c98651fd899e47f28f0c53723c120b629d882ca4cb14dc932526f8dde49ba860c4c7218113162628738a8d314f426c80ef28d151ae1ba86a70da1451e28d91468e4b1344a328724a7eb03bc9fa84b2a8d3112499654678c7a1c42a32c4d1236d518e2668c1aa8c3053c671487789a203bc29e8835089220ec996880d10ed517e17792b905d151761648ddea7a74acc9e9823e9ccb190c1494db39b660464732545b89ce139419e4839877220e2a2bc06d28ad51662a590eea0d701cc83554578772067aa2ac019003e109407f84bea8a718f438651b7901a361c07781e103be14448db4fd98a7e3f62a28c47900494a76271929c869b0d34178544f899a29caa26c4cd1735512e344943ca5374a6c1c054498ba2177c3674085810a4622a23c447284d3fae10c8feaa88b0a2434e4fd98b163f62a21c4e709ca0d02a20d42717b550fe33e869aa87b11cc2604439887213faa1dc0f313f150e639e8a8c8923124425e54378fe22132a1ac0ef243950ce8488432a43b487428884b4a4fb070c93e543180d64622996c7931b0e204441d932d09610c6e076831f052e0fe40ef831b0f621e4a916c58d245915762ae85b0a85f2f44a16c6ef08121ce2910c46b01de4882a15c80d107646aaa14c7931b0e204441d932ea84f11cc947542593be13445f9527d81da49f2a11c44903864b22a10c44b0a61414682881e2a83f0f7466a541da1ea4362a0dc325073548ae28e922a89e3053427850b982e642e2a0cc0bb027142e61e190b8a82f003c0108166a82b411c071541387c64f6aa08d09b0a09503e65e8734a81b00b42f98222a817012c0b6540980d61192a03c0d302610f5602683d4a80b0b3c79454038c1a110aa00c29122d60a2a8dfc4ff237e43b29ffc4cd15d143fe19290fea7fb06fc0a5920c8d171a2c39d53fb8cee0bca9fcc449098e118a89cc17907fe44e2302c6050c0613f28aac17907fe452c1219154a7ef01140b453f590261e5c0ed53f3a1ca454a9f8c951099a25529f7c14324694fb6204841aa7d7023409c505782e6415c0ed53e9a3220f629f3c05900494f962608bdea7c705cc0bc8a5ea7c32b44563842b1595365e5f68d9717e14f7e4fd89e9085627c291dd23b09394f76045815f03614f6e2ca80c503a5048e09181dea7b3) (ReplayFast.packedGroup 6 0xc2c317884d10a61fc43ad843108fa095c03d82b125063b9c77b81570506042c5ae8d5c8c5f095c317477585523b9c6e48e450082555a317c5f10c5d1d1603d82b105763c7a315c0390be21d1443687490b8a214c315475d8dfe17c413f86b310d218ca3a2c0390e891ad609d94ba892b1fc424a407b9e22356c9418ee50cc60aa4aa98f052aa20b1c0238f0b00f621bc84682371e263c3c1bc845d04fa3a2478481b1032a28c203dc2a925063b9433195532aa2011c78282c71e16555478c85ef1e22356c12b807b215a0de4300860d1e263c3c22e84950e92214c6e58632892b00bc22e843328fa13a423e816d00362e0203dc25705524a0c77286632aa655440238f05058e3c2caaa8f190bde3c446ad8e89005601ec787909b2806125427493d306860db47838f0902761a840ca81550eda1dd4a5d87151dea1ad41428dd280f700ac12b82a925063b9433195532aa2011c78282c71e16555478c85ef09d655743fc875d1e1206543a5807b1e0e11741b68f130c0249eaaaec02b05524a0c77286632aa655440238f05058e3c2caaa8f190bde1d1422e8f130c0208fc784834306da065435b8f069e234a0c77286630552010442b8f130bce554c7829551058e3c2c78882831dea0bfc721955782524952788c2a90082555478c88571e26423411b8f0f06860db41bc8f071d123c2435080390dfe21b422b8f10a5070b0c15b8f04a45f02447a4c01301b53d061c5834080f701ec03e80530216495472147f58fea373c6e382bb1ba910d627580350e9610d279cc04324d1375e014848528f92786242811b13c127d64fa80bf01862b226e5c6ff1e111fd63fa8f1505723d023fac2d1057a3c2a329c6531e7a1c047a446538dfa1bec79c4031aab2055c3298771006201043fa82af1ab604646e54dd38dfe3c4a6e5c9a9176f03144f849f593de03144d347f5aab2055c3b882a92aae181c6e3867b0c9e0bec6eb47718ee2371c1558dc28ee30b041578ee48ca7194c16282af1e15194e6e782ad1b8d00c61549557244a5564aaa8031213637641b68dcb0c0e0aa48568db51b9a374401c84eb0bea1d2c85a87450cf637646e88db509d6193c329877109f6140c28d84bd1ba6135426384d313e91dc64fd84d51ba500c6aab82a9244a181c856955502ae0abc78c8e89006213a4275922e8063055c1578f0906da3c1caab8607055242b47448f190062426c78785f50e9642d42428f1082af5564aab8f051b920ad4773909b05520ae478f82b51dce181c8568e8b006219ec9418f2d0baa3c8c275955d13f602fc06190b50fea1dc40ab8bb706c23c720abc34306da055c09d8f1aaabb3cb479185f5056a3b9c15c8f1f0552181c8568e8b09d600c4281854b2aba48941b68f1b1e3a1d2c85a80c3018a1bf44d3555d8bea181c8568e8b09d601046ae83ef06da08b478d8f1d0c8a1d2c793845d0e894a0e2ed837b0472555494186d104ae013c02086f50c8613a47918d5d1e4e17ac22e8433286f50dc319555b8bb619eaaacc2a901c1555e154955301c25542aaac37b256548be9178f0eaaa7554c16482bd1e09554e78a82af1e5155466e48dd50562371a829c08d20a5553e0a68ec8a4d717e4219926b04154b969728d06aa9b08842c28c46aa9701bc2678120a387470c29855498dde0ec2a0cd41920c5551e0468130aa8b112426784b4aa8715f49195525863e5492aa0c14d09dd54fe1fd880ea5cb205c4069240a4e7164c27850bd829642f40e644c5a5ca1312910c0c124421d94939553d8d8a5162209c3ed082554ee01e80912a73004c06e55378b3212720e7c593029a073aa9ac54f03fe16f2a99c67f0e514eee2ca80c1277554c62a9913a8407080ca73552f885613546e992491e8d022e04581b6aa5b03b4a94552b8d8a1402657c553195d54a620281dea4b706fc06084cb24b5549e93e84d7246d549605f8126a7af01bc9eb5523829e4832a90c71907f61ca2a8fc3fb0cfe1c6439450dd837e43729c2c60b2709547610c8215075151f62f5947caa3753cc349443b86e20db41b785050bfe10ec854455f89a64a4225bc79310221e442d2844901e6157c25b5519821a066aa8bc017003a040aa8ad5131601078e36c817907ea150c07781c3263e078a651cca31311544e59686b1164d1a2e87b868a80ef1fe43ae807698d316ac634487f82fe21faa87d50f1dcd544615e8f56aa1f3c1415a8dc8aa1b1a24919550b8dce48faa84c6e71b453e3632e93370e65336e7c692bf19b63f127c6cf691f1a0ac47ad55078a7605cc0df8151291248341ad8aeaa6d303f49b44d5f817e22721b3c0971abd0d96203834086c70d941b38362a8df1024377946f205d541626a842b23c1540e9c085fd18a9455e2c99156aa0300ac2f4845d09d610cca1b8630a9ff150c26787ff0ef6458c37c910ea9fb11242a38515100a1c043aa910ea9f71b9c1d654f9a192469401f816ca9ef172c30e86d10e214b2622492c8a96f0fe48c29191101d3f4e20581f902fa334ca5b81f290271b9c0c0915f270248fc1d883ad0c6e094400a908e901f07041f18fd28ad3169422480f30ad241da2b1c5a5101e204c3ab87970ac501a60348250a9eb153c85b54f3a10a1c74919419d82ea0ef40ce54f18ce6178a901c53d0892133490185b0a9df165c83392faa9db17ec38654eb8dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x1052409c3b51ef51f0e2eb86f10e130cfc1d6470583f6106a376c03f23f51a961fe94888ca7080420e44958d620edc3e1422f97461254117462f829a2ab224ac58b09d218bc5bf84950ca6292c05e86a515e2102c96d8b8322b20fcc5d283bd1e6d1a963298a4b0d4a273c274858b0c5e2dfc0ba8b8307ea070c5c584d915d11a962748653017a292c2c584b7083a0fc420583dd15e250d4556465389d2162c317849516fe24b44978fd318aa2bc45d286d90ca6273c100841d17061a9407380f31dca2e6a352c3dd0402527c3c787910f061f245568d0d19aa4fbc5984653970605e429a84df0b3e0fd40e1921f15d21e4426884d70eae2e6ca238b928c5f24b449786ef08122e0c39c87350cfa1a242c28b9b096e273c26880f10c5e3f4c57883f9290118be52580bd106e433457844b78836531405e4495892a180c97a449597062dfc2748495125a24bc29a862f174a1b2452a86d90bae1a9437494d325b21ccc5cd8af10cfa03cc0bc949f096e2e2a317c92d125e461c35e870921b21a6a24ac92d125e2dc436686e317062e2c24a8b7f29460fcc31786d10bae176c35294d325b248cc5cd8af10cfa13340bc94228c5f2e0c19386e32a06292c05e942a892b1024409843b817a106a117c92f125a2e8411793ad08761b1c1f79166887708bc20486ef0e7224bc5d0892d0d122e6c9d687350b0215cc33e8ba3087617fc2fd84fd09362e2c2a68b930c5e1254525443b845e10244e4822f08121bbc39c892f174224b43448b9b275a1cd42c2857317062e8c556858f0a02292c21d8af1106e132434e8673172510ee20486ef044206241d683b103ea4e2421d8414845f2e8c5568ba1125a24bc5bf870515e2102c7e98a31149636945d28d1d0a3a1bb465e86c71e62194c0fd89cf17022cc411794bc9e6317fc31f84fd166248245c081fb139d3476496892f1fa6292c6d28ba5077a102c96c873917061c7486c83f30d8e3cdc81581fb0df6273c8138b810c7e2cc2518cb7116fe2ab4496892f1fa6292c1da8f7b17051c165bf8ba10e0a28c45b88b7f155a2e0c1f783e125ce0c9c5d28f310dc6368435d833a94632ab45d181bf02f2163c5d08da5174a28c420d83f1083a49841ee878f0f221e0c3bd87c903a2074c686814301762cc409c923500d6335c5254a318b1e273c51891a110751c165568ba3037e2dfc2c787050402273c518883b1b0e452a382cb831746292c2a08aad02f2163c5d0892d125e167c1fa921f0f1e1e446c38783104e1dec3e4883b2262456c5b88da5174a1b641de931b19ae0e5c0a187051a3a0c9420883849a3b34743ab845517151c1635786c70d7e1c1486c9174a8570ed479754038b1a52129f6c58f037e48dc8a553d3805e51f2238c20108e13eae7fc82f51f554f267fc84111e394eb620492310d0a49ba997c4ff25d31b140b352cb8032008c0c68d32a53b10241d852878a961c4a8b0c06f089203c4267812522c212d2941cfaf04e23e6293dc38b04863e8e1d983271f4e3e8a936c1db1076142c2d8513984024fb2891c52d21a944862668faca23f1b8ca7592870e69430637194f3270142267cd8e6306163f12822c42b21813e9e2d585c72a864d126e9c2431ba512562c684949e5b013421f4f278b2e02f2792c1bf0a7651ca04cc4030dba05d438c832701313c662a088fc9e271504788c17528ad3c3e89c92cb162d3c1e88f83929dcb1a249d684c30b024f223e5c7cb0f2a527a745c795243d3a260f981f10a5e161496c4dd387e63e9a6e5c01f0046072494e4d5b8db253825c7c3e107552e1e8b881c107c21f843c4915690a705444294b8589ae49b25c0c58f02ea2d762a094570ef620fc518c835171521d62c8950490d301b48c148538b2621d2426c58f029607041f091828ff301b43f8c1c320ad08860fd82208f7b1504036832109a203c409287650ed22034420932e8eeb164ca1a476d8b2a496a3aec327224502660e180988e8b06fc90645098a12448235bc7ab0d1218c62b992328c5f18bc2668b8e8c5f2e1c2648b848c5716342d84495a856490204cc09922410556029845d00f24ba4319407ba50601ec15881551dcd055e25f868e82ab055c03d82b11e461d1403d82b105521834027908d215a08fcaaa825706860db478e8f2d1d163c6c09d8f25092a3c9c14482851aba3bdc0ca802b0d6a1db40aa84e92805125609d86a10bde095c37f84951aba0a0c77b8613071a18b419887bd1099125637f845f032a18cc42887d3079d055e03d82b12506055c773407780a600bc2f8845929d2045403b43a3801a0cfa0abc15700f60ac479383a30e8a01ec15e82b10cc655441548601215a00bc2f8804724f655541a1836d1e3a3a2c7968f1b032a1ada1d1c15700f60ac41d18d5d0552215c79343a3a50601ec1588ee682af055c22b807b05623c920abc74500f60af415892830552055c7738dc9008e4224aaa834306f23cb47458f1d0dfe18aa0abc07b2506055c01782bd05623b9c6ae82830eea0c2c77b41578e8a01ec15e82b125060aa40ab85c50c263b9c6e48ef7008e0a0caaa8f1d1aba3cb43ae834306c20d2c93d8e8b1e36173c0a09045074605b40b3854d0371055e12b87450be201ec15e82b125060aa40ab8ee71b921dd40238d5d2aaa3c7479686ff2a0218c4745884d06f212520abc5f100f6) (ReplayFast.packedGroup 6 0x132c910422f971608bc2318563031e28622b1c463045e081452544638e06158c3d5822f155a118c5cd85991b4e16e44e781fd083610741f883dd15e21dd45d045b9821603842dc47ab939a08ba2dcc4d522dd158e893822e891701bc2a18173240a1c04416446388921eac2a18563045e16e4381848b099e01bc23187fb1b0e20348ff89cb25a603c425a84b10cfe11ac5ca49cb939608ba4e3d3f900d65062245c703045e2ab44e782071b4e271c5d084c70b2a11ac224814d25ca33bc245867d21391c0e3818a4a8b7308bc8ce85b8939707fc57845b9939616e42158ba08b7308bc102822f0b7227362cc8b9293972e8421580bd138f08bc9698b928eab05342c985430eaa458c38086fb033242c427847558ffa200c31a8755233526462c98545236a5502496cd3f23a238c246ac6dd080241da3d5cba5045e1eac10291ba8f5708bc8ce80bd23751bde373923c8d6f15148824563845e2e2c2b186890f5608145cb4563845e3304578822f125e2354496822f0ac6081c4e74563925a273c11792d31b4e1adc2a186f7234e16f420d85730a3a0fc4204873301e619f4525899115462a9c36c8562932306fc22481731e4a4a9c2638b8c91ab24b41178cc11396081c2de841b1b4e1074554855107e20f7446a492d8d6e1bdc1178cc102161c0c3d58b8b0a8604144c88c4d125a290c0379057037e2aa2496c10b0e061eac1178cc10dee2e2c082892d13232bb426780f11ce524b63818b8b0dee292c416c0ef099e11240b9920b221d1c0e497822e8d6f08bc49787230d6e1c0c4e6822f19822bbc37b8a49171205cc88787771b0e20348fe8b990f571a243d54703845e330439186b715de1bdc10392d30b7a369c5c88b89155615445cf870314911cfe79691d103611c0e0b9882c8def1c8c35b8ba5125a08bc49787030dee50b41178cc10e461adc39f85a50f56271c5578179077a03cc5208a3f293e11243c8931f0eae264426f82071b4e29124e3c22f0e061bf43808a3d16ea2de44e3820725a6469c6d38b770b1201fc5bd47ab845e1eac7938b978f5615cc2de851d0e652abe5bc83bd1485158e0798179171611242b192409433467405e492d845e24b4497c20529cd24b61178cc114321c8c35b892d09d202f420d841d07e210241ee892f0e7d2a9638086fd1d0924b6117892d233a2912496c22f0e461adc496919d173d24b61178cc10d121c8c35b87010e060ef44e38b370ae624b24e3c73f16ea2de44e3817300de133c9024a19845e330439186b7040e369c20d841d07e210241ee85bd0aa21cfc4978b9f148a0ef45bd492f94961dd455583bd154524b6117919d017a449a39fcaef0e7e2862494c21504260a3246aca4315da1dd45cb48d38b2644da35bc929125a08bc664854f0dc61c4c2fe85a711aa234c82f86b70c8642148c38aa7154a2aa4598823909ca131c7bd492d92522aba495c1e9020924a6494822f0a9e417c5c94929974e08bc35b822f0a9e1b8c3898cc917363ddc5c584c7125a369435e892b12524212496c22f0a9e1b8c3898643166233242fe85a7290e08e4497892d1ef73b9437190f7197a333484f948a9eef2e6c1178cc90a9e1b8c38986270d5e16545c5807f8a6e10ac263844900fd3d4e0df88549e6f008c008816725f53cc67bb82591fe5391e1f081c1219e45c25d1c1bf19aa36a40ee4b83a0ca33ea5bfc6dd0e3245c43edc7db0e5114961438524845f08bc5d14b5d83021c2e3a983ae887706043db81b8845f08bc21d929916ba1c2a3e3c0ef28d25194a3f470b8aa63b945c58b3116fe273c10087c7083a1c2c7238b8319793b9637286370e25391e100824f0f6e46925c1c37b04711f1e5988b8b04021c2c20e892d125e13345cd87c706fa0fba385c41d125a24bc2a9915f0e1a4424385852b0dc234a4915863d0bc642b41ca8477289a32f25bfcb8b1662154c26c807117061c343858b7e970724b44978b83109a4e025c1cb31171601c426c863716ff2dfc5c14d1d908e1dac9874cbd997a3fec7d682591efd32f665e8f6d04c23d4a65ec25b04da3e725c1cb310642362c7fd8f6d0f6e096c7ce4b7f90ae02825b8c6e50dc220e43864b5d925a24bc11792990876282e91f92070c86213637286e110731a7493b869a8f8f080486a81b10a5a05ec0bf808728a118be91f92070c861b9465f94bc887708bc5d18a4b253221345d38b7108762dfc3178af114161f1c903841d0d5e1b1455683dd174231bc5c147c7880205d459883b910721f1c88d841d07ba2e0c556871903823c7472383d8941705d405e81fb0d8a2ab44e792070b1e2d74598462f88762dfc36e8175125a100c317841d017a1b143869207155a18f45989049229a0ee487f462f88060f745568b830b1e06fc824877510b21c643c78ba10286446c2a586c50a060f5c903908d141510ee2a086e71b462e2c5d080bd08763474578862f1979347603580731662481c32191c7083910ee3738da3017a101c0c48417217e10ea65ec17303361ddc6c39211170528c6872819a909b08bc5d18a4b253228c45988b8b00e60efc556884d17052e060ba88389463292c2a092070c861abc5568a3116fe1b9c389854b17424d0c5c14a31925a24bc3578175076a45945d0854b0d761b0438986e50d3a49d434d4099876a026221dc6e7080e368421d49c9880e)) (q (ReplayFast.packedGroup 6 0x1b54391874d18c20d5436d89488e9b0d0c01185df067e00440b386d50e46177400f85d9003222dc46188ad064e054436fc2a704aa3adc75782f51d510d561a180230bbe0cfc02b801102ce1b543918c6106aa1b7a391c6e30bbe17442048b9507591b7e01185df06860cfc008801f0032118436dc3b5064e3b0236ac6e30b56108c2a584ff0ae61cd496c8409259518be26688e486ab2e246df8c9518c50d4e5cc8e9b06960d4c1aa4515907618aa257c4cd029a41cc948438f8a261ca2195c8ab0e4617642ee868f003e0a9c4b9867f07f600641958109095e0e3c28a8e811cbe104473f8e6707a20bd4736839d1cad14560798914895f177400f82a70bb2006412a840f1d023ef41858fec871f19fc2ee801f054e39249838f2a865719fc1fd81fb0656101c7a2432b83f619fc2ef80230bb200641a08255129a3cec79a838d1e05015e02b88ab065607e4a5c80230bbe0e3c1c5834100ae25cc2ee801f0bb20064153825502061a3c07884a91c860c3472044a99cda39d41c68e5686570e3c5c4805712e622ac6df832b02f2260443b896688df13349f6446d845e322499f442d881e106a1c8cb771ed63d741578de0871f015c5c4838f0722542c4a488a112e613441f880110bba008c00f85d90032190ca3a893f0f8e24040fc8c67083a52f4347862f05c61a521c8c38f00ae2e244b980110046007c00c950b129222842689475083e253c49f890107fa1f1a1c7c0570aa600442ef802300320e3c20f839103021b9c88483ad01260cfc1bb81b68723176400c891904a60e4220fc01f003207e40be810303e50e464508b89129225cc0088023003e0064080890107f203bc2688e711ca6519413382611c350e3e02b8b8912e60044011801f00320fc41c789491142134420f817d0721107e02b838f11422e244a483f112e6004400c809309a2154c0088023003e00640dc81f9072324043e3893e871f154c00885d9003206043739109012609445ae81b680af015c73982010bb210ec4a6420fa46e498202bc20108361d5c4b982010846015c1078e73071e2e7c4be438f8022174411e838f1276236449994b90a7a13349f688fe871f10741ee838b0bb2006412980230bbe0d04193838f124a290ca4d438f864e0fc401185df07160d042a994b9195a05c41c7839124f623421c8cba31dd20d74797438f8046177c1c5834124f623e2107c9670eae083c1c582010bb2006420e83dd1ce6094c36e89730892133438c872307e225cc2ee801f0bb20a9c347867f2a3e2214444911b10220f6425a80e705f20c2c7d0405780ae083e0e088f480af1d5c1f88b891b7e015c38c838f0716176400c808d04a601ac27482010022008c00f85d1192a083c0b68c9f153208ec65e420f8a6a137c100897321aa34a40b89381041e189c2548dfa871f08042a99229037205c4107832b8022008c00f80191a1d083e64a8ae880af015c4c684e90022008c10081b102da31541be841c80af25cc5c4838b0eae36fc100801f0bb20064046825300ae246c4b494b91212042407994e280af13a41078201083a01ac31383f10022008c5bc80570ff605c43ec8cad21aa23dc0b683ed045e34cc407420f8402004401193810e1a1074694837d02d9015e26684490716176400c808d04a601ac29a84df0402107c5bc85150ff61ff440186d5101a18d48af86af083a4ac48f083dd007210b402b85650e2e12bc33e92331a65015e3ec86df0db616843f5820f07b20f5c236846f06560e3c1c8874d1f320be402b475797122602254c6dd0892168428a87510eae222c41584a90e5110ee2a986e7219210ec5ae91089ce7154c91f852f08e136fe6df89809bf7080463389089b7f163c47a4d3f838607044664b89925e2e844be89731bf634fc5c4847d00222e840118169003e46ec0ff8207119a037444c814d099603046df4b8988d62e842a785a1118622b445881c119822e2469988cb116e236c36e8e31910a547a6fdc9731a7e23247078023003e07640e481c30b4e138c6fd8d33192e162428688aa9bf707642a78dfb0ae616d2707c207237537ee2a785a70dc62cdc965450d82e6143269fcba712dd34ce38c898c992b25cc4a2c4cd12cd25064a288a110462502626c4230022008c2a5859b265e13f2315c4c90c552e9e2a7905e974b1abc6644ba18846004401184fb25d232825cfc6c50e052e6e1f692bc8e0715343814b999d3632541a483511f092e5e14494b2972b1b4489f4b9383f652825c6c20508392e2e0398d5297131b9c2d681891a652dee0df931d24c115e62be85790a6115b62b6856f0c312de629e917a913b06fc2c7841b083a0fc41ee889d22f92dde5bb82c1056a3f1a5bbce0f055637ea5bac3e3279d2bc60e98121037a4802577c3ed045d2bb62c78c62955f4fcc0e64aad818a02fc4f942998cea0a62554c60b28d52a9e20a841d025a0c260f4939c85ef3eac18482f71f31292e82082e8938f029c9d0930090971124215846b27f245a425848238382151421580c1029a212a404c16322511d1e2d084c70892137c2c8842b0e8e208c40487fb138d29260fd841c948b45748a64a4387663cc2520c6770d3128fe0468a3d851646bc1494a198c861a724e7c25b1ff9273619281ba93971b9c2b147ab82ea0c9c869470382c6140a2dcc1632a79158e2a7923c88c7) (q (ReplayFast.packedGroup 6 0x4244b9873d0b1e14fc26885b11076361c46484b718c60d544c68915127208bc1a9c40b0c91042647a84fb0212015c4b985b306a6070429f873d122e25a422484cd07f203cc99681de86a704245c9810902fa16b44b9805709f616cc379854d12e6015c084820109f616cc01185df06820d4c317873d12d118be00c85d904aa08043179235147e0de4329462f8bb21744322873d129e249412183bb0c523eba1a9c011004617440b69449246a08f41a98ca68b6744e42d9840b298916ce10085df00460d042d9894d0c5e23fc19383b71e5d18be2c7853f243e4b9c6c38933107613342d845b3840217642e88019193e107412a94ab0c8a00442e8823b1d3a248a27dc1011301107e205841a821304044c089731156042420f84fb07f2233227dc41f09a214fc2c785b1107613ec48a83f5243a1bbc4a644fb8e7a263220fc4d10a7e23d42c785b1107646dc48a4109915607e4084841f03f225cc2ee801f0bb2006420380f104aa0a9c081868f1c82390c1868e488213007c00c810888c7102c66941098816040c7444101925e25cc0088023020204241038da702d22324317846312f912a61f8907688c7259c21184c708563b740a688f4821304044b985a106ca042445688b1117e22f444981c10b2a33040ff846b1196369c38c88c309be10ac254410980220d9400f80dd020225cc084846303fe233444c8909104613ec48744638022006404884230046007c6d3816908c6239440c8897085601bc6b0446388c627ec69b896288c7108c0a68e931b6a10ac06088a4821323a4485895f114e07fc03784cf1b4e1d544b541018b4e015c4b981d90202081c1b284fb0b66118c6e58589119225bc0b981c30e5a0424472472da552496c455446391921c5c4b781c30b4211ac23188db0f1e4612231c8ef13f6258c03784628b6710441f8820703b20d9427d8a6d0022008c0b4801f0392070c2d385df09c6109400c872d22ce325c2c485b3248e4a6c651880322fa1e3c3c186350ff2239447493c110311fe6939913112691cb62ef85d10d9229b4008802302d20064048842306821fe494d87911946209c401872d1aea22944b1889f11c9200e45688c3268622d2396c0110046007c00c8cb308c2250449f44fb803e008c0e485a70846109c27184250032152427d8ca10b2e3cdc1be8c97082a10240c6872c8213476c44b4101900600440118da702d24b4c0ec89730846007c00c81090202024457988971126229c45289fb0856053474941099006076400f8019021204d2401c0110046369c0b492d300ae177c2e893530d9210741ee82e107da0cfc20d835307e2236445a877512691fe690f88b706aa22823abcfdf1f960afc7af462f92de18bc48a45e58bca22ca3a6c0d729c91c8e2cd8c988dbf138c212854d18d11b562a383c50ff118be2cc85ba895f13ec65f8ca0895349749dd436588460044213801f0b32417c2a4923b093619dc06d432b881a311c0c494d480af25cc195810b00ae004400f8019012212bc45e8365116601c408180f127250d96254832b0216015c0088019012218bc1b244af80ae0cac1b28757095212bc085801100320244317c5d90c5e0954646462f8dc6177c0118409075a0cfc20a8371240d12be371810b002200640488973003e179408185d9003209442ee801f054e177c011929d068203c46a38d4d1a8a352c1c6830d0f7a2462254c32b0216015c008801901220d944b9875709a21b8c2ee801f0bb2147c38984a9095e0a9c08182510bca35dc6c0830b1aa11796037806d123512be1b286e30a3e48f2254c97309a2190c45e810b0022006404885d9116601c412880a119790d961958057171225cc4c684af0eae18bc11783ed12e617742ef80230bb2006420e84150bca07a41b284070d1e0954078867f09522532317c4d1119223d425bc1c10b1e456c05f83e3244512be5c4898112e62e2402b832b09a224e44648dbf18c623d21aac1c3249d0cae195898d00ae2e244b980110046007c00c88ab0daa0d5445688f10c5e23bc257846102ea1fec69f88cd11ba2ba2257c35500ae2e244568973115623c43178dbf172620dc466435580ae1b542ef802306aa12bc19f8722895f25cc5c4805711561b541aa840917260704008802302d236fc00f8019021210541ee83ed096e1b7c3a683f91222243c25789088ffb41948ad474d8bba007c153874d121e053414b8eb28e9b1dd44ba929312c51b7e2ee801f054e22c41fc80f3052e397236ac01100461b546d2816686ab07044b98b8900ae22ac6df8011004605a436f835511861fec45b88b102f20fd49ff88bc86ab2e2402b8dbf12e622ac008802302d21b7c1aa814d0ff6255c6c3896310764c821aac0571156004401181690bbe0d041aa8e8d03f617740088057004605a400f80191d6e0a9c0848eaf05f238e21aac97d1712015c6df88ab06aa004401181690dbe32942ee801f0ffa0a9c401893107e605d43a68ba311fe102c0fd8e908e9b0f443a648038046177c1a081c110060f443a6894c900700442e890ab0d5e0e1c386838507da190c11d47fd8bb2006412a46df918a25d40a686df1292177400f85d900320a9c12a83f30e9a0f4442c89110ff7102c382474d9d4e0e3475846df8046177c1a085dd003e176400c86de86ab2e2402b80110bbe008c1a1833f02ce) (ReplayFast.packedGroup 6 0x9e1208027068623c45ca402784b6138401387a10eb609742fc85f30bee17b46748cf319f233c4222936d18b630f40198055187201d40ca83d519250bf60898cd884bb097462d8027174a33a401d87a10eb60bf412d824104360cf461e8055187a33a44888cd9051630f46748ced08b2047c4dc4911821601e41a6c45919d90cf666c82ff18f224440f48ca884bb009c3cf87d304b60d3467c825d07161bf41e4425d9952097417e8c4707ba086c1a684e709ca318466e833d071200fc2708b7e869b086c17e825d188e318466e84e509ce3d0410d825b05fa009c5d2825d0f3e1f4c62382cb18c2337405d84e106ee324c0e58aa119520f7410d83c9078e1bd40c7834d01792a861ee84e50ade2a84178860329250dde27084e7007e0ddc0b64c618482138427385210a460c941c683af18c2324c01f8c6782d206a46544c63807e52a2630c3dd09ce050c0e589031561311e672841119510f3637a83cc96ab42d42428cec8fdf1384273803f16fd09760138ba519d200ec3d0875b0f3e1fbc12d824109c230f402a8c3904ba01d4649818f16aa05ac1be836f19f23374350909496ab02ec10d8ce505960ba45aa4c39823233625d2cba518b633b461c8043009a30f464980550236097261cc57b09c215bc91d843e974b1e8c417825b09c201245d2844319e12e9627080490c2618b437f924319f1009e013825b09c217e42f98ce919e6111462d938705823362013d4d7004e00b401b8c3d19262e165c28ca897334db461e4b9586860d1ca2d8cdc85fb339c17e8cd8971300f427184e7014e4f9a5c2c4e109ce2dfe0d48168903f138427393f684bb0974016835d032a207ca6b4b798b3612825bbc2ad1c510af65bb82bd1be60aec70642bd85a20af47e24b779c2e3f3c15c900896bb2d7416082c9055e3d8a5aecb5d1bd20aac7014b5d85620b0c6ed4af3a1364e1427e4a9989a62c6a540c603290d290e00c801f01fd28fe29b91188f1b1e3493e49e180de1fc24e7c52b0e6212f24bac45913c10d8e05880fe86af0d8c1ab8cdf1d3e0d7c76d4973802a006c07f435786c6337c1ab835b1d4922fe24488be92df05040b4496b9a5e38423b8c7712a1d25a6076943a8867117421949638b26541a4afc02f26ed255e2a38ff0917f00ec45f419d8a8e067203fc59100fd225e2a28896929f0fdc5bf49498b1a2e123e3c4cf0f8d25162058e88928300ec935493f8302552249ac2012a8d24ce29d954092631524a7749258dde3e3248dc5f129d124663719502922f0b04a4748f189ce23c2488c129273d243e29d92729217010477749098b1e530a474c42711d124062bd8cb688f70b9461c40b7816e11ea32fc0b70cbd21f62cd887c91ff31d402b48f98b42463a47bc00921511a36346942c91e3148c69148ef81ae4fea474d45500ad239672294ad1e092376888954491b736a467d4067a41e0954033909e90831b9430e93808ecb172c2eb86e50c764a1c3684225853e4cdc1508013044a175412a420f8b1e083a0f0c7650ed2361c42081e091b305e45d148d1807a4952466c297063a3c12465c5ef0dfa46f2461cc8b1185231616782b51f9d230e179822e917f17e4978820a917b012424b926891673e0437d8f84915b0b0c1648dc28873166c21c425f915a097c775826104d23dba456c8ad250609b413a8f9e915b3d3c7a6827b1ea9097e12c825f139d071ea56829f038e07c2430ce131bca0b0c71a431386263efc1838e5486270c0417f8e8685bb06249cd42d788ba17aca1987b4844b089416b8f031dfe0c1477b42d785ae0bf41808f4485af3c841898f2a844b4c1420388b3116e52b405882a70bb608941a1833b05ba0b5c20e42dd85ba0c047718ef9068e3bea16ecef31e6a0d1c79d4225880e4c1445988b701620a9c32385db295a0aa483f88b1115a0fb416e9491067608941808f3b116a3cd2112cf011b8a3b8c01985f310c2089245bc8b71e060bec77a48b786020bd478b48b3a60a3bdc795830d1e0a52b464f8ef71e560c34782930501620a9c2ed833b1e3622cc78e88b5871a2eb2459c8b11e3e524478e83471dcd22c61ee841c915b3bf478f83011e85229e2a981f9245122960b6802502fe21ca450d2f306723cca284c3e1064e0fd40e18179076a52243a2855b0a11227e1278dd2866f27fc56a810b03b208245fc83371b0e49f219bc1bf17f20f841a1897f13021e0444c8c270a9a33ec6098337185a3154942947529462f9444dd27b16cd0cde5fc83430dea4b9c5f28409205e51bc19b9351262d22663c0915707c22fe2122c227210105160a28244912f133c54048939b7a36ec15f8db691130abc7ea44ff89fa0dfc27f48778846004401181672066140a2f2c5e5113513c629d85930f1e18d45d284f0905706fc0ef481980f63ca2401c14b283e437228ac53d2482203428a47f98c86462a02bc05712b91d561f892608e5b03cca9446f38b3631b2317c58f037e13440778507285249b2080c7830211015e02b81011311177e1038da68b67081c96941098b1e44da080c1010212260227dc423084e177a084c10912e623d427d88c90b1e16cc4a291aa8b67163c0e08423084e20ec41e8d870f0644c439e8939131a16cc1ee83ed03a2074c117814d01764f6c4be896f0bbf166c24e45b3a2ce253490f891503f6436a27dc8ab11ea)))) (q (q (ReplayFast.packedGroup 6 0xdcc67c871119ba0ebc37f838d16f9010e66c8ce518b60b1401b80031972010c113822e8087316c61e8cd9023233941628037000632e427084e70a42145c03e82ef0462338413c809b06fe33e40218cf10e221bfc65489c1040205a204dcc3d19b2338413c8ce518b60b1401b80031972148c28b8c93036e072c0ca8a08808733640018cb904261a440218cf50602331a021c4e509c6010a03eccd9166209e46704079998e010e30e8298806f1394273833f006e010c6708c5b19ba33940018cb90a42148c1a283af00f230f402082832571010e66e8ce5000632e42908523008e026c67083af068a032c14294b0806f1394273833f19ba339401b84e509ce0cfc66e807d18b6338404d8c3d000632e40238cd904f2051ca588042828f026c0018cb901960a1445a8cc6819730f467880531769026e66c8ce5000632e40238213172e2e2463c803719c2026c14180c785fe331a04dccd919e209ec0018cb924360d1a03ec4e509ce0cfc66e8ce5000632e405d807d187a010495c8283198e33841c6834519ca318c64981cb156101f627284e7067e3374672803700f301ac67280031972148c28b8ce100f2324c0db81cb032a283203cc4e109ce502a021ccf1000632e48528ce908ba2cca01bc34519c1009e0018cb9009633e461e85210a2e423411d8ce919c2180467887110dfe09fc04d40058c2e01f2001cce10436009c663821504ba000c6728cd9057e09b4002861d006e1e7c3e9807918f20c1c67a804300fb139427185fb24e901e630e84e110e2420c1c58287078e30f40c78195192632a440f82e90179013608b8cec806f3364136800319ca0afc12e821d043e00dc2f98cf2800b33640018ce5057e086c002804385d608ba002c005195100de270803b006633a42228c5a800b001461e8cd90006339415f8cf1043600dc174822e806f009c663805d19b209b412e800319ca0afc2f6821f0f3e1f4c01e812f0122063c488400599e23364136800319ca0afc10d84e100d60a4c598804305d211742228ce8800732a466c826d04ba009c66384e10006001402e87ef007a04bc6498037009a0aa416180e119e611f42228ced19d217e411187a10e9210c422b8093050e33c2026c7ef192600dc12e826d043a1e7c3e98027198e017401e812f01260244143818f137100160018cd904da097410d8c3d009a001467882930086014e22f8cec808700b412e826d043a1e843ad8027198e2d2c0218cf5271231e2026c02d09c20aa41618cf3088a33a467685f908b2088c3d087490eb610c4021847d18f204ac0704005987a00b4136825d004e331c10a84e309ce08743d0875b000a010c63c8063014e00940228c93032a0dda021c053022601e2002cc3d117e0d34674400399b209b414d825d004e331c2708c5b00660b0410e87990f421dfc849875b0086031c61e8119000a0d3467485ff088610f4026847d192603240ca800300e9001608c949d00fa01e463c8195000a324c1be836f19f23374a6d838b10e1031e30e8cd918b60b0410a821b09ca138c1438b3105320bb2021cc5b0066097466c826d058208743cf87d319e224446788cd904da0a6c10d84e109ce148428b818f008630f4149819519260df40b48cf90e22013437f8ce9013711745a6404398b6009c66382150afe15ec27184e109ce017404d80c719d2010c01280b9025a0bf44fd40c798b609b41608941013f115c676409b8fde324c0c881970bda00cc12e826d058208743d1882f0f42424c3cc877f05360f740138cc7186613740a6814707ce31e4096809b008633a42758cf906e233740638cf50c222d2c316845308560ef437c80cb065a0cc43a8809f0e360c143f083d8818f148429181d7075a07a47b2409b8066097413682c1043a1e848498027198e017410a84e309ce009404d80c705fb0474676429b84ba009c66384e10a42145c14d8c9305fa30f41ca8cd904da0f34678833d19f21c4437f8bc1029a2aca19ec29b19260e546548cd904da097410d8027198e0bf461e83cd11e2063c5408cf305860cf401e812f21510cf6540833c879b13841438b35029a2a5a1cac2fd187a0a6c649803704ba009c66384e509c233641368a2b050e4db41ca8b3519d20e2c2fc84eb044633e43cf85fd0fa60f343674a2b853633641368c93006e097467894d90f3e1f4c4dcccf112231c041e748f199b209b412e8027198e0bf461e805d042a086c27184e7068e2a0467982c316620bb40698d12868f33c4290851719f21c4437f8b3885fb0a6c649825d004e331c10a84e509c61384291851700d609cc0ca81b71456294c17e8cf909d633a41a3861d0bfe336445f85e311e2316c1608a3b0ce24e52478ccd9043633cc16182ed147522fe27085f78092110a1bbcced023e01f21a3ccf90a42145c67887110dfe295a17ec25d0536324c0ca8273006e009c6638a8119e650343d087490eb60d1c62d837718f2014c17e807486ef33cc10a84e309ce018c0538025009233a448d8cec868f2a04679821b01760b3c19ec2ed045d0a6e12e84e102d6063c273816d007e30f4139804d19d217e41ea8c5b0066088c3d0875b19b204641a6807c84bb0d0c1ae835f068e324c67c8cdd04ba33c413a83d518b6139c14d837719d20cf461e43d5808a52a219eca8119e60974678845d059e22fa12ec5fd290d) (ReplayFast.packedGroup 6 0x9ae29e85b109a61a6433b8bba84bf102c5808409175a05e45d8857313ae49f407687910f26361c3bd876910762ed412e8bc729924f2c52c8bbf020a1adc267954b039639e212ec58f1069088e103841c843f0194a75421d854e031a0f3c5fd0e25054e371871d0e3e15f42b985ab02d6505c2a581531b421b042f187130c32447c0f38c528423435c981420d8a921eea0cbc18126a20eb20c8c54d0f75054e01180110846059c636414785f60c1c7ea945d1cdd04ee84290b681974e2491840c785d24aec117409f85d6336c117409b9d161f8203ecd8504d6401a03ac47323da4662029c55322110136154922680870aa499b40398026416201bc28d04be2cc2015c39d2365009e27284e324ed001614187b6800715f49db400189c2000c65c8001000a009c42b8b9726da0b84171837b06f20db46748c5b19e633e46708c9319ba17d421a4027800632e4000803919f2009c674803718b600d467885eb19c2010c015837906da324c66e84eb0e962d52021c0031972000401c8cf919e2338437f8cd904f6145c2908711006e316c0138ce90af615bc3038cf309460b242448b5704562e42015c00319720004002803919f233c467086ff0a2e1484388803718b6009c67480410af615bc11f82e319e6128c015848919ba0d2c5dc403989ca138429085170c160dec38986ce806f00dc0018cb9000a010400082e12aaa33e40138ce919e21384290851707aa324c670871109d60d8437f8bc0806f000c65c800500820004170955519f233c40138ce90bd60d0c1bc836d19c2324c66e86ff00721a8404f886c804f000c65c84e1213100166708c3d0002000c65c85230a2e00dc64981b7032a001467880270086316c02382e100a65554527836119f1010e0018cb909c2426466c8c3d0232009c0028cf1000632e400080371926065428b8523036e09e4674895f08ba12245278cf306c22a0467c4027800a33c461e80031972000401b8c93032a145c29181b709c214841bd8cf90e221bfc54184eb213233a2002cc3d000632e400080371926065428b8523036e336413c82130af6139427184e10ade18040028c5b004e0a1430e8a350bc6010c1bd8cf909d633a49cc908d0ce21282021cc5b0002000c65c857b0ade440c85282e319d2128c6798489146500de27084e700960de40b64027998e01540148cd9023209e40ca80750eb2009c0158cdd06921ad2015c4e509ce0cfa013ccd904f200040018cb906860db435a8cdc800b000c65c8601187a336413c8001008e0b84437823f215a0a141a1836d1926331c66e81950d6a0e343e683c6800333640018cb9042600dc1a1804300020dfc1b98cf919ba3384350800505ca089c1198cf300fa009c61e802b04f233c430e86610b8e0e2c46540278086000c65c8001008e2e12002c003197200dc000837f19f2338437e8005004e0134672822f07c62b5a002c027000632e401b800106fe33e402184e10136111467485f508420dcc66e86a104220d0c10984e509c6148428b86f50e2231443598285000a191c4338cc719ea18542e4409b99ca336467982c7045d009e0018cb9006e0004670837f0086339466c847b004e33cc163809a809b000c65c803700020dcc66e8ce10a42148c026828522d6331c1c68bd0809b095c0018cb9006e0004670837f19f20dcc66e86a10086011c1a184e109ce33c42f486ff0d661c543eb87e6805730f466c827d00a62d3a000cc93000632e401b800106ea33e4670802b009a33a42758043042613842918517150a06dc69681f904022e2459389fb01da31e2026c003197200dc1ba8cf900860d0c6728cd909ca13842739399088a11f467982c70bde19ac42d87d106820e2c1e3827b04f22e64678402b99f233840218cd9000632e410984e10a42145c0ca8c3d19522e240978c79005633a49b68cf10e2233b437f8117140100ae67c8cd9000632e41098043032a30f45c48c79195204bc27084eb009a27ea000cc9301960004670804319b2000c65c8213032a30f45c48283018e31e2000c0cb04ae051c6498cdd0276338401b83430056331c1c683c70f9a1f3c3d2877f0ede0cc40a985c500020832015c0cb04ae051c66e8c9319c200dc1a1800319720a0c1428c3d19e200ac0a987730faa24420a3c0cb000632e401b82271926339466e8ce10a46145c11783e3028e0e346638283050a30f40db8cf1032a014c5304147800632e401b822704ae33841a18ce50fda1dfc3e683c920ea1c040ca8cf110ae30f2065cc9319c200dc66c84e509c21484291851725361c4c03e8525187a06dc13c89bc80fb33746708cd90a42148c66383af04c24e4203cc14d14d1010e03e80031972010c66c8ce518b60b1410984e509c6338404d82ef0196051c1308078828f010c27080cb26da33a4670807d18b600dc67280031972148429181911926072c54d84eb19f20dd40a38cdc8323000c65c804300822e120a3c525198e0ebc4d540cb800632e4021804109c2139c6338cd919c233c413d807d18b6339429085171926072c38987011539026e66c80031972215c598827b19e101f60218cd919ca316c1628037000632e42908517044e0a0c1448ce119e201f464981cb01360dd467c87110dfe2aaa04dccc719c214842918cdd075e0e34551407d99e2331c670800319721484291851706fe)) (q (ReplayFast.packedGroup 6 0xcec534872f02d62a140a883f31d850c1653481c107c2231c464872b0e5e1c7438f928524f22a1431081510bc614d485586af28a50b86080872f01721c742c285730b56334c1708c551936246430b86d1060a0cdc43c895b12fe244c109833d0aba252a19ec3e107160cec19383f502f240545d1835d1ef10cde2118cad034631b2182c72f08350b8605c81010e5e0b8420d42e397f22cac616830517c90b86397858519a60804170833716550b86100872f0b0a334c33e833d05c20b8c0a88b27067f18bc1a342e385c219f4171834d067e2fd459383e119a90cfe170867d05c60d3419f835526861a245f94355aa261ac466a83e117f50d363c2881b068e3f643448c1e868f1a2460d433f8a7e14d461442e193be27ec29a82e0867b1cac397871d0e2e15cc0c88143032e0cf44ef89b514020c144ed433d8cfa1c5c171868906632fcc60f8bdf164a0c161f08cfc85c7163c268862f162a2cb41f081c10a7e44cc0e8410181de1cbc2b994c91192231c627857301de53246608a2714d2070405c83e1151604044cc927d0f1e1e0c8ab919d15090406a6485df150a29b41d540ef820203bc5fc8cc1162a256c4ae872f01720b8c6278bfa85c705cc0df814b21720bf45fa87770bbe361c9bf89de827b1d142a28bec820303bc171897f130202e4397871d020204f4613928506762f941da832703cb0fcc80a413d92fe26040e083e10e561cbc38e85850a76455c44c88550f0a361c357877b230a23f45958be5031207d438692790cae19049c4410181de0b8c0e080b907c21cbc61685470756309c080813d060a2caa09ec9ff0b0a07941108be5064e0fcc450410185c603bc08086891839040617180ef038230b42a380b907c20eac61383c30202052c0c7872f0cfa161438b833f067a304c595813d0a3e07d460380e700de55148a48198827b1cac397867d0e3a16042be85730b561eec1988605086e128c05d91c5039a059c3c0813d209a203429880e723b10b8e8ce82e2867f07042ca88f90f0244c219ec173038250a49fa87810ab244c2198c573264621dc395871d0d9643dc989861f027a15e2196c50913b50b8e196872f05c50cb608080b90e561cbc38e8573031e05ac0a585b50a66153c17086cd1d9a3b841e183b506960d7c6048be71d8a3a84037927912160cba182c97f1302052c0b98509230a2f943c892850ef630b417ec3c326350bde29d825f83822e3a080c0ef0172052c0c7872f0ae61a240808c1d1982469c8ce8b25020a25a40b583f91c79040605c80ef0ae604042a284cf098e097c8e5919d234e0b860e083e114020eac4fd425f91fe1c742c0857312fe304c86c867303e31a742ff849a820303bc05c8c070ae633048e5919d0202302485c8c0483cb33040fd89fe820315cc59591a71636133c4da40ef8e5e02e42c280ef0d1207940b8817303ea2c9458a810115d9079605c80ef0d0a1a2402b872f0e3a07944098ec707860efc17090d903e2307c5b092070c7a20e20f8c0b90b1e03bc0f291310f02361c8c280b901de079457684cd09a21cbc4f4870516350796344872f0cfa16145f981f104be07920f8c0f101e6277c58a81fb03e10b86a8e894a83cb456c576883b17e6203425a844917d903be073867d0b0a03bc34481e522b62bb441d883f17e6277c6c3880d0ef612d42598f190a22159c5e881db04422c520f2c0ef03ca27e426689e883cb079414dcbf304bf13345f641e5902607945ef821f899a2f520f2c0e70b0a08840f28173030d07962c791310f02361c0e081db030f2c94080c4cd163503be07386890cfa03bc26c84d1180503be8ad8aed10762fcc406954517d902e62c28ab504be03bc5808cd3198229645e3829b13ae02e40c481f502022ed433e80e7126e24e45d8857300de097426c883b108e12dc406876b045e55149878121177e2eec05d868d0cf24662080d42d0173275c2c28cd314b233045e3858f175a05d405c94eb17924e346c98bb481732eb44eb8bb107e616146698a5919822f1c2c78bb1038224dc49c85810e2e04040fa904d0a3e14b40c381e522b620ec41e87d90f0610541ee83d903a2074c67d8109052a050c05d8bbb178602e421c802483cb134425f8bbe820310540eb89b719822f1c2c28cd314b20b840f2872b176207041ee82f71792087c5da857904ba152c41e810117850bde9c682f71fad0b862c28bad0e3a0cec0f88f3303ae4ce214dc25f0b0a03bc5808bb10e3e07ec11081f1175a51741f98f0d1e420bec17a8f4503ae3bfa077c25f156a2ec42c08bb501de0a6c52c81730a8a0b845d683f505c62f1c10784cd177e4a3c34482e98a561ce2171c20708350b862b982e1234e2f1a170d23105c2133497e42e18b1e20dc5d8429b81de080412f841a81df2ed455a8bb10ae6275c07794c9178e09ae3c6825c83b3003404940ef83b2097c0778209083503be5da8a590a8a275c037817304be24dc49c8bb127962efc267844901de0d548ef931f29fe313c5e4425f97622ad40e083f108121cbc2058b0104be0f7420883ef04d6275c93e878f1b0e1e0c41d8cfb17762ed412e92d3178d09ae5d68bb10ae62ed41358bc70bbe53245e1877514b109ae2c7921f1b0e20ec135425f88162c042048bad0e5e0fc45d887170ae6097c8d38bc70b1e487c3c78d87223620ec407822f176a) (q (ReplayFast.packedGroup 6 0x50b4310926f060a1824301849b01de088418286cd0ae61c742c08101027a065c37780b9142e2b5c1e1900111e623d493c942d0c4249bc30485fd0c0606149a88ac7041a2b54565867d0d121454567418595ae0eb428f81850f76059c8e2906709462b2c5638e210c520a4c54f430581de088456b81970dde04f40808a17017215cc18283ad0a3e0614989816b05c62b42182c0ef11e6065c47a86ef027a1c7493c942d0c4249bc05c8101142e088456b83c30ae64d441718ad1041a141421b860d0bfe22cc18283690df63b3a182cac715aa2b2c269903085c70f0c0a786b11da108860cb86ef027a03bc0808a1711e623d405c871d29d64a14627927902d62b445638ad50c42053c93782e329f6416c00a800d04421abc3868641153e02541df8b8a8443162c0a78ac10b0a4ac431a883d060a2a4c110883513510c160a792b1102e361c8c241e783ce4422171c51f03ce44fa0cbc13d01de040450b8ac101721c7419d8abb076a0c9c0cb830529d61b8c47988f50b560cda0cbc0b901de040438e833b15822aec1938a1715ae065c56a92e71526167c36c83b502ea04f417189a9065a147439c8ac71b261364037855729fa1a24567432d81de2b0438e833b157602e41938101142e2b5c19686d902ea15cc3dd814305fa1ddc3e283f30f550cb650b8abb076a0c160b58c5f15a10b8e0fd83f31e65065e0778abb158202e46608153a5ce2a4a09ec0ef0e2e02e45608101142e0fc4397871d08120cec55d840b1526070c19383b522fa1e3c3c8911b0f920f6c1c9830d202d040607788f311ea2b0405c871d0e3e16142318a930202102419d8abb25ce2b5c64d855318a249ec54f410181de23d4479813d0b0a118c54980b902a6040420d415395ae2b049738aba827b1c74a758c9b1232195a080c0ef040215cc2c2846311e623d456080b90e3a1bbca378197205e51c456b81910d9a2b4435889a9152625cc1fc8e8281df16140808463027a02e407781010e3a1c7c38b8573285a532419d82e317ca2fe44c0897f1936154c628889a827b040407780b90e3a04f40a9840906762c5438b83f108122c2c88587dd0f920c9c48a891321822cb41db8393202e06761808ff282a702e409e8b15122a244c08080ef0e3e15cca758b2d02a62c2c24a819d164d0bde2ff85fd09f9054ea758b2d0a7e2c540e083e10e3a15cc3778181075a4d440c883ab164d04f608080ef017250b409e94eb0b1e160438b81530f021e0c6c3883d05ee16c439c852b097a0cc4266871717aa026c5f642f78a1614fc93081db97f60fd45f34153a9d61c7438b857302a60f845e883ff0ae61c5c38e94eb02a60f845e88bfb12b625740df871f235a1e3c31a914317ea06762a682f7260504f638e85810e2e15cc1f88409027a06740ed894b129a43020edc717013625744ad90c0833b06fc0a983e117f62f4429f83b702f21b648d68791104e1f241cb834f22ea499a0a9c1bf19aa455c0a1819118522fd467e8be0827b06fc3c08d87105646b407380f327c9040609e819d020203bc05c81db285a054a0edc1db0b1e0c141f083f929110c16a75871f0ae625744ad8bfb21722fd439c93030a3a0bde302869883b715042c7814b07e210240a9874510b20ed496b4153962a051e4098b0a827b067405c8101029603bc09e8bf916561424a168be4827b067405c8101029603bc38b942d05ee081c0a383e1162a2f444ef81bf02e60ed409e83f129d60c144ab87771b0e076c93880e7098a0cc20a3c2f701de50b40ce80b90202052c2d581470dc653ac2a784112596054c3898ec9076a252ca794147840e50b40a58717060a151c1e181470e720cf40df817322a61ddc6c381db01ce13141989271065a277a19ec3c30a8e052c38f8913122a2c5458589b5222a070419388fd092a1de459387830f8233ec1b58b210d5e4f0a0a3c71f0822408c0a38ff6860b052c5fd8b2d0a122f9a17bc0ef285a067408080b90ae641846d385b702d61b3428e85330e720fc417b83c3076a2f9a17bc14b0e8a544c768419d8202330405c80ef060a102c5fc94eb185a0bdc61383e112fe26040a5871f0b0215cca16873926062f9428e8605033a1de43c19131039a242405d843709450c162c783050f0644c419e883f0ef63c64a17433d881616142c0915b0e7214bc29581ef097a07eca1243058ef220f478c915b0b0a1604205942d0e7214bc29581ef097a07ec170cbdf09a2276a080c0ef017204045138cc11512163c1708a5f060a20f46608a89081653ac545853f0b0a16042d887390a5e14ac0f784bd03f629fc2688998860b29a40808a27081653ac5458495150a3304544858f03820f8438e85730f0607440a187bb0a3a1ce2170c0ef285904065348717285a297c04dc3f50136442a077c67d01de04041708a69151207041828a270d1229fc07983f903be513c283430581de04041708a89060a2a2c29f858f14d2070405c83e1118e2324397867d0e3a16142c08573067a0cec82d8221209a266407383ab150a29cc12e883b107a20343c1954503a633ec53f80bb14f21a3421b849c867b0b84077872b0e5e02e48c68a5f25d60b840778305151629a405c872f03cb0edc0f2430585c203bc46388c90e5616ac18283378b0a15cc2a58da10e26185c43c430585c203bc05c810115120c149758a5f0e3a) (ReplayFast.packedGroup 6 0x192464f840b041103665f089fb0382163c06c822f07c602fc0e987810fb230ac38c83f7101d036654289fb0b1e03646028b6509b241aa06cc6770c862e6c06c9150844b05244fd822514ba2ea457684d917a508965428813178505261128a8511421e3446287fb164e2f8411783e30382163c0a4921f0f1e1e443c1877b03a602ec61483bd19ae0a5c035813902660f3420894ad1fa9231633b874d01ae2e6c222478d91422a143fd878d185205cc9c68ec7178521c696c8afa844b089443c8c2b11fe1fec2c78871128629745e98b09230e20dc28d84cd288121c659383f510e122661f6889890e32a144bc887129e61a6a43ccbc317c2204c54242258e322a145f090af07ee1b745e1887903f6327c1178225052e203c782911b063a22145b287290c8650fa43cc87917c122fe05c9232916b10242a992890a0d22ce945952c915b19b4a78414987fe2f820a2c14902892286615873d1851226e205845091331d3484c88ee90f32a142a08ad112fa25e4593904927da1e443e48b8116ca190c9038a190d36180c35e866d0bc63014343946290ef43ec2984871964e2b441a3857d099a3012437c4d9096d21b626884b690d3190c1b5448b899e122a433d04b25420bf2430c54f230d21362a2920c896303c425844ff909a426c27f484da64a2bcc90d941086d3174c9d5836890670104a2f482f808e52c207dc0fb08e6207a36dc6db1cc20c2c7cc47c189a62bb236dc2f505f2393a230c0fd0e9e07ec09b8135007a1b6c3d2868908c11e9607e84c10986160ca4146db81fa00949868d0901f5118633e80fd03f604d409b803d26d2042c36d808d08c2252c4ad8937129e262a230c215002e0ce446b8461133e526446f46db81fa07ec09a8137007a059c9b4833911e6231c4a5893712b6052c36d47578eae1e9415f82c11c591e969b0900c8eaf3e3c7ba82c51bd50ace3ab87c105661e923e0c7c11f11209e100923482632cfc3a18130903f002400980e28fdf04bc20e47ed9b0a0acc6bd47e792b2254426989528faf392c7b482f91eb51f567f283071cb51f3e6dd8d3b032a382a0aac02f02a91d3e213874e8f9b400c70882b91f911f0e1808f968f831d5c1568f6c8f4b3f7c15590048f473bb478587a185563c7a166c425084e12f402b42bb99b60b3415d82ad058e3d8a15dcf7105763d5a166ccdb257e0b346b642b1856208ba3cfc32728551e6625e8c4b0cbe12fa152c69918960a9409a478d96122bec4098b0e8eab05cc4878817082a361c3aa477f8b2228fa3b9c54727f91dbe3b78f7d1faa0aac7fb476f8ede3f0c15f8f588edf0acc1568f668eb71a6430b869c8eb33d2c7a682ad1ea11d463a88f9705563e6a3a8c2bf05663e4a3a7c425097e015a3a5c00f004205a47f54749803a30ea395c4d3041d1c7e269857c8e374adc1ac8e2d055e3f9a1acc2c5055a381a1a4c35906923ae21acd2dd06931c6c1ac83491fe91c6e75d83451d6d0af609989b70d310ac615e82b10e360abc5bb471b85623f8c1628e0285630b1c16482b11bf11a363468e988e2b0bfc7cb47118ee208ba284c14b0a111ace007802102d91ab61d3839d0d5a143a2ffc6b30bfd06b619294fa834b06b4a5481a48e1305442c98c81228503d6a8e936900ae03d22ffc5ff1ecd1be614b83fb1f8d01ee03d8f148dab2da4367c6cf115a3bc41608dd48d9f3b9ca028dc8815300f446880a8856f2d7415b46cb853e52b405a81ec8d6b41240df8d5e8c23010442b92b30e190f3630892271fad0b3e1fe8774856f0f3415b82cf2a210ade6ee82b71be51ace6438f5905623e0a346c5f305623a8a33cc78321d519c630c86448cc3006c00680da8caf4f6c832862a8c8306a401f81668c3f0604a7d461b83864fa490f46119ff240a411782c90562387c5b48fd68c1b010411b46098856134c6614605856e3afa2ffcc851f8517ce75a8ead05863a5a2f4c3c30296151c55745c9823e044c6d945c58b96478a2dbc409127d15fe1e28be68afb05cc2a0820e8af706d40bd89028a430ea431085208af34e145cb870c8aaf1784368452395ca10145b64521849e0944377946c8a230edc88b433d867a46c2262c4c516750b76979818903e60b743e190828a0f1b8c05c8734810f080404381b089c7236c82444dd8e1a44fc1c283870c7a1f8c1f68832898b2a7c5a28ae516ce2cf41f0881302f2026c1fa8a390e322e8c5b6815116ca248c49084b59936464c62a44b384020234a55828b0c020a42229c6770e9a035c47782ef21324b8c5bc44458d321a7434294d0886b12f425f867d01ce414439444218676528c354915e845b00241168a3c87cf03f409a43d582f2083a1e6cb5d1ee23f3c15a8e16875703b4620439782d625bc1c1439596ba21844628f6c86ef148483890fa86d7481c426871286d33284880874e86c341a4683435f8162040a1aec5ed04ee410a1aac54b0a6107ae2cd919880c301840f5434f984a186c29a853b150d0d362c0857326dd0cf638e86ef24f250b43108251002a062c38441e5864e0792108c71d0e3e0842124c3b3064e092219bc3f50ee90cc600491f8865b03b436a430582960efc434424987e6090c7834221838236ac93e41978aba251a0c2c249076104f600591e4820340049a640ef899a41aa05cc1970dde04f438e927901de23cc47a85810ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc31e908521ee47a20b4c219001e00841098169070d13769b2809e8397050c0e58c450fc5132e2ce8cba88c719d431f869c888b03c4aa2430f861e0b4a06ac0d515a10cfe3218227297904fe1138b9b264e0baa074d3af026d03565fa81c101d2137406a8c110ad2118c8458143027e27ec06084d70996212209fc0e92116229c01f85531dca03542d7859d03f205f42d68081088a05b419f94a90042008c09f9125089e21c4298863d0dc20ddc14c869888c715a407484dd08c62282043c15f010d15a607484dd03f2539c613450d852e0c7c6f9446388c6102c2c287370d12015c4bc8fd289bb2fd4074892f09ba27ec5938911184d137607482010a1a23c45938c27114210ec5f0809b09ba2f0a286c0e901aa304489c8b27184e252c5f093ed099714f460243538402327a074c0e915a10d1e0049538828b05cc36b84050ad103ae1f086a481d30354608834701d233040ff8a8517ea23c4602814513f6135403780ea828b16ec2ba81ff219a2f846608c2b03fa306c46a8c0481d745bca9d8d6281d303546088595068e16bc1a9897712f62a145fa8b2702e6226c37a8e0f0e8227ec44880c10996306c9e58c2b24220ff43c98b7b0ed2301426a806f024203ac0748144899705cc235850d09964fd438b88f10cfa48ca44dc1730b2a30a42a3889b13f6235c60d93cb185623c490883fd0dae1e3c3c8879716f61e0c3bd888d0286052c67d88db19ee1ca45e183dd045e2d9433e82450d35226e10391a70ae215cc2de8c050a36147444d8c1b279630ac36b8434913716942358449098e32c444d8c2b11e21b5c9c7489b81e647ca20bc3fb20ed104e1f68416879b131c9644353837e0704587434795a22fd45428c27068e0f3420985410382035460888f906a62f840ba889b22b620ec41e87c50f06231411783ed193e19240fd83f113f6291c4a48c2b02862d9436e8643044e0a341c082412835226e4a58c1086a703546088353045e23143c1883d22b6134c47f8961113523e620386490e0a301411789fb09a612da43cc4d327d90f3661383cd082703546088bc312962bb21e6c0d518222c9c60284d322b615f441e83f10f061924462822e868f2b445fa8347184e21e4613834701aa30442ca8c29150a2f840ba83bd08260f344fd44139142252c8ad883b107a361c3c188f9118a102c0fd8413045d252e2698c0492873c449508b80869f01ac1208d64868f0d3c06a8c11184e0d1c450894181722cda1a3c8a103821024a168649068e08bc1f18656882f07ec20b48c58382504a438cb712701035623e80d510e2498c6134871918a4b4c438493f8f021f64a9f443583861c641fe84349217495491d48ddaa3e19fc07888dc918b21c410381ff13f62e9c4628c1b150a2c9c46bcc05091630a2462d05f0a3616642398d0b1eca48ec92a8677093521c623e80d5184d1e360a586b68bef0eec8aa44a181ce472224dc69d093617dc2504767852e186a108c211281d1a5e0e681278ece049a0fbc65d2465035606a8ad081b319dc3a680d703ee0362306c00b054d03663068139026a4db44db869681ab03645fa80d51821183684c82ec888b25e44be9530867f08041f7841c8277236c6d4927c81ab242c06a817d03f243444bc852b284e015c7e940d592160354593813b081248c489c867d067e27ea09dcb27038223e43c78d870f0620ec09d878d13f504ee2c78201193e107411783dd19aa074c0a180bb104e021c09a94ad2aa61dc4339823a81ab242c05c8b370276242c59388d7017207042c788f90f1e1e0c66a81d3028602ec06a89fb11b608bc33b860d0a3a14bc69481b710e21044222873690e310541798731172e1a52306c733088b19f419f40d5904e080422280d701aa2da411783ef046e1e8a222c1350272111411794ad0c1a1dc2222c677088a1d3209dc90b027621c245ac5530aba31ec45a413b98aa1af42a988ff12f204ea438c90b29721b8ca3a891918aa154c2d780b90a0e1b44919924d08121a9c33e84c5118a27ec49f862f10e249ec584493f97b649ec5de48c58ca623141f744dda43e1e3c88d878307ea07042c7841d193e0f74117861b19aa074c1eb88db056a0abc0a1832513f63b9c413837b09b9242e48588a0924708bc365807b852e01ea485c90b03f205f42c7908b114e10ec0a1803f11e22f84491893f13f6327c11786cb015202fc14b8dc6927f07043298c9f07ba08bc0e88b9d0291248e47881430b1e2f0c0b68c6525e61e041f887d92215242e450890b087608044fd8b27122309ac602443ba352190c2a98ee50875242e20788f117c22c9c04d921f17861e3c324911b029208ba47ccbe1243e2c9a46dc1c116e92266104841c83e3192428340d981b22fd40f88c1090df082464f41f1950a21bc3778409246225e439a86890d0a15cc2c0871d00ae49bc45681f090df301446d8bc311322c9c20387050c9227ec437822e913346141fc826b0f1e27ec88d8899045e203c478c7191855236e2c7913115da1e0426c8d8713f646145c98b2691af0f845e14871817221c2462c6770e9a035c34e909926da0af4176414987e6203a06ccbf5182203640a48be1150a27ec2c7817518520ef41e6cd9318090896205841481b330445fa814913f607042c785af044a03641e6822f07c602fc0e98783107a1e3612e8c04879b) (ReplayFast.packedGroup 6 0x226e08a8e628c1b486c306889a8e63084c10b809e8d77084c51a40758d3a1cc435d88ff0d3201d43408c670426194c63c863d275a171c54f89bd056220bc5b18c29025e327a4decc47054e0af446bc0130016025235dc69d0e6231e454f831d045e1aec15888d7193e04bc0958bf504f22f8235dc6990c2e31e454f8c670cb6311c62e868f0d7607ae84d81eb21311aee24f8acb195609844de40b7893e167405b40e58d76368205bc0b701c91cc63988c79943201d603a8c7498e7311c636c12b0e291cc654f8223864226a203acc670d3201d41588c6d09e6088c56e44f391fe1a1434485ab0cb6084c3fd8415083a459c398872f04020a9c97193370026006c05a8227045606342278339166a507427286cd09e6161a636c07518ce1a7414489a918732ef461c407598ce1a646238075083a04ac636407598ce01d456e86990d12311c20a8c73083901d634c8c67188e011c20e81ff0d3a467431f82850e2a029c082807501b931d66338699173e1a72639c92b18db1a74142871498cf1a6426ec09f0cb61372184c291082a0c2420e427184e209641328f8a84e33d441388fb4846f2d8c11b823b0d861c32631cfdf05ea3eca630c5ab051628f4666909e98bf1d943864c5d8cb652541534c5b9cee0bfc7d84c53842643849d24c518b5a470a627d0e11135311e16c8d5890ff178c272887e988b0f3c8d48850894b24942524c419e7e099477e4bc38c42001238ac7151cb60bd4728471585f21c525dec11f023238925cfc6170c0219120abc9b70cb64b8c0ab43519c9639ac1a88e3a93df2ef46cd81171a9d2146146862129790f3e5cf829286eb21443e9825706860dd41e783c91fea06541c68d8505063e6a43dc87b075d27b6369851b20bd1d76596873d165d069e0bc875c80b7016c04781a7083926f66f889bd1f6d27165e18fb905fe39fa4e0c9ed13de1cf44f949bf9382271439e89be987b3eec7d884eb1d5530ee8ce9398987334f408e80a08227044c69e810f1a9d13ce279853085630bbc1584113822604646d84c338126025c2a9887e84fb09f41318fb4985330a46b98c2b84c2363a614c263184b09e47d44c1b9a5634942758c9c982335f417a8d72980b30146ce8279203d301613e827b1b1d2fd66be82f91a9d2f8673782f91fa91f563ea82fb05f239fa5edd00704ea3fda5e9c2611ef92f0e18083071ca12f062419002977b047c0898e78977304ac20e42c39ea23e6c1618fb68e8f00bc9bc89168a6f14dc3a34039807246ca5dbd06f131d2ea607689a581e62692072c0e5054d279e58d842b164d1a364f7842b13cd18160e193b28be702fc5db42ab8d1a17cc15586048cc319849fb42c185823bb25d2c03d245d2e7e01e90a8973b0aa41f7426f84de01a25ccc5cf2ab52e566d591c8972310144b14a43948628cc34e41918a9a06448764b8f81ae04d257dc4e115f52bd61de8af491e3050c0a6945901a908a6004822911e103e68f780f901292e2e0a68a08883307fc20c46f18d6230c20c2c6f103092e263db8132970b2cd434c4b7f8456253239dcd790c7e2cd439d4b7d9b0a401422c900296f3015c07e874e96ef36140868e6296eb4d2c71348d191a2029c956828a850318a4038828096e3089c1464b6584860e4a5aec4730d1d2d5e2c9859518212d56214891a96a305344b04b4da7b204da5a5d41d0d3524c633a823318fd1bb6376893096731634a934475819e11d22f5c12b24a9079e37381e6886717ac219493386de43a21aec02d06b9234609488d09237164c4994917805e246a480c5ed122d05862a681608aef15dc4804b358d0a1a0434480570bc51d761fa875c966713a4a974aa78bae53da058c0b1154d2cc6166951a961f14eca914b098dea5452179c5970a920bcc17580ab27990646353819095f7411c9e64af382863192257d195095d2ace0768ab181e22c8a222c67f08892abe421883518112aae0be9250954716a4378942088f311ac23c4aa189ae12da360c6e30d821b1435d86e301724a7a33cc6790f1d1b062a586c128cd11e626391d488731b1423c416182c210e223cd13f08f12a7687092069537531c8264a9780da01bc5a889cb17ad11e63628478950f070418244798b72058c5cf87e31b2a1c32230c47908c12a16269906a95073c2c17a8f1e9503259428a89708f433c2c77687a1045d29764078b9d118925862c98960909714dc263884a8b4316849254a53a99a1182258c4d1096125ce4b98382949f06fc0e08b12947f1c945f94a3b8cda127a51ad0fb16b528ce37286e1053128ae92c9453087928360a68360941303041b049bd89123ec24dcc0bb23b926ae26a807126810d861b081cc933f03f4a1e497d848606e667f93451f3105fe0098254824f049c46d408182fe02040dc497b8336046c0e749798ffe11924bbc627220d01d62cc807492e7453c1c040698a6231240344961a142341a4acc8410f6d255e26b80c118e5254e26c8c08929b172c31f94bc82bf11242638cee8117057c045494b915a126a4a4c593221a42c449949118546002c11d435f80b20d7a206c6ef081a317247cce6321e23f12478c089147901de6c790212036407403b8e6e91af0bac41782ee914300540bd925e91370bac9d282ee90e323fc48988648c631a4431891ca909309ac53945bb907a1e0c63245698e1a)) (q (ReplayFast.packedGroup 6 0x16c03086430519034602d8c8d00c30184055c69d00b60a24633406180b60a44134841d00c2035c067812b0d324aac04f4065a01240148018b7d0e8d01860308065012b02ac16c92ac80cb016c0308415083a011c134863f0c7211f412b82c301a2025423b842308861a6413184e10e6234148048ff71f8a0c2c731806503d224ac10486830a9a178c22f869f0d521a8c7fa900d071a0d2c46544778552105420e869906e6098e04f892b0d121fa408f826286e7402480290031f8a17c448b864b0fe50b0e02d88d1013d09a60308ccb083a09a4095809e84db14f4395426980c2332c02380dd014e027a131c2f51fbd055e17f8e4a812b0dcc6c2409391364012030c28b00b5017e22e943727a5016e34e8c7500c2016c39880750c6e18f434c805f0dc61a0447f8b3509ba4eb487b92d909ca215c5cb82630d762b94311874d0a662d9c59e8b4f10f22d6202fc06118ea1a6431b80930ca609a4020809500b2017c0ab809e84d31fbc461409380c231d434c863d0c6e1cc404b94df0aa610740fc88e9273a024c5cb8a350cb6027e38a90888127025c2a987311186027c01e865b1376024c87d887e84cb010490d406180c21a72131d0a50f5a461a0c9c40908162b945b58b67167a05e499e406180b601846b98f9b0d323ecc08f819313861074639827a83273e6c7db82c304ca3d42030c05b04c61a640308415083a13740c9865300ea28e413d83f103f62d8c09582d901ae2f844848bf515ca065442c419380c201d46c2841507e2194c7fb841d03f628e40c9819516ce2e8c57240618e62137423b826d082a107439884dd08ee2d8c41782d9046a270c4f782f5014e01940f4892b00c2000413444779b0a270c78f8415200a340c682811b022a383473180a700ca07a4495806104d311dc10488e90c25098e131827b04c609a46338b6305b231b420e426d9872270a131c26d04d2016c03a8263082909b61348c6700b609b42f78c39137e0bfc20a841d0d1224ac6a745ef96c60b641b9c2f51af909b61808d9e84d309a4633826d04f70af4158426d96c60b647e2841d02560c2c73142699b0a319c02d8699200a105420e82691c1a046c4e1426996c60b64844892b0d121fda132c02d21bd098e5b589c316ce14fc08f858f0e7a16c45b6883b22ce102c6c38b3d162e2b92130cfb504f63ea20d7c26504c2407a03ec07d04ca098c6ce405b84d2016c0d7826d06e60ac434c865b083a08044de4373825e3bf2136c8c31ea204bca6e4269835e09667cd8c251ae506be43b805b04b206bc1328261203e3df442b8bc105b204a438a41af84b23da47fb8269200e215c5cb841d06a604bc15886990cb626f202dc26d134a2ddc6b9804119a2333c7cd8fb70e623ea413d8fb50c02215c5cb82a90686016c37a8097012630cc21c80190e0e43ec9b68fbb0c8e17bc332885b10d6425435c86a1187a0dcc7d2405b84da26945bb8d731f523e6c13d8fb5199e3344300804100b6107404b81af0ce12dde4d28c251f35269613689a510ee2ddc13282610082107468c8d1b203e2e5c04b8c33087206a438380d526da3b2481284eb20352dde6818d0510ee010420e8ff704d2401c5cb8097186610e40d4870701aa4db468f49a584da21dc5bb89a504c22f0615880b105fe39ba5bbc26d134a0994130901f16c60b6417a8fd4934b31e4300875b0c8921de43b8263185521de6c282671fed09b643b8f9b1ea209b47d4487784b22f4c7b4425984b609647fb47ad8a964262333c5752489188e2d58041186505fe311817f053d19763108c5c88bf31443d6435d86ba117a309c63d0aa621da241c35d206e117e22f8d9886bb115c22c8d9c84ef36c47288e7b0c2e392a13ac61306b909ce1398f8b1ad609fc7be427384ee09cc13a8d9c84ef407c13b8d8e88db120c81e846d1c51185e30985ed0c5a4be4333424d849a093c0098c3e8b0f197439944878cba1cda1aec5ed04ee47041ae435589c20d52236c48520710bc6178846c89074ee424384831c4513fe3f48bff09b2304a03ac0750d390ce62a484fe816f161c54f4075816e467403a8339174e18f421e93e120050ce634c8075016e319c8ce9005173e0a2484c8d852006116456340f188b22ffa05bc69d016e01d434c8c6716ee2a7c07890071fee09a413f8f9b17863612078cb7718ce0ce403a90090e621a6430b89a5082a3fdc078841c934b40148048e0d0562121c32d8acb0d1e07ae0f5849e81e318f430b88f5008e311c5b1882f1f8a0aa41a18bc10d0603c406b89a515952f0662985e3201a1a7c2f790952176413a5bbca19067103c64d4892b1cc603c456740b786721a6434286810e621a2402b86e300ea340c682863d210a43dc26e8b770562039484c80b696ef1a1434480570c7a43dc84286430d02314c41791e910ca285c54f8abb07723fda4d2c63d200a11045e0460b96ee383219ccc67067201d4398869915ba1a2402b8a9f0c164eb42e389a48c1718043059007201a1bec56b4c79a00e30a61348ff6934b3e6c2c3c24315750ce634c8add18ce01d43988c291c1a0ac427989b71cc6269434e40b58d12015c342868121ee4eb415392e3266e006c05a82270672161ca0e859b0d99269634480570d0218fc6bc9115200a4b6408889a5133930a63448c470d3a015c31f828504221074844812b1255) (q (ReplayFast.packedGroup 6 0xf433b82a9015606bc3f4845f02663ce42c3815780660c8c62d87b50f3a082c0ab8f50835f137423b85c0815700b4000803d04e21a44172828c805b000401e86770cea09c434880ab01ce00b40d782590ca608f451c8275193e04e44db826084eb07ec54f890915ca47240df878f0f0607440a5814d1676438c06a423d80fa08f40968c9e84b306bc0008271007a00b49708677015615dc33a86910c9e096411e89c3089602c4130c833018d08f6134807d008208f20d7c0ab000209c434887f700fa06bc0968c411e3d06be0008271005a1a443fb807d015601640d7402d8156000401e82a904e21a4423d82df04d21fdc37a8261021604a413a8c1104ee0bd47a8802d1f6909de7ad8fe1005b17b401691b884eb3e6c7b4900704ea3612130c001007a19dc055841d04fe105212cc649083a1c3449581e90d7a4dcc47485e28157000401e8587000200f415482710d2209a43fb86f5015609dc12c845f09120c8c3da82ff0f3a3d444808fb484b309a413b85bf09b902ae000803d05be027a01ec00104e2193c1178259083a02ac01e812d054202ca07fd007200a0c2c22b90028167117c84482af1f2e0bfc72d403d800209c4327803d0c0e02ac12c80410476489420a841d042608bc2f7805903d203fc49588e901664dcc54e87e9063e098470645ef800209c432782a1013d044e3f4831f04f502ae0008271007a181c12c804104761a443f780ab0be100f600082710d220a340008271045e00f495d82590c9e044c32988d70545044e13880010d2209a43fb822f007a4aec625821704b2193c4e185ef0ce6044c0d045ef84d208bc5ac80c308bd00f601e800104e20d2e348828c807b0004138864f0d220964134834b0ce608bc3fb803d025e249c3d1403d807a4cc408980da869719ec14686030e1a1fda12cc00104e21a44148825885673f841578e2684b30004138864f0566181c348834b0612084c03e933304761fdc4e18415010e004487d8133027207a412c42b3800209c4348807d045e0a3c15992bb0896312c09989c2856709c40008691051e01f411785ef092e0acc2f8c00106bb249c04f42b398963d84159835d169d17be00082710c9e19ec348828f00fa09e43fb45e79be20bd46fc437386e638322c3c2db013d13762c38db084e309c4000907f138a13722e0ce63022240122dfc10f0911161e70681171c49027616d86070139149600990c489bb3e6c80583151cc512261348f9b1ed2185c8034113803e044c9ad409d8476002c0d040339ed20dcc73190030066082c962809c88ef04740878e7888db0dcc27f900488bf38346f882ff1b61112e225845f200a2ef46cd445f823604746c2444b9c1a2ef469e4375a7020242185c257200e3fdc75d83750c6509c6185827084b3323420a83f104b209f66d18a39153e03543ba8ae480fb01f413e8f9a86e7400c242900486970a4423d427d80fa09f46b9430b86163ee417a8fe4868f36f471184eb1c590c2e17d87c284b321dc12c4261817e2b720d7cadd083a33ac18581af04c10c2e7cd8c291d790c2661c8d851c1a046c80242d9897a273c225928085874ca4147428b8c861a6a13fc1e9068e4dd213cc60329d909c67cd8fc5061a402a134c2711f364d548034075825601d20bfc17f0b0d098e5a3841c819b197413140778faa23e203ac06303d24dd202acc05200e3fdc13f8d84805f2f6c7b4400180aa1a64310802f0002230c00290a7271204ca000c69900aa000485384dc8003015434c802f09ba4e243a7862100ea085420e84150d3a04bc0fd85c7074e0e743008b63105e0fa48b38c470552033406b8235002a02540e4800104d2143c347937b0b021ab49e89385189e03549cc87f7051609e4aa78076851734541b94269a0e22e7ca84859c8003320c68182f9000100be134869c805300bc0148e2284f7398c8038ff701da1c04596426998ce01541428699083a10542e38525080e0e9c1d28209173e1f8c9c2915e84c750b43b140d19ed2361480180d10f3507ae6c28e631fee400c803870102a9044e87d938081a3400c22e9006812727bc0498d84812b2fd46c24061a352210412a405b80123d2202ac69d00aa190c02d405580aa3edc7cd805b04ae025415888c31be20b240688fb50bce044c7d480b10e0239445af87b50f66213c418862d00c216fa089c05500b6025414880d19f6e3e6c6f882c91186095c1448d7302320c8c3d98831016a44f47d940ab814e0c2204ac0ab00aa35cc7cd805b0516107404a812b0d32394417c8c471f2d025620a841d008e01547cd80951f2e0be472880a701ba07a402a8f9b0e62016c7d988e9023e1fa497f892a80c311f4244909b1f61015603088c300b6511402a40b58cd21704335405580c209ec02d80611186511402d8c8d00aa1a72032c1130c15015603088c3082a107402a892b03d6018402a88c300b6107420a892b0512426c0328c390d321a2423689c080cb230c84d82891b0a383480189752009015602d80611186180414482b10e62015403281130fd216ac4e282ff190602d2032c7311186180414482b11a0a340c6c28e0d1cc604343f480b5062a402a02ac05b00c2230c144825721360154089806506461ed484882ff1cfa353c73b89171cf1019617f8e7d059236c202acd851c1a398c02a810d00c9018602d80d1288a) (ReplayFast.packedGroup 6 0xb401582850c0e009c0318215083a1054100869b0c9e18840eb947b08120e9c1d2907d0b5203dc25d84b9005219ec0178423009e124c8ca8165247500be24e856f0b363242014c5a9094e181c15482270cee170c0858257005e0c8c01484e902d61b342aa8c1b0a6100be8038ff70e0200ba014c2570f6a213c0149037203640d4380803280531ee440a87b52122017c01484331c4e40ec241805c80bf367469e8d9b23a6017624284da804f00b401580630c86009c141806100ba04a41e7405d800200b401580270506016683f80c6804f190c016802b00c61074030841503d2009c1044033890618ca017cd85200e00bc801402780561074016841500ea07a490386af0c860a4c0318061000209e437a8257042a042c01980d50d3642645548a6f0c9e18840eb8027081245cc83f92b50a320164113837f01fe08bc33d82b308fa017a02cc16b00b20d2402e847d0cee08bc159805f80ce0abc69e805f1c45019e6be805f1fb90176327867b09960aa40de832310c61ed450b9091029e35546de8ed71daa375c7694039882a02c420e8075018d00ce386854b0d8a45cc62f8254805f0dcc02f402b805a00e401587b70c4201741f4874300660004a1680650fee1fa403b8321013a00ba032c05d07d2018404b402b807200b4143869b00ca00040168039050e0a0c428805d006610548b3841d139200ac3f4811304f606bc11789270cee08240d4838100ce13fc08b84d709aa0d445d940679fbe0be473c4065800200b401c82870506193c019885123523114292821c80a3172c067403980a200b400080330072024c4e180770caa027413983e900260a9a028c03900660004348809300a100e60008039124e01dc0008039006600b403280670d22459c14991b305ca016a033c0930fd1019601686210002193c01c8033042a1a443a78a9d2546311201cc033005a0004032803900ce1fa4a168077013e05fc16d829280cf0a2c01cc065006600b400080ab0fd21a4401c822f094a01f45008701269622247fb40398d12015c34886210c9e019412b8215055219d414c8c57042244549d684e500ce00e4a3b807d012a507436684e909ea07ac63b802905ae0c8a055c02d0002019412b8033042a1bd413c86910526451c3a7836b0f5a07ac05591670d1200e403e809518ee11740aa805f13ca278c2648e788157193c83e84bf08e619ec15482db06461ed4427807d012a31dc22e863280fb01f4803409f8c3a0a1412a80c700264e5a02ac60705ca19ea028c055138500ee91f83ce806700cc04f80ab000100ce019802d0b8e459c000809f006600b431087b70d22094445e805108f609cc493810b20fa00ec15480fa813f027c019802d01661a6a067c5d50cf502ce30e8b88813f00cc0168621171100ce000809f006602ae4938076813f00cc0168b490265016655a8a591ea621540e08af680771f5c63b803b013e0342019c001005a0164019409f8bf246e203ece7b05f23f8202cc5ab0d22188410a87fb082a459c39794bd04aa181c14180590012004c00a8b350266089c0e484e5093100ce000869104ae042c03e8927266e0b6c09982a90cee3ce401983230f6a1e7412c820b12023e247c38457090a2ffa03ec41d082a0fc410081fb005a000483e86910c42193c3a7825702160854331807d0436181c14180590266089c54e80bb045e19ec07d8add08fa033c24b802b02ca31dc0f580d517ea027c3ba814d039a1e143c3881b0f5e243c16a86af05f20a5c7378aa51625027e545895f25820a5c7f0407d84c6031a02cc283254604ca01ec51b0a56473a016c00104e200b4344803d00b201f404f86750ce6271a04fc02d04e21a2402c807d000200f4a8b892711fe027c108407d80020d7402cc03d005a09c4344805900fa031c1af800104e201f43488269035e0a34055407d807a00b4000827111fe1a241098607042201f4205810480fb00041388587045e4cdc0594059800209c4348844b00fa016414780ab807a270a02cc00104e200f401688ff0d12084c303821100b226dc04fc92b01550166000860704e2193c0ab809f05b6244201ec00100b2098402c8ae100b2042c00082710c9e04b406382a10d2209a415486771e7200f2096c00100b204b430380410b0e08ea02cc059032604ac01682710002249c096847b0d2201f4344867d0f4219dc5b38b5916c214545a7419380020d7402cc00104e21a4403e812d005a23fc34286890c9e04cc09c823d01ce084c3039115042207a4621823b0cee0fc4100926f153e01649c5819284c304a41ae423d936e031a0abc00104e21a44148412d800209c4348812d000209c4348828d000209c4348864f005a1a140ab84f3013d055e47f8c8d240e0a34494812d01124384a3c809e81572a0c77e405984fa1312019c0331c1900f60ab845e805b09c40008691007a00b4055841d051a24a420a870d044e1d9402c812d03f61d3c519829906d61a9c28f83af081d01660008691051a323402084151252107411e805903d2290c1ba423d8002161c14640ab805a00041388691015608f4096c41d025a0a42105cf8b041640da12ccddf0416388a11ec00104e200f401680ab047a19dc3f4825905b609842f3811d18c509863f4844b1c1a3ce42364259800209c41a5802c847b19dc34882e5058502ae01682570002)))) (q (q (ReplayFast.packedGroup 6 0xc7c6e441d7aa6a01720cfd079277e1a720ccc3b9274d0596201877482670ebc143895882270ee40398b812542067a07dc7c50f5501fe357807e80c31c64560405d80ba01841018a8b0266017410185df022605ac10385bd0a36469c2b880fb01aa019c030814d1812025468388171b0e307c0fe84bf09422cb2089c05d040603ec09985df01aa01841ee83ed045e2a2c604816903822fea07dc06700c2305202ec06100ba280204ac4c7085613a49728edd0cfa41e49df869280c3044c101806100ce04cc08985df01aa30646068a8d01f61b3404a8bca81f70f741f68bfd045e07040b440618226080c09981130bbe0354103806707ba066403086cd02d603ec52c911d02ca29cc0a880bb085604e48e88ede81f704cc08981990bbe03540a6806101f6341c40b8881101a361c0b586d7040e469c2de85710aea146c28f81d703c607b425e84bf0cfa039c8e49521162907b65df90b91649078e2638e9483af177c366820703fa07b407382e308f22efa07dc5df02d61b3407d80d480c31b5c2ef80d509be019c5ab820707ba0fb411780c503ae29a453981c10e32469c21585bd0ae215d428d81e300c207ac53f84bd0cfa1f6c40741eb898e1684403906283c716f428f81fd03de12a453f41d7818a05340eb842b02d2341c2b381bf0382207458a880b03fa12342638bf283af053426f8bed03821c6447d923916361e040fe85a1180506660338a7917e2469c2ba8bff0dae168c2ef80d50a72137c10388fb164207f48668c0f17b211248fa951e82270174089919d13f5044e099805d09d2044c0cc86cd29ce275c27480951331066603389e913e20f741f689df045e07040b494e71331044e099805d040a044c4cc419382d61b3417141698856053448d9069247104ce56b805d00ce04cc4d48a9315b62b2c56081690406285a0b4c5df15a22b1c36b820702e6469c2de85710a6e146c21a8ace826701740338adb13522b2c56086d703fa1c645638417159d03465458b2d186230545e48bfb0b2a1a9202fc54702960f0c3a2405da33a24bc02e8ad701aa019c5458c1517f6208c604405d925e04cc02f80c101aa0f7402e80d102cb03549b38a5881a303041ee814d26ce28245da405d81a2017454640d187da08bc033805f01aa04cc060805d01a22ccc53940d194d21c640ff806114b901761f6822f0216017c09980c101aa0f740a681cd0f0a206c48786fd00ba0f7402f80d50266053450480d080bf0354099805f0216019c1f68a1702af038411780c3158e4f8403784d5125904ce033815507ba29e45ff806f026607045f8415580ce2b2a099c0d516ae053442a86fd230504b603793b4825311148f8872c820f16940bc86d9020e487a033d26300cd03fe07f8f5280cf16cc5d38066824f4424a8486af023b3d4c06a40678b32019c89381ff00fb417c28d8d0b233a1664893847309363d9433b85eb2475019e0338a8b00fa019c4cc407da33a01f2049c6cd14b2447404981511da101f608e807c819f29cc53f8a2714d208bc26781e311b6297c3c086ef243901f606a8067019e01f45368a6914b244749a1407d819e03542c9806707ba0fb408d8a8d14d229cc53f822f144e01840e084cf017e46dc8964067a33a4b4c03e8066823b4b4c03ec057082201f2053cb01271a016203ec59920be147403e4067a33a033c053806713ee300403783dd01aa02cc08d8b22816706fc0b9809e80cf467405380b300ce046e0ff92d280cf03541ee80668167033c06a80a707ba4b4c0ff80b3023620843c58a4f11a5046e0a6890f2a2a225c60440b387ba0fb452780bd11a602fc3c087871b0e1da49278b191562552a053c0cf016627e406780b3233a4b4c06a83dd03fe034403780a7017e02f41f686cd02d60b8c5df40a7814e05cc59240b3a33a02cc969811381aa0f740ff8a05136a0b3c4ef40ff8dfa0162068c1ff01a102ce1ee92d320be07fc2a480d5029a0344059806f099e10a407f8785039a02ec05f849f0cee02f207fc14d0a8e1ffc3bd881b22c6066437f890e81a3035406886cd02d603ee1718bb481a305341ee83ed017a02fc0e687811b0e467c58d40cf942e2b5c02b859925a6417c0ff84110a3a147c2a48ac7019e01f639a87390b021c7405c8685093601f445640cf93522b3c03780d5099e033c1de80d100bf1b340b5805e81a3104432480bd15760ec41d6836d065e025c2929097050e0a7c9578394819f20b454940b3889201bc267899081631b5c46e40ab8e320f62017c9b5164e2c6c5908b250a72030c01740a78a76053451881cc813f14ec469814d1461027605f812681274e34049409582d60b8a049ca59076e297a03ec5d30bc21b240b4407781420cbc1c34075956a2b5c1db8aba80cf269c50189b3059e2772030ca6907fa289a02fcab505c6285a02ec18f017e37343308e8e80b305cc0df8593029a439c886404f8db2465a01cc335075900ce1b783ac805f1644822402d80de2b1a015c117023a34d2014c11b1b5d0006016802b00024e2403183e90d35009e2c68a84800300b40158001050600e2000c02f004e00b40158063000200a49ba4001804e00ac02c8000805f009c015800120fe2ee40634029939240b2013c02b0002009c17280a717724ab2013c029005a00ac1428027083a1054495869b0d12112c3f440298002) (ReplayFast.packedGroup 6 0x50c06a807b8b364f5203bc02f13fd019e0338077014e163c05f83ed07ba01ec26c825d00de12dc41e88470f061dac0e98121037e039c4a28b1480f702545f6896712ca11cc344944b01260b64a56867300f5029e01783dd0822082404980a70166136412e806f108e1daca9240b3980221b45f540a78126163c05f809509b2097403784b7107a20fc42387830ef61dac57892cf03122f4204acbed10da300a049c68905d2509a03bc06717e212dc26c8bfe80cf00bc0338c2d00ee00bc5fc897f13020704603806f012a029c9d68be5077a024a053c59b26e21b1c21b8c1d09fa122c96d8b2a812b00bc1ee80d50166027c59581752a9a2f92049c31f1e3901de0178c2d005e104405f83ed07ba2fe44bf89810422301c03780770b12164c06a93710d8e10dc60e8505063e133c0a1869680ef01bc05f88db0f0a1dec9678077266e0a5c18f8df3174a35ea03bc8ff0d3250b439c86730cda251c88a4067805e304a02eca73066e2f5201bc9d713be12544ed402f925e029c02e816901722cdc01793cb00ae019c2d380370126029c02e807702d202e459b8cc12796019c1ee80d502d6033c0938a7714ae29f453881510129033e58f8aff1646289410a8b18814f05a40eb805c8127017403b816901722cdc01793cb00ae019c2d383dd0dea033c04980379b4e15242cb85df006d024e37a80b9166e33049e580d502d6029c10385bd0a3a1ccc33e80930dea1b340b58b090202288c2768a1e814f1bd40b581db0127024c85c80a683b7041437a86cd02d62c240808bb71436054471f41018dea053403f8af51da1033e03b805d02d2330403381010bbe033c06a41018dea017403b816901722cdc0178cc12796015c03385a7019e03546d385490b2e00de57d86ed06d2104410885cb0b9e0bdc1068101052604f412793a9006d033e0ed80cf14f1076e37a8af900fe28820c9c1bf22ae36a44154169805e2bba093c1db0ee900be0178b9c819f42e45dd407f831e13a40c9402f80ba4f2c093919d01aa033c017854f29ea46ec0f791590c4e081445d807f118100be03b8169019e00bc093805d27960f745458203183e1db45004169819e01746608169237607bc10288ae82d300bc02e8cc11659033e0178077233a0354093805d07ba033c7a982690d5e332460440cfa33a035402e8cc1024e4f2c067854f29ea07bc8ac8627120e01fc48640cf805e01dc8ce80d500ba330409383dd149e05a458c402f80ee467406a8127018a0aa402e806707ba00bc10d80cf040a080c070805d2796330408289691b59033e0df8cc12796033c8d382070ae616f459b851d0e6a1ccc1f8867d14e629fc9f183cc819f165415480cf1331086e06a802f198203141548a27040a080c39f80e113ce3742017c59527960534017826903fa03cc601402f99824f2c0a6802f234e081c2b985bd0a3a1ccc33e8b2525ca2c6a017c4e9031e1bd401741ef80ba4f2c02b8860824f019c5f8805d19822c8403b83dd125e29e48ce80d507f21dd203bc12700ee01740338e0f0406177c06a8ab502d61b349e58a1705c62b2456282151599049e02e812700ee2b5c0ebc507082246ea093c07700ba4f2c0938ab51582067c5d492ee833f3304549412781722cdc55d402f944e26d458d8b2d00de00ba03bc077024d030e06189a882cb1484a164155a66e121a03bc20700ba4f2c02b807702aa2ea40b2854f29ea36948c38643112a238c47688eb119e01c4425416580ee01749e5820502af2b5c56789a9158e122c50b412780ba4f2c6d3815500ce067c9f08acf158e131c7a340779526330402ec1ef02ae049c0eb805d00ce0f74103816500ee28141028c19047a03040df82590436082a11ec0c1040a153c5148b0300de42f41da83bf161a1bdc573407782ca1044103820502ae049c0eb805d00ce0f741f6919d01c202f406a8a2b155a08f421583611c5e05344cd8a2914d606fc1fa8076847b0594103820502ae049c0338a7b047a27ca0b2c207040a055c09381d700ba0f748ce80d5163a29d44f58bef0eea02cc1fa8a96824f01748dd815704c6081c102812704c216540b283dd1332275c202948884c7081c1314269837e2d420f5c59513f2277c11785f30e3207aa093c05d024e46ea131c1d702ca26d2093c05d233a03540338a2b07da09840b2815703ae153c1ee8205040e104407080bd018a098c0df93db0f02361c8248127085605a471783fd1325049e4ca812713b1098e4d88a0d131d09860b2805d00ce383c4f8421ba4ca29620b2c05d237605940ab821b00ba0f741028263037e138c130820b00ef33ec3c2881b09aa0304085854f141249943bf81430d5e44249038a4d012e28b4038807684c708140eb8a2704c305940ab821b07ba09665c5820a82cb01748dd820502ae086c06081d700ba153c1ee919d01aa29cc29d814d039a1e143bd881b121e1abc884920704b205941678bcc84b32c1c7888ade843701748dd821b041608140ab806714f208f60eb806707ba01bc0598b208437019c5ff415780ba055c70789a882af01740ab91ba842b467406a816b029e02520abc06715962b1c26a8215040a055c55a919d033e03549f0816b029e3b720abc0671596042c1f6919d02ad08561028a168417467406a41fd837e2e520f7d1bb00b9078e05f81e283db1f843c488da83c7)) (q (ReplayFast.packedGroup 6 0x10241b8816480b3019c05e88ff1b4a03540178a6f07da04d4084805d013e08bc02c88b91422287452d8a2f14c211448c393ed04860c74208851b099a134c26c8ef71032299453189930b8e124409840599b4a03541ee8058819b0ee48eb405d80ce02f41f68109005e08bc0668a89019a019c6d280d5005e0f745b38ad500ba2caa066c0cd00ce23fc1f68135118e28e422884111199033603383ed026a369406a83dd019a055402e8abb07720a5c0b4c31d1f8502f61f681351b4a1b8c96c840b0ff61614a75868900ae11441099517266225140fa80bd0a3e0adc34890b680b32d145608bd100b22c5204fc02f07ba2d0c5338bcf157a0164588405d838605cc02e8073013d055654f8337167903361ee8b0b15ca2a4c0ba83b90382033209bc6ef0ad244fc693406989c2152c0344135a66e07da02cc3b900b104260338643240e24a435e86c3166a1a6a080c1c1021103864db82ec819b4434872810880f7058c03d407787da08bc0338077130a26240668fd31659033603b80cd17ce2b5c5fd81c1005e30b42c78989130a019c1ee921f0f1e361c3c1883b27b6236c60a8a010402302429e85b1099a307c20d868908e60b643398698819b01dc0178c2d15ae0384033407780ce0fb403b88f311ea2b047e98a93019a2aec08089a9020a0a5c05b8a9f07760c7409b410191e623d47e98a93019a2aec1fa83dd243e1e3c3c9911b0f620a5c18f80ed062e0f4c1c693c8819b070c89c942d135219f418d407780ce0fb406680e100ee1fec10094c5020a04045a2813517a104061f6810116160a5c57283bb063a090c09bcfc3049a3e6209ac3bb23ad04060e083f10402163c1f683dd020a040490f81790f1e2e8c3c1814303a606c405d8135295a1dc49a7955282030a5c08041058402209c0468379205a04da080cb3d063a3c149138b69186e1b3a03bc58f07ba049c03b89df162a02fc0df81d30f0620f441a8bec80ef049c2c78077136a236c049c783107a20d458d4077824e163c1ee809307e2104403b921f02f21e3c5d1911b028634a414b81490e2e4934399810512d24cdc721407780ee276a049c1c102aa040490f83f50f1e1e0c9ed88db13e2024c14b8969020a3972080c10113b503861f683dd0812316489c951d166e50b4492837106da0cd409388ff0ae6160433e86850d122cd428080d501c2277c58a862f17e503860e080e1056e05a433989b512ae2c82070c94b01c105a61fc8390819b019c1f6802f17f225fc4c08fd3165605a44ff820122722f9414b80cd104e0234259836f06fa0de49158a3d21ea25341258b35250103365b383bb063a090c7cc80cd1f8505a60178bf902d22f9490f878f0f06446c46d855b029105a60178bf908120554080c297063e0402096c8510d35049e20594ae82430a5c18e8f911f86096c7c9406787da08bc03381211526285c56b87fb135223d4549840b11e608442e78ac107da055414b831f024e3f0c55d8701078a1bbc7e6873b153d04860338a1700ce00bc1ee8ad515ae2b042a081c3052e46141fc878f0f22361c88d877b10760f642ad85610e2e46ac59b8abb19ae041c22a8ac680ef0a5c18f80ed11c9019e1f6822f00ce0fb403b8a8b02421fec513412194d207040178a890a7e167c1ee8121052e0fe4096840914be4f8c36c921f27da186c3c787970ac21e0c40293db088e29e4a13944f14fd04b60aa8f0c824323244638a69082208440aa829707f23f5c37e87011fde17f47f440cf88d6123a03bc06707da048403b80cf083610242058b2d162a2c2c14b83bd01663c22067c8ff07da227405d8139026a52b4aa9877104260dec1b6860710ae2d2a03bc06711fe04841ee841103f6033c58a8913038208440968b2100ee024c58d80d5164a234c26687fc825b163c4628783107a2a648d540cf87da019c1ee81210822055447f858f01fe03540678077012608444ad897125262592067c1bf11fe15040968bf1019e195c3318bf30d121a62096c1bf0b1e46143c7878327b6074c4b680bb052e0fe41088fc70722181c69040ff8eea03fc1fc8bfa824300bc61681210ff62caa090c3ed024200bc5fc81c107ba52dc8c2855b0f1e1e443c1877b03a602ec20d8139081201ac66b8be4824300bc5fc8297130225fc20881fb024205541088b2b063a0fe45b38fd70c7e4cea093c3bd07e63f5a090c02f17f210440fd8155165604061fc8fc6819f03140df93db0f021e1c6c387af25a24724181830e8167489c15240778b3619cc21b86c7069a4b5427e406787da08bc03b8a8b00ee019c2ca802f15122664534853f09ae44cc462407780ce00bc03b8a01185a2a845fd407780ce1654017807713fe277c4628783107a46ac26989e880ef031403b84d7299e12dc423876b063e04b45f64077818a0fb423e80e1005e25fc4c080b300ee4eb45f283bd1b9901de03b80d50d8e376437e8dcc80ef00bc5fc81c100ed02ce01783ed08222fe40aa850c80ef00bc1ee814d12c2301a033c3ed045e019c4cc806700ee163c53488db014f1e0c41e809584ba29ca03bc02f1511019e03389f1014e01dc50083ed13be0254204840b13b626d414b83bd113a3c2478e82c9244e4cdca56817f062502561ee8094814f0f742088077012b277c2a0858f0126015c0e088a913f227a410884cd0b6220f43c181d10212) (q (ReplayFast.packedGroup 6 0x1c64394951f0cfa1e9460e403380b200cc0318b2f07da2ff41178adb0b1e01dc09d8a0480ef0164019807707da08bc5fe898d13160a5c0598a8d010e080405e831d16da209c2598105011a056412380e9004902f61008f05026e52b45b48935186d02ce02c803317fa018c59783f907da08bc14b8adb0b1e07044c6898b07ba20dca5b918501fe216438b878f01aa050c3c1911b118a074c1e98c1901760c942cd8c0d099a308c239919926e622b49e886bf031501de02c803300c62b6c2c783ed045e0f7456d8bfd165e0404546918500ee1e3c3c180f480c700cc02c83ed17fa08bc56d858f00c6281446d8783107a027e41a8c0c80c7016401983ed045e2ff40fd829700c630c404f8a8d172602cc5f483bd1e11027e02c8bfd07da08bc14b81fb02fa027c08286cb17d22db41dd816880c7016401983ed03f62b6c1178bfd131a262c1ee953129422a345f48077019a481c5b6403380c601641f6822f021200cc0de802f0b1e1cf43f48bfb02762cb2019c10907da08bc01983dd017a10e458280d50b1604840308ac115261d9c55d4121960a048458a89df0d6a2f42090c719052e54fc3f0878911b626d430d89da82130fb4117803300b2080408081db005e0f7406a858b0e7a2b745fd8b2d149e0fec38c880f0fc21e243ca81d3278e49fa080c201087602a620794c480c702a40318101006605f40fc880901aa162c1f6822f00b200bc38c8109037a075c3f441098e3200cc0fc83ed045e01640178b790e7a2b744c28be72a7e449436e911b1c62307a031c0a9006605f402c802f07da07e420390cd045e45fc04f8109219636340f9858300c605fc39e8add17f6305438c83fb14b902a601980a902422bbc01982a9211607e40d0837d02690486090803282671cf45f341018e7a2fea019c03307ba0fb41178133160a07240808ac1162a163c0df917d0eea1cf442c878f01aa2fec0a187832a7a4f6c5f8410187ba0fb4117813303922c1438c873d02020774a5b8b2c82032a4c14b810083bb1c641f6822f07ba01dc903953f296e1f745858ae50f922e020e4cb0514d2289c52f87190ecd04ce1f6822f00b200bc099875f07ba1c640de858f03821cf45f3953f0dba1f8488d8789110a236c0e9951f140202ec60f81fb07cd06f60178adc82670fb411781490a8206f45e881c913be250c09941c997a20fb411781fb019a04ce0998b44837b0fb411781490a82072455d83f7052e07744d4831f12862a7c9038643037a0dec20888511f8e489c34a41dd87da08bc14b81fb026a06f41bd831d153e04b6321812c83930fb411783dd0b1e070403b81350392074c0e888f10be5072638c893e826b07ec14b8134829329a452f8a1707f61c6436e81490b1e1f8488d8789110a547c3948a7f0cfa231446d8a79133e26620c5c51d21dd055639e8a8a8203070c8be9191015500ce019873d15162b5c1f6858f17f608bc38c83fb052e54fca5b87e1165a1e2420388db02aa07ec500403395de04040199509145600bc2ce805b0316104479181bd052e365a0c5c2a90dce062c1d883ad06660dc41b68335240e1c3c38685170a3218f41f4850f0026207c14f81c921660ada019c0330203542406a805b0dce01641ee810107e2062c1d68371240e0c74291410183d61c6414b81dd1526289c49f810083bb1c640e180ab0fc2446c3ca888524fe0774183838e83df2a4c0a68a268067542406a805b07ba00cc1f88411037a0a5c0f5cac1162a1dd453441bd85523c1409b837b240e30da03cc079158100cea8480d505521b9ca8e818b00660eb40de833514d223240b293370df1062e28f818b227e1bdc772837104a20ea20ded50905521b9c1d883ad06e20db419a92070e1a18dc31e83e90a1e1edc00480130cda110c14f8d310bfe0aac27581951b11016e15486e70312101ca7d950900660ec41b8836d066a1c1406a92070e1a137c31b863d07d2143c84180090026016c0fa8443053e06f41c882b70e4e19b4348930b03de0c7c4d493df13d207ac4f841ef92d63dcc15a8fd083db151c1e293a683c719dc06b866683b745fc216412182fa04820ebc1ed2a7d071e40d8b550e9903e633b93c501f22e3a05ec0bd08750226044822c83430aa40e381d70c86215ca6f909705521dc40d086ce80731bac01c41d7a7021c341be8d28838f154c9158ae3036105fe9b9908327ba242a084c3a907620dbc694406380ae040c031810882cb1a6434d8637115905560e38f0c826f0aa478292270da904d6903870d227e2d4c36589230d2222dc7824133a40e190c1bd812c8243014c8d486e706fa0dc409987e282135474a5a83b08153229c2a9817d03f20fb41178ac112b6257489d89df0152078a07ac1c1118a07444788c18817b104402983710c3d027e203808701e901de35786c518de035202ec07317d90166017805900ee017447f897f10c9017603b80590872035462a837b06fa22d4a5c83ed005e14d42c5809f11fe219402e890511be24f44a893ed09b21f9c9f888a3284e0804891405d826a1b8c91f8c9b0aa602f492b9331082208bc02e94ea817b04d464d88b50dc648fc5a994b907ba0804a6290d507e208bc0b880bd0212048446741098382077433c8770817b0484572409f801e004443240679d7e4044275901280bb1a4415b40598212019c47f8059026e) (ReplayFast.packedGroup 6 0x4143fb808d246a238423893c50286040c4398517147a0354025849502da07140ac82550522189c1018c211816057c60b4203986a253a0b3c5af0ebd04160e082490e32262c6188873092a035207fc1f9049603f45bc817d218e16b42d785532116229c3299053043615e40408ee5007e05fc227810501b221cc65e892081b31acc0b680d9146607142ce869d0d3218f407f41598b5a172c2ea85d7047e1c8406c859d2599040e004801502b102562eb85c5040501dea52806580ee01942058507017202542a0821f166e4b6439b86e902ce0914344824700fe0354081825917a22fc447e90fd299d0966576881305c1091e5fd8aed102613445ee424593be204c4ed41678cfa02e459b85af13ae1a245d88937177e016c59a87bd045e2dfc59d410395361ba4297851d0b3609149898331027a059c42f93190206471498484a2848b147437487ba847b016c11741ad880e0b7202dc1eb00b504ce0998be882ab1cf460f4065812a087c2c78065035a08f40aa824517a205d41da8d9317d90916576881309b22f5211ec5af047a1cf49608aed09b2303211ecbfb12a62bb20aac14b0b1e01a406a823d02aa2fb211ec5410b1e070457683e12686136418286af240e2d3a0d6c58f0b5e1fa44ef8a05038244c440983e10e320fec3c089db0fb2101c0c481ad07ad019604a8541043e01dc4eb818317622f2c49c893707f601945d689431676481c11e854b10d108f635780d5029a338c11bc4d91769019603b821f13ae0254203818900d21b9c06a816b176a0ec40a6806f09b2355c67187f900c9029e03480d4812b29a404a80770172102c59b86ab0a0e08dc54581e514bd02565348237014e2a3410f899914be45c43f088430129029e053943900d3062420385ad0a961b9c37b80690761029e534823701aa087c0a8858f1332029c632423780ee296210fc7fb043d08ce1f28000843f01dc5c98233046e087c5f4881317f9087e0fd80fd0296150410f88fd0dba204c3bb877917e622043c184010cfe1ca44589144843f2f445ef821f15d908de1198b93151a01dc0fd80fd14fe29a452f867f129d08ce03b8bcb00ee2e4c0fd80fd177e2ec438c8bad14b2163c10e888b108646ac116c4cd1769060ea538bc881fb03f4296818308c103f607e90c714a5087636e84012a65086e9a2824f09c203a20f1c6770459055626c806f106a338c41f86af0ffe1dec4bb870c829300cc33b80d70e9a02c434e82ef26da0af2058c54b09c2078c520887d0b3603fc8388b5a80ef02c40a48033044a163c0318077151a2fa40ba803b18620ef464f81fb04b101de0318149006602c4112858f0b5e08cc1f8803b02aa01dc3f4873d193e2fec5f381e90e321b7410e951f0e52086c60f867d060e50f460a8c09299e01bc68e421d955e222a10dc7192a3e1ca460f867d287a3054604806f04350556058814900c6055401dc22700662924321833f18ae23dc2ea86e506ea00ec005821c846719240a4c149045e00cc524823713be02fc18f823d17d905261178033044a052454640b1816209142c7823104661924203840b17d2091c0ba824b04b328146c98c0c849700cc5244233951a231c464840b042108c601985cd1261044e33a8c7e8163096c122825907e2101c131854102261cf412580b103d2327a089cb4517a2250c4ef40b18a82070438c811313862cf436e826916b2291c0a1814d0162035411882330a961b14220850284d32d3c12e883b101a2204222872916c219f4a1e41138a82044c03689430642025c5ea84d91b15044e4ed8175022627a2131c259080e096c122858f1472266452f83210486098c53c8269106a29ca134c8470ed626ac5394263933228e433b8a73012e01c46b882618b8e2d4c34a425b80ee091212cc6490489093644982bf09d6378a125cbe71402250c5b5424797d20ee45b64245845e072412282470066101c2058be916da2ff41dc831d07c63fda123c40b1519091611782470392101c01982450066292411b89de848f08bc0a4c1c9080e0522122c541046e2f444a18b448437533c9a3821a847b09749a393d6846f16bc02d422d8c6a1e0c0e789b91235086e26b93408197102c20680cb065508560238236841b18ec62f420380664d7a0fbc033120507d60198a44809f0ef402741f38b2e0ce20f5c03317390776019937c83b700cc3a541d78066459a0e6c02f08390726019841481cb1b8407241bd80660e120d2c033071106860198382831700cc1c0417f80660fba0b4c0331fd505664528166827f00cc09f413ba0f615ea09bc257113d04d60198244824300cc4b9410989ce2282082c03f034903fe293837681eb102419e40e98dca2a9a066c033196902f63a8875881670eec5b240b18066050c0a683890d8a035203bc1fb193d018e01989c880b70f8c00040598cfe4582019c02f00b200cc6178bf90e322b541f6822f07ba0fec14b953f0fbe1f8488d87af0f12221402d89ff017e0c7c169866314ba236c0e68c130b12164c0a180d52a7a30b460386d701621ca460e867d233241748f5943c80b700bc02c8033185e2fe438c83ed045e2b54a9f911b110a1f843ca829707f6016c59594b724fe49845448513017a0c1c394405b83f600bc02c8033185e2fe438c83ed045e2b54a9f911b110a018c36b86dd185a016c5f2406387f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c01b89df006614d432981c907e229a403c81730eaa4b443578791240e1dec5a2805d033500de0328b14806b02e42d586e3117e154c62a8c9b28ea4934342869102120712003c089006a03c406a85350d9a001c05c8b37014a00dc12f80b911fe2cdc2d7805b126e2eb4117921f0f221dec3e492151a1a296459d8201011a209c231922b21d2507439940a597922f9c0a883e107e62362003c1c10a6a137c2c7859f030605441f0934322ae4cd437887810f0a1e0c3c5898713061c641fe87d9103620f42b581bb07b22e8c0c984ef252211fc60483290c9a02940bb84ab085e001a044c03501e20354032810301722cdc0448b01092a2c2a044c065165900d601a8133006603c40e080d50a6a137c2c785af011216ac329816d00b608bc1188a0103ae276c8a581070f1e1e4422386350f9234344e1822702420334a2181ab03464d743748530811300d407885af0fd216bc100816c806b04cc07880d500ca16bc01a8089028f08240b6408981aa14d42c785af03ae016c117814703ae4f8c01980d5082a0fc411892610f1e1e4431a877b0f92078c52f8d0d14720224113812112de03320f1c14d0eaa1bf498d414783822a2c5f3814d243e1e3c97681e3182900d62d7805b287200d4618814d00661d5437e929521f104ce01980f101aa019409981470ca626d20a3c065136a070403285af03ae016c1178b2d144e2c2c90a83bd02ea25243bc921708521e0c3a681cf090a2c82099c0f1020701943ae40f181aa14d409980f1028e154c77281030b561b8c45f8c551232326ca3a88b511fe1a2434886af02124d0c0f78557038907be4e889d308de27520edc55f20da1dfa081c14701e204cc0e080d50a6a163c2d781db03de05441f0915700021e043c2817f1b0e206c90f84ef13b62f5421481030e9a2f620f7c0650202275a0edc0d50a6a014c01186af2686275a0a3c0f1026603540a3850707e202e459b88bf0d12076c0a883e127c62e8a0edc3f114b22efc116857c828f03c409980d5028e275c4cc83e1059e28120a3c0d5026603c42d7814700020f841f18a59006a2f2a0a3c1c10a6a163c1ee817f0552051c0a8934322ae1abc3c087850f06481c3bd881b107a13bc94884290e9a076c5468b6d02e60efc88641db8382137c2c7859f0e3200d43f5847f14f1051e52c82cf179503c609980d5006603c4329814711fe22a4432414780ca16bc0a381d580b608bc0e8c40f0c91051e2a98ee50066194c0e085350b1e16bc37381810aba014c8d486af0d7a189c02d88ab045e2d6c14c864913d20fc40a3929126d6338c41f81430ffe50243f14147899a1a6434189f881e300cc09981c101aa14d403285af03b6051c2d588ff08a20fc4204805b045e10749f1820924c2083c0a4878f0f2218d43bd81c7029a246c97680f10335071e539826d14f106c65ea826d17b1057e20781c8828f01942d78147020b08240824147806604cc06a85af03920fc402d822f08a608c421e8147151a303438f8c18828f070438c803514e629e4269826d0856157c289883b1b0e22040ef8729060e403a099c0d50a6a01942d78133028e154c772815f036216ac37188bf18aa246464d947511fe3e9c34486910212108436884c50bc207144d69499135d07162a98653040202040bf813b01a603845a641b1828e019429a815f0382137c2c7859f165e26d45808b0b0e32194c0a883e122e2253c0bf87dd0fc219f440d87891052290427781d509022c820afc43b00a6080435793431359051e0e080650b5e2c0458d89b5144e0f848ab810300021e1459081c702fd04ee9c28265036104ce06a803300ca16bc02d822f136a194c0f78913122a08d458d81490c122c82074c3e5045d032652f91311759028e0328b01028e289a043c033010e08041a98827047604ea01ac3fd0e32070429a84df0b1e167c0a6921102e615f43c7879125da1e0c31a88250ef6073c48d80a3033600d422c80c90ec2424448785f50861008e2a98201010234442ae94f90dce432400d800d0046050443d80e904a1040e0a8860881b33b9419f4077970648b2032c06503f2107c03280d900ee059c2a988a71dca52340818bb103f225745e892c702b22d12081c1f90066107206cc5af00ca07e40b6807702fa036437a94a702660c9c1db849501aa15348bb94ca81b3040c618810300ca07e42d781c507c2106c1f8816d00ee163c2a9908b114e10847728143291a31943c087830fb220f406c815f04ba2f5c19383d3252e3c6a06cc1c500ca07e42d783e1000205fc0b680d88207071403b806503f205f42c781030266391c5c3814322520352081c5af00ca07e40b681c507c200040bf80d900ee163c845815f028631947238783107a09745ea40d980ca07e403b85af16f203f408180ff01b225942668970838b01940fc85af02da070403b858f030624dc02d85532116229c1178ee502861074a46841b07ba0fc40e887810fb222040e2893b175e03644eb8a0b22da2cea06cd08b114e00fc2a98ee503f205f42d690c701fa21cc65780d90211071638c80ab175a1b74394830d05f63bda0b6cc9f0479057e21088a70aa63b94a4689d713b622ac0ac89c32932277a0acc6431252282a082c033193e000411783e313bd040e032816700ee04cc125818303f203f45bc817d218e16bc20e83dd02fe) (ReplayFast.packedGroup 6 0x16ac05c8dcb0dc6005c92689550969038603d8079037e021c2c780f0813f05cc3c6407b80f20084043807b013e02e459b810902064b9c070409f80f601e40e2808680f701e40108087000e166c032807b0b5602e400b88bf0dc631546e5924d0cfa1b04317897080f716bc01080070a9601e4043810b00f60584072810907c2000407480e10b1e487c04d8d870e3220ec04f40e184d62f5203dc07b07c216bc032810b0412163c20d83f12912212203dca5917962ed42a0817307fa078a03cc065162a008404380070b3601942c78b0107c201e43ae8b2d01722cdc29f80a3161604cc1f98327076e16c441d883d0f8a1f643c1839307a6319417a814303223fca03cc5af0042008c0328b0107c2245448981c1010e001c2cd858f0a9619dc58d883509b220ec41e8aed0fb21e0c5138c6503a612d40a180bb165e1bcc8cc917108522c94585943124050086043810b000e01942d780e1020a01ec4ad816717f614fc03c8021020d01e6043810500f6001c2d78065021603840768bfb14d205cc03c933c80f7041404385af00ca001c08580e10b36016c1178677020614fc39e814700f614040b186490d7e05a41f88151170a06ac5f484d907a905460a3800702c605a404385af00ca042c0708105004207120a3c0870b5e01940858146820b021c2d78065000e042c07080330b1e01743ae8b2d162a244c48a867703ae14fc0e08133161616c41f98b1b107620fc3ec880d0f521dec0d192cf15ca289c97f822702c62c940c582eb089212c419282950aca0f6a081c26b181103862cd81512a5621ba058c5ab02d210243778c690b6e462444186250d16113a043c00700ca02c404380e1136a277c45488ab13ae040c05c8b37096a276c9738a008207038405880070b5e021c4ef89d707c2000403289b502c2153427087e9140a1c64072809b13b606048d486e70dee10ec4e194b1082209bc93c40e983021b9c88486f70876104430f92790ea640640db40e18b5e021c01180b10402035e06b86770e9a29045c793eb214a0382043c007016215342cd85af0b7201ec2808163010e1afc0b487e9166a277c02d8a41045d02c62c780e90162040c4ef899913ae03ac2848a051282276a00bcc4d01721b8c59b924d002d040e2d780230cee001c2cd80d70e9a290423a875b0d3a466421b81030c8a0574082816682bb1d3421b80d709f619dc34e859b08ea2904229905905da084c144821108224f12082c1ab030650e405284cd15d9040e50c90a520b20bb2011c17f0046040a058c0e900ca16bc08281bf000e16bc058822f00b629a44ae895b0a8205440b38bfb03ae2f449f686d9077a45545a292ff0535054643e95090d8a54f490381f501ca05741a040b18066035c11a92e111de19dc3a684fb0162089c34e875b29a103a6003859b00ca16bc5138b15136a03a458083e115da00040bf80d70cee46640c340e98066114c02e4093840244e48958af3179500862db854d09c231a4312872300f649ba00bc8bf0d0a1b8c43e85ab0b36024c00b8021031a113c1aa4093917e152c36093152839022600a81d8804703a4000400781aa008c0a88343000e14d4032858f012607bc05c8b370406072c0444203868654549a18b148127035401181510686001c2c7809303de02e43718507249a0fc40e58a3e83df024c0df80d500460544003858f01e2072e1f08220812703540118151000e01942c78b15012631920aac23727d9008e003806500462ec4580810984d62ed2052c1551845008e08480a5000e035429a8023020f2f449f6807989b22fb2011c1cb11fe04240528079000e035429a84df0b1e16bc02d822f0c920fc4392927d04d62ce43c78635004621946048bd518062ffca23810683c7136410741cb821202940df800700ca163c2d7840f0c9208bc02d80f08213029400385af02121024a16867d0c5e1924344822f00b62fca084c0a5000e04240b381c584d606ae604873d1819042605281bf00f2001c06a858f0b5e154c2ae805303ce1af477280f100b608bc11a864918d60fc451a82990e4a09ac60186830d3103c65fe88b317d9029603c800701aa14d4032858f00ba245448980f1161607440848b2d193e08c40999291107a20fc31a87a9163602940d1c3bb0642090c140419395ca0eec0bbc32112f904ce26c8b1a8213019443840f181e206042d780330002001c06a80650b1e1d742a980530dee1abc58d8ae5106a1364190884719c61dac0e540f188121922052cae5044e025409080cd21ee510c9ae81ab03521ba46304079800e035429a80a5037e01e452c817301e2456c08480ed239104260a6878f0f221e0c3bd897a820708bc02d8bb081e320fc3bd883d0f0620ec6c381bf029a05cc8e49519039d02960328b0100f301e40034037965a289c01b8b0b02ea1ddc36c8243073101e601985af00ca042c44c405d80ca16bc117805b162900de596816f144d008e10c82130241001e06a8007006e008c02e80b9166e01e4044c53517622fec5e886b102f20ffc575407980460174003803713be141c47f80d500f200d462a89190aad01e61f88bb112c629a202ec02301aa001c01b805d13be00cc0eb865317f629a497b8bd08047001c0b38079000e00dc4ef80d5176205445fe8b9114d2194c01194c507ba2f441f888d880f3001c0b3805d81aa)) (q (ReplayFast.packedGroup 6 0x3c109821725c2037433b82ea819348440b991f68167101c20c40b197f230bc5f28bc7215e2a22055c77707ee1b7407d40a3800a2b7204dd2c117ed024e2048adc81132b7405c86ab0e6e1a1455d8ac1026e2b041938ab4810f000403dcbf907c22f1a03ccbf907e62f9203bc6770b32126c34c875b0cb22d72035c0ed22da0c8459f8e4480bb50fc3944039880a4ff2011cabb13522b6c4a18a16802f29cc0948a7e800f151c5f283ff27f900160028065000e0084035803900ba008c585854d16020f84596853f002e2c840e0858f00f201dc4da407987e60c9c596853f16422c6c26985b110761f1482580b302e211c45724023800a019402e8021004501ae02e80050072008403280230145017602e800702c61534032800500f22c2c0198021165a14fc48a8913002e2c8401c84e10e7a2cbc2d58653136a48b441e8783118a08bc0c9822703ba07dc35f8015001a05ec988813f237e2dc42b6829880bb01940028079161600845968017164200e42c78a2707e6017429f806b153216c2035c83b107e1f143bd804f19ae0904121806b1aca2b9203cc00500ca00840eb875c800b00e400b8005010e026c29f808900f202ac973815513ad01e600b8039000a021c04d808900f60fd4973807880f701ec100801700720014043809b0112001c2c7853f0a9a2eb45ea83e107f2134c13694bf0b6205c40a1883f08e206cc3ff8b3d00d618a4232408997764b9c5ec4087800a00e40e080171282021c29f873d179630641f0808900ee2812044c017000a250401c858f010e1cf460c853f00f6008400380930f0606ac41e90f2810f00144a080390382008400b85af182a2f2461883e107fa021c3f48cfb0f021e0c6c3883d24c2142c9164087804200145e48017182a01ec01c80070b1e0804604912b0a7a134c0a185bb0b61001603d8039002e16bc019800500b6194c117864907e2021c29f8089015605e4136820f09ae27a2055cb3913b502264f8826b17fd021e2d7803900b608bc32483f1000a008400b8c1501122f9a002c07b000e00e401085af22fe001410081c50fd101ee01c8021002e163c03d80b112820324068853f0b62021c05584d325ce2ed2043c08717b103465458bc910262f9a064c58f107620f46c38783243e0322058c065030650e41f081731d8e0f0c06840aba7c60fe40d8407b816216bc01c805b045e02ac9f1807b0066005c20a83f124c209b43c8877b0f9206c45398cd7009e343403582411aca2d3a058c5af0072016c11780ab00f6005c5ec8a7907ea487c3c8877b0f92343466b804f069e2d62055c07b0e7a00cc010801703ae30645468173082a0fc4055407b8072008400b8c15151605cc0588be707ea01ea058c021151605cc00b8c150072075c61883fd015709b40d5409b8072008400b8c1517ce0fd4044c17900f709b46044039802e019458a8bf100722f440bc807a807300e4010894102cd00e60108bfb0a7e019458a801717e200cc044803917a2194ca0189de8113019458a801717e229a40b9803917a201ee1ff807a807300840eb8166804725043ae400582c615348c4818109c216ac36f84090b6e00e46248005034a1b1c0584021800e01940108da501722cdc0118913122a2c5425a80a28047001c0108da5017248cc33e86e3002e23fc9268023096a2a044b6402380421b8c0038da501724934011850707e22cdc00b858f27c60224930878f0f06032404384c9177e142453f40898042001c6d280b9166e141c1f893e3002e15f40e340879776142453c4023800e00846d2850707e202e459b801717e22f440bc807a8043005c0328021162a2ff45f8802317a205e4201807b84da2fb2011c06500422c540df801717e2163c0118bb117da14f426985b1107620f46c38783100629a421d820101e2277a013c753211e02240db4023aa12001a010c007002e00840118027087201ec60c8be907ea05e41368c0c80f70ff438c807b07c2026c5ec871907fa07042c781b101562f5203dcbbb175a01e60bc80e8804f008c0108017004e01e45e58a8d0a122fa203cd3e30b1e0ff4043926104da1e3c3c1911b019245c45da4027804201942d781d480470084003854b002e01942d78b21165e244c48a8b0b004e10e40728ee500462c0414c894f0cfa1a62013c0651616001c51380a30d8a481c572802716350086003854b002e16bca8480e500f603840108bcb07c201e40004021802e16bc003950900f603842a586e70e26189c07283fd0e321bdc21d82010206041407583e100420002075c4d70b1e2ed459d826d106a01c407541058402001ca84858f0b5e27a44eb853d09a60f842d88001107610443ec89cd0c3d040e2c789f116b22ffc29e84d9106a01c410780eb92f220fa070c0072a12038460c8bcb151a1f0460640e18b1e0ff404380e102e603ac074c26d176903862c780870e320ff40e08a59038e29cc1f080ab8a16144c26985b11076361c3ec888103be02ac1888728810f2eec0758a7880f7001c07295090a96005c03285af16422c041f08b1b0002134c5768a2700f310ec1008021882203a41d1861e802f001c032859b010e008403c81bf00f6005c07085ab0172372c5d8895b17f614fc59b8bd10db20edc9f6915509a22d1497f8bf2802f01ec03c8021010e001c03280e1017248cc33e862f0b36) (q (ReplayFast.packedGroup 6 0x40e55a8005178d03460fc80cb000a2cac0828bc681972aec56b8ab515264b9c56040c995aa258c54440c1a6b20a9c525403f834a06841cb83a1073e0e7401f9400816b327c102822703ee02ce0068015012228f204ac00f044e025464f8205297a04d4055d35723ce28f204dc5a50c0a2172034c069001d01ae19d94a30f7d01a637185628047062420383ad0c8601a40119206806f46a401b84110c3e0ec43a98287231100de0c0925320f60a1c3854027881607c2011d08f15520034854400f80d6008c01b8a9f1386009c10281ff14722b9406e8b6d168a026c5b58ba7001e2d645a7882301a9026e54f808991f6082a01bc02300d62a7c4e18b3d004e00bc10281ff082a28e457283f102ea49843c8877b006e2dac5d3800f16b203540a68b7a806f4b3c5a74027804604a2007cba7005e003c05580d0804701ac0118027005e08140ff8037082a03741f8919d01aa01dc044809b136a2c5459088231635026e0a6802f037e4b443aa8f250f1e1abc37e878316e628048978c148113289c4cc8a79037e03b419080c102461354539407187f2277a01bc027005e105403581ff081e009c017841507e201ac0ff82050b4e008c038919d01aa05340448b0b136a0ee40bb854f006d02269688f250a5213c42bf407180d6009c0178415279624ac0ff82050b4e29a452f8a27133225a41908103048631f45458e4d0a9e4d12036c4d508cd009e011806b004e0824032807100da101c20a864907ba01a406a8593151227fc5fc8a87178d01b6011806b004e082403285ad15122f944ff806d077202246178321048604dc4a1408980d60824205809700f23642038c02300d6009c104806500e2101c54489ff185a01b41e28bf90382032c6178649292e01ec0a58305217a05bc2c4890901761df433b8801233230748a08c0680e3008c0358027041201945448be513fe30b403686d919ae1ddc3e280710c920fc4059407197f22f945e380790f55009e011806b0552063c064838b000a02240cb86f50aa6014c8d48ee50d5e189c0138343046a4d8c35e8c6b01aa0a644ff8741180e0c84448888f00e221d43e88831079602d47ff4027800a021c20880268113008c06480050302022403581f90fd2026c6178b2b185a0ff438c86d7021208c493e87910f2e1ffc44687292a3e19f460e812501aa13842a68aa30c8a1a6a092cc07108a29046094109800a30bc61681f91656026c1fe87e9010e2f1c20883c106423fe2064c08900d607e4011800517f22f946178b2b243e1e3c88d917103a22f1a044c06b03f2008c06e800511fe02242a981330002003c8c3807a811300144ff8be517f230b40818b2a804701ac15480890dea008c2d7802f040a025c4d48a170e8201b444783210fca360c6c283bf07d502ae2a78ee51742024e072829880470324044806b1352008c1ee803308222ad404980270412285c04b806900da0efc06a816b029e354a049cab51352024c0fc8a1715822b6c56a80ab1575024e55a8adb15262b040498aba804726a420a83f1004627245498ad5158e03b4190807109b207840924023819204240118ad4826f14cc0dc41098112032403581f913522b6c5498ad515761b7458b8f0f1b0e0ecc41d8ab508722b1c94680d48193037404486e30212153c3898cc900d607fc10281330b564b2c00790850c62461c2ed80c8821301ac0448109026700cc2088506821301ac0848127844a0822084c08918aa326c00788ff210a53cc43285db0d2203263068c7e811301ac0448add040a07fc50b8ad7158226a454980c9024d022606e808900d607fc102810902660fc409b93cb125604ec0a38ab915660ee41908e60828f4b7c67b87771b0e1f1442e80b3151d04ee55f8a91078a0c840768e60826f284450a8a0f0206281a099c089005e1052044c06b01ba04cc0198411011104ce06e822502122a4c56b8ac102062aea013c5530302187c0138052824f2a5456c832d1585008e50b8541004504264d1899d1342269c0e1810880d704cc0358127000a10740178a89012e27fc03683211ab9049e035841d006626a450b8ab500da0efc1b340dd83ae2502035c1cd02520734035843b00d6037420e800517f207045f28033178e2fe41ee85530486092438c8c2f08423e8a06ecabb00d6154c20e8033156a2b041d983270842526468b821a81270ecc06e40758aa604ec386870f172e48aa035c07500d6106c20481cd0fed01d60e6806b0126106c204807515b9024e035841b0812024c0028bf913fe30bc190816d1e3a0f04a4b406b839a01ac0938ae5153e001448f891d1fa61fda093c127000a2f940938005185a049c03583bb000a106c90781371656102c3f48321048605b40dc854d0d9a4ef479e4137a582102c588412780d62b740938a9280d701ac099c1cd02532d9c0028a9e80d707340354075800a30b2035c075025200145f1806b13f904a64d3806b157101d603a8005193e27fc08983211e39044e1e093a282131b642fb4075993e088c03a8f1c820b30b40828bf8820f17341158112815702ac7894105a5ce2f92081cd0d01da1f2a07dcbe30a122ca2078cac115ae054c55d40eb8a122caa06ec71901b903a6443821c81c32fdc5e78d5b1621037636e81a68133150455d8adb01322a4a068c1f305e502ce121804e803b00bc059400f803a) (ReplayFast.packedGroup 6 0x13c034800d00da001c0078c2d178e30bc5448a370a8e006c01c80531655006e03480b0801f001c036804f00d20034100841b07e230b44bf8981178e30bc5b38c0707821b5c3148853184e2aac00d818117f221cc38c800f01ae307483b8c12803702a4006400f803603dc5a6400780da013c034800d0ff603d4094800f00e203840e080771512001c07d4077801e2bf45d591550db22f12038c0f500d201b400687fb009e04a4007807b0402194c0388c2d178e2f945fc8b2b1a024bbc07386da80e30984173813080db0014027c04f00d30034031c2070399014e0fd81ac809f2b7407a800d0ff6032a01fc7550dfa3c92013c2270106009a01dcb93001900de0df921925a100b60df814b080a0efc4264027864a0ccc1ed80d32761001e0038b2a804b3fdc380900680472104127401d844e01c200ac791044e01fa007c113178a0ecc5f1400d801e003400a89cb002a00340078069004500560068023001e005400e81cd03fe192420782271b4a02cc05581f6803b0054006800f0076008a00ac027001b008c007800d003a00543248409233a00cc0838227007e01dc0668a55018100760068023233a025200ac02300a60036011800d006e003400e800f0046089c0198181000a2fe44bf89ff130230b464f80630c922cac2048c2f24fa1b5c3c787970c6a2234a8f8107183a301c2a1801509c215340b18aa3011607740c580850d7e0ccc01285e305320a741754015844e03540668593024206a41ce8d64801b0074011800d193e192410481e907e200145fc840b13fe30b45f28a89185e4b0c1de8719180e4b3c3bb87c51102013c3948301062a3982006c01d001e008c1138235193e19240fc83f1000a2fe44bf89ff130230b45f28b2b0db205e490f878f0f2218d43e4802d09c215340b181dd031607dc36386bf064a0054006817b073609046038b710a864c7c30c8c1d0bc60a643418b9b027e4dd4a1e402d8db2089c06a85930a720484192839b04822dc46b281a902690076011800f003a00b40368143139602d2036c02d039a081450b81ff15262b04011864907e221743c8877b02e626a435b8ac6805b0074011800f005a01a6a858036805b2b5400e89a90046003c55d802d0077327c01d8208805b2b0421c8ac701aa136464f864903f20fc46388a92803b2b044d4802315ae00b4034801d152624bc50b85470c920fc4204885d15b61e443cb80610dae1ffc44687292a3e19f456789ed233a1a6c5638acb27c2189c037806c80d300b456b8ac1001e008c1138abb0db201a450b8547077a05d464f864903fe0fc454981c310ba48343c8814300ff1f24038d113031501a6497802c80a7081464f4037993e018c104402d804600cc0168add024e327a016cad715aa14fc56089a911ea23cc011800f193e19240fc83f115262b7459c8acb25fe2b1c3e38ace804f008c007855301b1008e0078023005e009c0e681ff082a00b44e5840e805b008c0348027805a008c0138037003a014c52c8bc917622c044a080891795014e0118037003a00b40298b2d162a07040384053804600b4017805300fe052c0b9841507e2258c9688b7b01aa1e442a4877b20be0bf460a407f805a06fc0118027151629a4038c3e1266a082a029c027005a28044cc83c300e21dca01bc027005a008c01b8a59175a2f245d88053160207fc0e64053877a0fd4792820a806f00dc0178415083a0fc40ff8a2716162cb458a814b02ea219a01bc02f27c600dc20a83f124c21e443bd80530296027c17e8c0880a7297c54592e714d100de4cc89db0a12277a016c023005e003c4d48ab5158224bc50b802d039a07fc20a8a9307e205cc42e87910ef600dc4e58aba806f0ed48878ac6805b2b5c55a8023004e285c03f820a804f24bc011c027006e028c0118ad5178e27fc03d8bf9185e2a240e08719005a1b9c60380531656062420383ad064a0fec0dd87e10f12455c0534053a422415404f402d8146008c56a807b178e00dc5448c2f17f2009c0078c2d0786014c203841b031206145e38ad51512052c4c089ff12fe0fec7fc8ecb027a0cc40168141075a0ea437582990d3a0a1c603806f1b2100b60128641008a364408c8e1e8047028c01b8027001e00144d48adb156a2b0450b8061010e1b9c0168023152500b62a083fd038648440b9878f0f22446c3bd802d2185021e00280a315b9014e54483c30a8e2b544ff820916563c742f48119021e1fc201bc027001e060405180d115aa27fc04380eb0dce014c2a9803681d72b5403d94a516562fe46178c2d0dae0ff438c81c124fa1e3c3cb8783111a33ec3948c130cfa2902068c0052a162b72051c941004f003c0688027016200140518abb15b62ad45608a17064e1b7403083f7076a02643d592070f92528c443879f202a3fcc39481e9060e39a2058c0b115a9009e0688105004e04240028bc717ca2fe40758a88821326a455d8ad5156a2b0450b8a93158e15041da80ed13c10416081810508161aac084800517ca30b45fc80790a21042655d8ad703ca2b02068c00f01a20424002898102b1042608480d181a22b740028bc717ca30b45fc8087185e041424a83b7064e45c41fb894f03f205f406a87dd0a9a1f240da839312660672084c553001e23cc47a886881a3003ca3a810301a2107c082c109020a2caa084c0050195)))) (q (q (ReplayFast.packedGroup 6 0x29e154865e81470aa4959409f8552489204dc2a9270502661548856812f0aa4955409585524cca049c2a9197d02461549086811b0aa4851408b855208fa044c2a90475021e154867a810b0aa40714075800e08bc2818074810701dc0028ad68103020470482ad1be9020616282b91f8101fe03f807980f20b141568d3880ff020416282b900fd02063e782ad1bee06546dc407f9f860654756407b9c2a0ae47e640799a760ae46bd407797ee0f8c569407581aa019e03a8067058a0b1c7198e3709d63702033c06705a225aa03acd1f068e0b2476c903909d640fa039d4391511004600882d880e30044995406d802228d2035c0110d8101a60088b5a80c30044456405f802243ea02bc0111071014e00892fe809f00442f1403f9832018c39e8c128077080401cc007045e07ac20e4035855a359a010cab707c62f3a00fc0070e210066003867a8023001c1178019005e00442ee85d1003e469c103874f059a16648e68c4b0cf61fd200fc007003200bc02b84270bba10942e8801f0f3219ec06f82b0803f00d4969801f06c9006600c8057084e10944c4928f0c1d007e095874e803300647078020803323a42ee8007003e0a8c00880db007e00ec2ee8007003e0a8c01c80110ba2072411f80190c8642a200cc0390022176400c808f04a235bc00c85d904a2004401c808f059a1a4464785e4807f1774003801f0546004406d822f007217642e88019080e09543a781e90122323411d87708077001c11780110ba20ac415b8033047d00e601c91bb004323d40108980807307e447440358846109ca9b402d85be468a00dc005000e006c0bf8414803700b400d8a930b5e23d44798007045e0fc42048add02fe2b04a8586f7240e190c00083df0386285c563854b0d5e2ad40b980d503b61af45748acb02ca133441c8687159d00b600d8a930b5e23d44798007045e2a7c01383f108122b6c56e817f1582018414b800107be070c5638ab50a7a542406a84df0b1622cc4d48101142e05cc42e809b00e620dc3c7879108d2134c266911b0c6a1dec5658acf07b6066c9b98325028604840de908d042a28ec8704027882a0076003817e8037101ca5081fb03f226a450b8ac700de007454f80970036360c1df81c9156900762d794a103f626a400e8ac709b207e450b8407082a1bdc90380330a961abc55a946101a9006e003831d045d00566e48dcf057e370a007cc8b16de0aea006c5410a7a284a003c007046a00cc034800d001e2b544bf8981002a0724329824b07e22a245958c0725a21e3c31a801b2a1203540a4814d1a0e304a00dc00f001a01a456a8007002a07241f8824b165600cc3298a8925a21e443bd8173180e2f94011801b16cd008e2a28198802b01a4007800d185a26044bf8ad5000e00cc00a80dd082630bc59586d7037e10145fc82310e320d4c544917d02e600fc3c787910f2e309c88d877b111a1ca433e8c070d321a6c0f6866f0fee089c0138639226a068200ac00d00d2003c6168ad5000e2f9436c8bf900f207041a98c9f151207ec0ba8547077a2cac8aa920d230a2d9c0a18014803b037456e401b8036001a007c007001a092c00280070066003400781c907e2194c11a88f311ea2a4c50b8ac7158221746c3883b0046542400e40238046057c0034023800e003400781c907e200cc3298a1715262b0442e8d87107623d44798ac7046a369400ec14901aa157c565401b844e04b2007c007006601a4006800515822a4c56b81c30a7e2b741a9841503ae285c9f183f1157645f41de86d90f2248348aa87c90286007454f4007803601a45e3801b00d2003456a8007165607ec3fd80fd083630bc60e8bf9080e19fc4a78be4800f006c0348ad5000e008c0079207005a1bdc3578a890a9601ec08e400f8046006c034800d001e30bc56a81bf000e30b45fc807b07fa017c54482011a22153406a870901764faa011c01b00d2003c617898112fe2b540038be50806008c106802d019228640498c26805b39cc006402382f2006c0348c2f185a0edc6a08bf8801f006c0348ad501ba003c5fc8be50a122a2200dc01b000a2ad200dc01b000e0014560802315b600b401d8a171526070c1fe873d15ae481c37b86af0a96331406a402d801a00140118adb00c2006c50b8ac11576026436e83f703f603f43d58acf0f9203a2011c00d000a23d4479801b142e2b0400387fb01ba2a4c55d80f107f2070c1da9207161e1b0406a401b801a00140038201011a48ac91f806915ba003e003800d04020234915923f11c24f1441385ab11fe44e405c841d0e662dfc11489332952507436684f909ee056c0409407015e32ea003c00f00d22f1c00d8069001e00ec5b3801b01ba001c007806915aa2a246178c07005a2caa00dc00f00d22f1c003800f00d22b545448be5016201a400687fb165614245fc4007801e001c034800d0402154c21d806b00462f1c5b38be529322fe2007c0050036003c006803503f603f4382840701f22b2c55d8adb158e2b3c03088d4806b003c54f8ab51526285c5638ac1077e05cc2a091792309006e007800d000e01a43fd88bf01ea001434485c7098a2aec05b8a17158e2b3c1dc9120801f003400382010aa601d477280050876035c1278a9f001e040407e94c101fd003e006820101ae001447f8035197a239c26988e2800f) (ReplayFast.packedGroup 6 0x24005c64f010d002600e800904ae008400a8003000e0094016800b00361a6c3218099050a00d4018800f0c2a00e403b80810dfa024438d400b882a003c0188003002a001c1f8802d0042002401282570d36190c04c8285213601e401b80350c2a00e4040808d001600a201cc00700f20d141c68b410f4e1f4c1e383c900fe1bf4049871a806b00d46f6400b8e361bf41ad8c2d182a2b5c604800b00ca134c22d8703165a4f8c1074029800e000c00a80310042002484d80370d36190c01280d5005200e437e871a801f00c40018015000e0084004800f0d36082c3218c3b006e00e660a842b181100de3e682ad1bf900b60168e048063000c006800900420004103800f000e1a6c1058643013230ec184868d1c45002601580070042022404a803300a20054001800700120944018802d061a00d66f782ad1be100b60168e18806338146f983011bd900b61568e2a8057181c010c01500060074063401f805617cc5654015809a001a006c00703d6003432a8007010e181c0018014801b10740068003003d00360198003000e027c02081390061000e00380032ab204bc01c4003800e556401d801d0176198c0168ccb2546011c23d80c1010a02b403180550ca2193c00081c9083a0fc40fd84c10d36190c14280350b5650b400180c90b12003460e8005159d0036003800d151201dc01083bd095a3f6c1568f95062a3962006c005001a2b2c31584c9019d00d601d8add00e600d4052875d0afa132401f8c14806b30b46178b2b183a301c6098547028900b60039559007602e400e80b50176018c02880cd005a1dbc01e841d1cca105400081fb07e200d40218253017a099c51c8a9f032a242401b8ae48087001c00d8b6704a2012201ec01d000e02e402880cd005a5564031804b22ce010a016c655005a013c02286030079012e00380512ab2007405a80070ede018c0008035147a0944094804984ce02f2021c00700022b741f1875e806b016415f80351ad100f60d28357001500be303804b011100ae2f980c2801f003c0e64029819a484a012cdf71c160ab470e400f8052001c026919d0052081c00b80072ab200bc0639399001e1a4404c8025005600f4802900312ea361201ec2af1fba3f7c4ba8d7c8057383471582fb1bf100961038017000e556401780c7001e02648ce9399040a01e4012802b055a37dc6fe8dff0dfa047c1ac809300fe01ba015c02f018e026403c801727321bd46f987cd1c16384c22c86fd0e3635fc06c808107a22982012c2c505723f244ba8fca801f009400782c5057201ec3808fc2804b00945ba82af26923f82007c00f1c160ab46fb400f801e1c041568e148053081c009c017000e556401782b1000e010c34c400f8e023802005c0390206005c0388007007a042c00e82052ab200ac46180c7001e4e5c00580130caa005c003808f129a021a007c027003a00f40858103002e001caac802b018e07fc007892b035e00a41d58048805700f40858103002e001caac8027040a0074065816b0056027c0058041272e0c2403f8a588057081400380cb02d60354055810b002e55640ff82b100ce003c051892b008200aa038c01d012e2e3404b8071156a00f40038017063e467401e8007017e042caac801d0d9a03540b5807d12d501c600e803d021601c404bc01b178d01c600380171396153c5b9955903ce02a48ce86d10bb6033403882f0807b275c0318102802354342c08689251e2cc401e8010804705d401140718162001a008c01100e101f69df93992492230a037c9fb132e10ac4ca4017802e2e9c2d98a010b6601bc03e80171352082c08d89b511f6277a037c01700de16648d38a0480fb005c2cc85b32992266200bc11b002d01663f68d68809301246a44017802e042c03e401780de16645d385b50aa2005c5978c23186230342458a8c802f2e9c2cc85b50aa2042c1058007075601642028157037e20ac05f878f0f06073c00b40598b322c9400394c9063e289c02c8b1a80eb0ac404d92ba80df46749e5807501aa164c04b814d0142001c66080bf063e02740378b2517e60fe401b409d97da2c6c1f1822080df225c03784cf013a2c52050c007012e467403a80d50b6605342c993cb198226d44ef896907c607f204bc5b320be15444cc800700ea417c2a88cc1144e417c05f8551279606fc0768a6914e629fc1fc831f099e048a03ac19f0b66417c2a893cb174e055a007c00f005e001c053919d0166035428d844d0b7a0d8c10284c10cb6025c0059359087e556434e80870c0e00f43018de70eae1bec4fa896b049a0d1a007c02f000e029caac919d0166035428d844d0b7a0d8c83c82050142130404b93590a4a003c03a802b0d5e26d44d487551331028634880da801f0374007402b8052028401580d71a91012615f8d428053034c01440158092005416282c08093005478f82cb1dcd003e0178c8b001e5564024918081bb19542fd808681b7130c260851b254900ae01585c9014100ae2e4802a81b3024c04c87ce81af045c0888d3a81a7045406940299b66047c01440d38b9236cc0868e1281a30f8c5fc40cd85522e62007c2a9001d001e003822e80a30aa402840cb855212ba064c2a92829030615491cc81730aa43a440b58552207a059c2a90f3102c615482a0815f0aa430840ab85524652054c2a90471)) (q (ReplayFast.packedGroup 4 0xc336806100be01a400480e50a36285c56886d30b1603bc567400f803a000400383e315aa006c55d888711161dec3ca8023243e285c0fc8a92801b0074000800707c60f7c55a8ad511e6006c55d8027001a2b7490386430d8a1af4568800f10764a4434d8057158e1a1c2668ace801f2b6c36e871907e2220402e400d803a000400383e3004e2b5400d8abb11e6102c54981c3243e1e4c6c3881110760034005853f001e16c42ac858d1596014c56780f323aa2b1a007cac711e613342698acf00a62b2a006cad500362aec2058a9302f20fc4479920700d600445688acf27fe2b1a002c007000a0342005c083000d00262a9806c80070024003801f0016002400a800d0006001c01d8207001e031400e80c70c0e022c020800700ea0004119807f14a1003e00381eb0006003400a80090042081c01d80c70c0e0064327800e8043003400580150006001c0f582070076001c0638075015e000403f8a168017002400a800d0006001c01980c70016008401d8207004a00a40008a170d36190c04c802f00fd00a6012800d002a002400580330042081c01d800f800e000456e800f285a2b5c55d83bd142d00960068009000e008410380c5000e016c5f84021803e001a007c2c505723f0a005c003002a00cc06386070016001a004c0070056) (q (ReplayFast.packedGroup 2 0x740068001000e0f8c56a8a9f00362aec004802707e2102c54980b7243e0a5c18e87910f261f243d88d0d062e0c6400580e701e619f456792330b021302004c01d0002001c1f1800d153e0074000800707be0f8c55a8add083a2b5400d8abb15b61b7438c83f711e62b1c00787290cfa1a6c34c863d0c6e) (ReplayFast.packedGroup 0 0x2018c00080130006005c000c01d0002001c0028ac0800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34880 : (runProg 6 (evenMask 217) (s34880,get4 s34880 0) p34880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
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
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R (R Z7649 u88 88) u92 92),(R u1 Z3 1)⟩,⟨(R u96 Z820 96),(R (R Z4901 u62 62) u126 126),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u23 Z1590 23),(R Z5799 u100 100),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2552 113),Z6966,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z172,Z3880,Z172,Z172⟩,⟨Z1014,Z5042,Z1014,Z1014⟩,⟨Z1950,(R Z6132 u92 92),Z1950,Z1950⟩,⟨(R u120 Z2815 120),Z7149,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z348,Z4206,Z348,Z348⟩,⟨(R u23 Z1155 23),(R (R Z5245 u62 62) u126 126),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2204,(R (R Z6456 u88 88) u92 92),Z2204,Z2204⟩,⟨(R u64 Z3070 64),(R Z7316 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4704 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1354 u92 92),(R Z5461 u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2325 109),(R Z6812 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R Z7448 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R Z7737 u92 92),(R u65 Z31 65)⟩,⟨Z906,Z4929,Z906,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5851,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6996 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4004,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5089 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z1993 u104 104),Z6220,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u49 Z2902 49),(R Z7196 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4306 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1207 23),(R (R Z5290 u62 62) u126 126),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2233 107),(R Z6552 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z7335 u16 16) u88 88),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4756 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1399,(R (R Z5497 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6857 u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3495,(R Z7509 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,(R Z4957 u100 100),Z936,Z936⟩,⟨(R Z1780 u100 100),(R Z5984 u88 88),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨Z2669,(R Z7054 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z262,Z4094,Z262,Z262⟩,⟨Z1107,(R (R (R (R Z5146 u62 62) u78 78) u93 93) u126 126),Z1107,Z1107⟩,⟨(R Z2046 u104 104),(R Z6328 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2986,(R Z7238 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),Z4484,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1306 u93 93),(R Z5366 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2249 43),(R Z6732 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R Z7366 u16 16),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4796,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1428,Z5640,Z1428,Z1428⟩,⟨(R u49 Z2491 49),Z6913,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3564,(R Z7567 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z994,(R (R Z5003 u93 93) u100 100),Z994,Z994⟩,⟨Z1858,Z6060,Z1858,Z1858⟩,⟨Z2731,(R (R Z7108 u88 88) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4148 u78 78) u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1138,Z5201,Z1138,Z1138⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6410 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3028 107),(R Z7281 u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z500,(R Z4598 u100 100),Z500,Z500⟩,⟨Z1323,(R (R Z5401 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u45 Z2307 45),(R Z6772 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3375,Z7418,Z3375,Z3375⟩⟩,⟨⟨(R Z749 u16 16),(R Z4868 u100 100),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1525,(R (R Z5696 u62 62) u126 126),Z1525,Z1525⟩,⟨(R u113 Z2519 113),Z6938,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,Z7600,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7656 u88 88),(R u65 Z19 65)⟩,⟨(R Z825 u78 78),(R Z4905 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u96 Z1605 96),(R (R (R Z5814 u62 62) u100 100) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2556 113),(R Z6971 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z179,Z3884,Z179,Z179⟩,⟨Z1031,(R (R Z5049 u62 62) u126 126),Z1031,Z1031⟩,⟨Z1962,Z6152,Z1962,Z1962⟩,⟨(R u120 Z2821 120),(R Z7175 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4220 u100 100),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1159 23),Z5252,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2213 43),(R Z6466 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3092,(R (R Z7322 u16 16) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4724 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1359 u92 92),(R Z5478 u100 100),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2329,(R Z6822 u88 88),Z2329,Z2329⟩,⟨Z3456,(R Z7455 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7744 u92 92),(R u1 Z36 1)⟩,⟨Z921,Z4936,Z921,Z921⟩,⟨Z1731,(R (R Z5860 u62 62) u126 126),Z1731,Z1731⟩,⟨Z2648,Z7005,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4042 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,(R Z5095 u78 78),Z1095,Z1095⟩,⟨Z1999,(R Z6242 u16 16),Z1999,Z1999⟩,⟨(R u113 Z2934 113),Z7204,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z380,Z4346,Z380,Z380⟩,⟨Z1260,Z5304,Z1260,Z1260⟩,⟨(R u107 Z2237 107),Z6588,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3237,(R (R Z7339 u16 16) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z602,(R (R (R Z4766 u62 62) u78 78) u126 126),Z602,Z602⟩,⟨(R Z1407 u92 92),Z5592,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6871 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3510,(R Z7522 u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z4963,Z971,Z971⟩,⟨(R u43 Z1789 43),(R Z6008 u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2682 49),(R Z7065 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,(R (R Z4116 u62 62) u126 126),Z270,Z270⟩,⟨Z1111,(R Z5169 u78 78),Z1111,Z1111⟩,⟨Z2051,Z6352,Z2051,Z2051⟩,⟨(R Z2993 u126 126),(R Z7248 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z470,Z4496,Z470,Z470⟩,⟨Z1310,(R Z5383 u100 100),Z1310,Z1310⟩,⟨(R u107 Z2269 107),(R Z6736 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,(R Z7390 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4802 u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1435 u32 32),(R (R Z5650 u62 62) u126 126),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u49 Z2505 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,(R Z7571 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,(R (R (R Z5010 u62 62) u93 93) u126 126),Z998,Z998⟩,⟨Z1890,(R Z6080 u104 104),Z1890,Z1890⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7118 u92 92),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z302,(R Z4160 u78 78),Z302,Z302⟩,⟨(R Z1142 u88 88),Z5210,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2155,Z6422,Z2155,Z2155⟩,⟨(R u107 Z3037 107),(R Z7296 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4620 u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,Z5411,Z1327,Z1327⟩,⟨(R u45 Z2311 45),(R Z6781 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3395,(R Z7425 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z758,(R (R (R Z4874 u62 62) u100 100) u126 126),Z758,Z758⟩,⟨(R (R Z1541 u32 32) u62 62),(R (R Z5707 u62 62) u126 126),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u49 Z2524 49),Z6942,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3603,Z7607,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7669 u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4910 u78 78) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1654 96),(R (R Z5826 u62 62) u126 126),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2576 49),(R Z6975 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3889,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5062 u78 78) u93 93),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1979,Z6180,Z1979,Z1979⟩,⟨(R u120 Z2867 120),(R Z7180 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z357,Z4236,Z357,Z357⟩,⟨(R u23 Z1164 23),(R Z5263 u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2223 43),(R Z6480 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3102 u92 92),(R (R Z7326 u16 16) u104 104),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z568,Z4736,Z568,Z568⟩,⟨Z1375,Z5485,Z1375,Z1375⟩,⟨(R u45 Z2334 45),(R Z6840 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,Z7484,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R Z7757 u92 92) u104 104),(R u1 Z40 1)⟩,⟨Z926,(R Z4943 u100 100),Z926,Z926⟩,⟨Z1754,(R (R Z5872 u62 62) u126 126),Z1754,Z1754⟩,⟨Z2652,(R Z7016 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z232 65),Z4056,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1099,(R Z5115 u78 78),Z1099,Z1099⟩,⟨Z2018,(R (R Z6269 u16 16) u104 104),Z2018,Z2018⟩,⟨Z2962,(R Z7217 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R Z400 u88 88),Z4424,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1278,(R (R Z5325 u62 62) u126 126),Z1278,Z1278⟩,⟨(R u107 Z2241 107),Z6680,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3255,(R Z7344 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R Z612 u92 92),(R Z4775 u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1411 u92 92),(R (R (R Z5606 u62 62) u93 93) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2457 u16 16),Z6892,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3540,Z7532,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨(R Z985 u87 87),Z4983,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1838,Z6032,Z1838,Z1838⟩,⟨(R u113 Z2712 113),Z7086,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z283,(R Z4128 u78 78),Z283,Z283⟩,⟨Z1115,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1115,Z1115⟩,⟨Z2058,Z6368,Z2058,Z2058⟩,⟨(R Z2997 u126 126),(R Z7255 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z478,(R (R Z4518 u93 93) u100 100),Z478,Z478⟩,⟨Z1315,(R Z5389 u100 100),Z1315,Z1315⟩,⟨(R u107 Z2275 107),(R Z6742 u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3327,Z7402,Z3327,Z3327⟩⟩,⟨⟨(R Z694 u16 16),Z4826,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1471,(R (R (R Z5661 u62 62) u93 93) u126 126),Z1471,Z1471⟩,⟨(R u113 Z2509 113),(R Z6925 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3583,(R Z7575 u88 88),Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z160,Z3849,Z160,Z160⟩,⟨Z1002,(R Z5026 u100 100),Z1002,Z1002⟩,⟨Z1913,Z6104,Z1913,Z1913⟩,⟨Z2770,(R Z7129 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u23 Z310 23),(R Z4172 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1146,(R (R Z5220 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2178,Z6430,Z2178,Z2178⟩,⟨(R u107 Z3045 107),(R Z7303 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z512,(R (R Z4666 u62 62) u126 126),Z512,Z512⟩,⟨Z1340,(R (R Z5441 u62 62) u126 126),Z1340,Z1340⟩,⟨(R u109 Z2315 109),(R Z6794 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3417,(R Z7430 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z774,(R (R Z4881 u62 62) u126 126),Z774,Z774⟩,⟨Z1572,(R (R (R Z5730 u62 62) u93 93) u126 126),Z1572,Z1572⟩,⟨(R u49 Z2528 49),Z6950,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,Z7628,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R Z7695 u92 92),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4922,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R Z5837 u62 62) u126 126),(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨(R u113 Z2603 113),(R Z6979 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3984,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u23 Z1057 23),(R Z5076 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1989,Z6192,Z1989,Z1989⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z7190 u88 88),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z365,Z4268,Z365,Z365⟩,⟨(R u23 Z1170 23),(R Z5282 u100 100),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u107 Z2227 107),(R Z6534 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3121 45),(R Z7330 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4749 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1385,Z5491,Z1385,Z1385⟩,⟨(R u109 Z2357 109),Z6849,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3488,(R (R Z7502 u88 88) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7778,(R u1 Z44 1)⟩,⟨Z931,(R (R Z4950 u62 62) u126 126),Z931,Z931⟩,⟨Z1775,Z5972,Z1775,Z1775⟩,⟨(R u120 Z2661 120),Z7042,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z244,(R Z4078 u93 93),Z244,Z244⟩,⟨Z1103,(R Z5135 u78 78),Z1103,Z1103⟩,⟨Z2038,Z6298,Z2038,Z2038⟩,⟨(R Z2972 u62 62),(R (R Z7228 u88 88) u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4464 u62 62) u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1301 u93 93),Z5349,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2245 43),Z6718,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3262 u128 128),(R (R Z7357 u16 16) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4790 u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1421,Z5629,Z1421,Z1421⟩,⟨(R Z2484 u128 128),Z6904,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3550,Z7536,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R (R Z4989 u62 62) u126 126),Z990,Z990⟩,⟨Z1850,Z6048,Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z7097 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,(R Z4140 u78 78),Z292,Z292⟩,⟨Z1127,(R Z5191 u78 78),Z1127,Z1127⟩,⟨Z2067,(R Z6402 u88 88),Z2067,Z2067⟩,⟨(R u43 Z3009 43),Z7261,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z488,(R Z4534 u93 93),Z488,Z488⟩,⟨Z1319,(R (R Z5395 u62 62) u126 126),Z1319,Z1319⟩,⟨(R u45 Z2299 45),(R Z6758 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,(R Z7413 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z724,(R Z4840 u100 100),Z724,Z724⟩,⟨Z1490,(R (R Z5685 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u113 Z2513 113),(R Z6930 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R Z7593 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,⟨Z1006,(R (R Z5034 u62 62) u126 126),Z1006,Z1006⟩,⟨(R u109 Z1931 109),Z6118,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2779,(R Z7139 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z331,Z4192,Z331,Z331⟩,⟨(R u23 Z1151 23),Z5239,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2200,Z6442,Z2200,Z2200⟩,⟨Z3061,(R Z7309 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4686 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1350,Z5447,Z1350,Z1350⟩,⟨(R u109 Z2320 109),Z6801,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3433,Z7436,Z3433,Z3433⟩⟩,⟨⟨(R u96 Z809 96),(R (R Z4887 u62 62) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u23 Z1586 23),(R (R (R Z5745 u62 62) u93 93) u126 126),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2532 49),Z6962,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,(R (R Z7644 u88 88) u92 92),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3660,(R Z7653 u88 88),(R u1 Z8 1)⟩,⟨Z821,Z4902,Z821,Z821⟩,⟨Z1591,(R (R (R Z5800 u62 62) u100 100) u126 126),Z1591,Z1591⟩,⟨(R u113 Z2553 113),Z6967,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z173,Z3881,Z173,Z173⟩,⟨Z1018,Z5044,Z1018,Z1018⟩,⟨Z1955,Z6134,Z1955,Z1955⟩,⟨(R u120 Z2816 120),Z7150,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4208,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1156 23),Z5246,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2205,(R Z6458 u88 88),Z2205,Z2205⟩,⟨(R u64 Z3071 64),(R Z7317 u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4721 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1355 u92 92),(R (R (R Z5462 u62 62) u93 93) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2326 109),(R (R Z6819 u88 88) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R Z7449 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7738 u92 92),(R u65 Z32 65)⟩,⟨Z907,Z4930,Z907,Z907⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5852 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),Z7002,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4006 u93 93),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1091 u87 87),(R Z5090 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1994,Z6228,Z1994,Z1994⟩,⟨(R u113 Z2921 113),Z7198,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4308 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1227 u32 32) u56 56),Z5295,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u107 Z2234 107),(R Z6560 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3211,(R (R Z7336 u16 16) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z592,(R (R Z4757 u78 78) u93 93),Z592,Z592⟩,⟨Z1400,(R (R Z5501 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6863 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3496,(R Z7512 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z941 23),Z4959,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1781 u100 100),(R Z5992 u92 92),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u120 Z2672 120),(R Z7055 u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z263,Z4100,Z263,Z263⟩,⟨Z1108,(R (R Z5147 u78 78) u93 93),Z1108,Z1108⟩,⟨(R Z2047 u104 104),Z6332,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2987,Z7240,Z2987,Z2987⟩⟩,⟨⟨Z459,Z4490,Z459,Z459⟩,⟨Z1307,(R Z5368 u93 93),Z1307,Z1307⟩,⟨(R u43 Z2250 43),Z6733,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3318,(R Z7367 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4797 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1429,(R (R Z5641 u62 62) u126 126),Z1429,Z1429⟩,⟨(R u49 Z2495 49),(R Z6917 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3569,(R (R Z7568 u88 88) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R Z5004 u93 93),Z995,Z995⟩,⟨Z1859,(R Z6064 u92 92),Z1859,Z1859⟩,⟨Z2734,(R Z7109 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4154 u78 78) u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1139,Z5203,Z1139,Z1139⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6412 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3031 107),(R Z7293 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z501,(R Z4600 u100 100),Z501,Z501⟩,⟨Z1324,Z5402,Z1324,Z1324⟩,⟨(R u45 Z2308 45),(R (R Z6773 u16 16) u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3378,Z7419,Z3378,Z3378⟩⟩,⟨⟨Z750,(R Z4869 u100 100),Z750,Z750⟩,⟨Z1527,Z5699,Z1527,Z1527⟩,⟨(R u113 Z2521 113),Z6939,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3598,Z7601,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7657 u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4906 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1608 96),(R Z5815 u100 100),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2557 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5054 u62 62) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1964,Z6156,Z1964,Z1964⟩,⟨Z2827,(R (R Z7176 u16 16) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z353,Z4224,Z353,Z353⟩,⟨(R u23 Z1160 23),(R (R Z5256 u62 62) u126 126),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2214 43),(R Z6468 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3099 u128 128),(R Z7323 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4730 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,(R (R (R Z5479 u62 62) u100 100) u126 126),Z1360,Z1360⟩,⟨(R u45 Z2330 45),(R (R Z6823 u88 88) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3458,Z7456,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7746 u92 92),(R u1 Z37 1)⟩,⟨Z922,Z4939,Z922,Z922⟩,⟨Z1742,(R (R Z5862 u62 62) u126 126),Z1742,Z1742⟩,⟨(R Z2649 u56 56),Z7006,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4044 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,(R Z5099 u78 78),Z1096,Z1096⟩,⟨Z2000,(R Z6244 u16 16),Z2000,Z2000⟩,⟨(R u113 Z2937 113),Z7206,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z381,Z4348,Z381,Z381⟩,⟨Z1266,(R (R Z5305 u62 62) u126 126),Z1266,Z1266⟩,⟨(R u107 Z2238 107),Z6594,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3248,(R (R Z7340 u16 16) u88 88),Z3248,Z3248⟩⟩,⟨⟨Z604,Z4768,Z604,Z604⟩,⟨(R Z1408 u92 92),Z5593,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6872 u104 104),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3517,(R Z7523 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,(R (R Z4964 u62 62) u126 126),Z972,Z972⟩,⟨(R u107 Z1827 107),Z6012,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),Z7073,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z272,Z4120,Z272,Z272⟩,⟨Z1112,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1112,Z1112⟩,⟨Z2053,(R Z6356 u88 88),Z2053,Z2053⟩,⟨(R Z2994 u126 126),(R Z7249 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z471,(R (R Z4506 u62 62) u126 126),Z471,Z471⟩,⟨Z1311,(R Z5385 u100 100),Z1311,Z1311⟩,⟨(R u107 Z2271 107),Z6737,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3324,Z7398,Z3324,Z3324⟩⟩,⟨⟨Z688,Z4806,Z688,Z688⟩,⟨(R Z1436 u32 32),(R (R Z5652 u62 62) u126 126),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u113 Z2506 113),(R Z6921 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3578,(R (R Z7572 u88 88) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3845,Z141,Z141⟩,⟨Z999,(R Z5011 u93 93),Z999,Z999⟩,⟨(R u45 Z1892 45),Z6084,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2760 u56 56) u62 62),Z7119,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z305,(R Z4162 u78 78),Z305,Z305⟩,⟨(R Z1143 u88 88),(R Z5211 u93 93),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2175,Z6424,Z2175,Z2175⟩,⟨(R u107 Z3041 107),(R (R Z7297 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z508 u78 78),Z4628,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1330,(R (R Z5415 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u45 Z2312 45),Z6784,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3399,(R Z7426 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z767,(R Z4875 u100 100),Z767,Z767⟩,⟨(R (R Z1545 u32 32) u62 62),(R (R Z5722 u93 93) u100 100),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R u49 Z2525 49),Z6944,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,Z7608,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R Z7683 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4912 u78 78) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),(R (R Z5830 u62 62) u126 126),(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,⟨(R u49 Z2579 49),(R (R Z6976 u88 88) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3976,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z5071 u62 62) u78 78) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1986,Z6182,Z1986,Z1986⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7181 u16 16),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z359,(R (R Z4246 u62 62) u126 126),Z359,Z359⟩,⟨(R u23 Z1166 23),(R Z5265 u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2224 43),(R Z6484 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7327 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z573,(R Z4740 u93 93),Z573,Z573⟩,⟨Z1381,(R (R Z5486 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u45 Z2336 45),(R (R Z6842 u92 92) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3464,(R Z7489 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R Z7759 u92 92),(R u1 Z41 1)⟩,⟨Z927,Z4944,Z927,Z927⟩,⟨Z1755,Z5903,Z1755,Z1755⟩,⟨(R Z2653 u56 56),Z7018,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4060,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1100,(R Z5124 u78 78),Z1100,Z1100⟩,⟨Z2020,(R Z6276 u16 16),Z2020,Z2020⟩,⟨(R Z2968 u62 62),Z7219,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4436 u100 100),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1283,(R Z5343 u100 100),Z1283,Z1283⟩,⟨Z2242,Z6696,Z2242,Z2242⟩,⟨(R Z3258 u128 128),(R Z7345 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z613,Z4781,Z613,Z613⟩,⟨Z1415,(R Z5620 u100 100),Z1415,Z1415⟩,⟨Z2474,(R Z6895 u104 104),Z2474,Z2474⟩,⟨Z3546,(R Z7533 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,Z4985,Z986,Z986⟩,⟨Z1840,Z6036,Z1840,Z1840⟩,⟨(R u113 Z2713 113),Z7087,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,(R Z4130 u78 78),Z285,Z285⟩,⟨Z1119,(R Z5184 u78 78),Z1119,Z1119⟩,⟨Z2060,Z6372,Z2060,Z2060⟩,⟨(R Z2998 u126 126),Z7258,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z480,(R Z4522 u93 93),Z480,Z480⟩,⟨Z1316,Z5390,Z1316,Z1316⟩,⟨(R u107 Z2278 107),(R Z6754 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3328,(R Z7405 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z695 u16 16),(R Z4829 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1487,(R Z5674 u100 100),Z1487,Z1487⟩,⟨(R u113 Z2510 113),(R (R Z6926 u16 16) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3585,(R Z7576 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z1003,(R (R (R Z5027 u62 62) u100 100) u126 126),Z1003,Z1003⟩,⟨(R u109 Z1918 109),(R Z6108 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2772 120),(R (R Z7131 u92 92) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1147 u88 88),Z5221,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2193,Z6434,Z2193,Z2193⟩,⟨Z3047,(R Z7304 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4668 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1341,(R Z5443 u93 93),Z1341,Z1341⟩,⟨(R u109 Z2316 109),Z6797,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3418,(R Z7431 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z775,Z4882,Z775,Z775⟩,⟨(R u23 Z1583 23),(R (R (R Z5736 u62 62) u93 93) u126 126),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2529 49),(R Z6959 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,(R (R Z7633 u88 88) u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R Z7734 u92 92),(R u65 Z28 65)⟩,⟨Z883,Z4924,Z883,Z883⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R Z5841 u62 62) u126 126),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,⟨(R u113 Z2604 113),(R Z6980 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z194,Z3988,Z194,Z194⟩,⟨Z1067,(R Z5082 u78 78),Z1067,Z1067⟩,⟨(R Z1990 u104 104),(R Z6196 u92 92),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),Z7191,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z366,(R Z4280 u100 100),Z366,Z366⟩,⟨(R u23 Z1172 23),(R (R (R Z5283 u62 62) u100 100) u126 126),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u107 Z2228 107),(R Z6536 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3124 45),(R (R Z7332 u16 16) u88 88),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z587 u16 16),Z4750,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1386,(R (R Z5492 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u109 Z2360 109),(R Z6850 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,(R Z7503 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R Z7782 u104 104),(R u1 Z45 1)⟩,⟨Z932,Z4953,Z932,Z932⟩,⟨Z1777,Z5976,Z1777,Z1777⟩,⟨Z2663,Z7044,Z2663,Z2663⟩⟩,⟨⟨Z247,(R Z4086 u100 100),Z247,Z247⟩,⟨Z1104,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1104,Z1104⟩,⟨Z2041,Z6300,Z2041,Z2041⟩,⟨Z2975,(R Z7229 u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u1 Z414 1),Z4468,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1302 u93 93),(R (R Z5350 u62 62) u126 126),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2246 43),(R Z6719 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3263,(R (R Z7359 u16 16) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z617 u92 92),Z4791,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1422,(R (R Z5630 u62 62) u126 126),Z1422,Z1422⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6905 u88 88),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3553,Z7537,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,(R Z4991 u93 93),Z991,Z991⟩,⟨Z1852,Z6050,Z1852,Z1852⟩,⟨(R u113 Z2720 113),Z7098,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4142 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1128,Z1128⟩,⟨(R Z2072 u56 56),(R Z6404 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u43 Z3015 43),Z7263,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z489,(R (R (R Z4546 u62 62) u93 93) u126 126),Z489,Z489⟩,⟨Z1320,Z5397,Z1320,Z1320⟩,⟨(R u45 Z2300 45),(R Z6766 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3357,Z7414,Z3357,Z3357⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4847 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1492,Z5687,Z1492,Z1492⟩,⟨(R u113 Z2515 113),Z6933,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R Z7594 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z1007,Z5035,Z1007,Z1007⟩,⟨Z1939,Z6120,Z1939,Z1939⟩,⟨(R Z2785 u126 126),Z7140,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z333,Z4194,Z333,Z333⟩,⟨(R u23 Z1152 23),Z5241,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2201,Z6444,Z2201,Z2201⟩,⟨(R u64 Z3063 64),(R (R Z7310 u16 16) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4687 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1351,Z5448,Z1351,Z1351⟩,⟨(R u109 Z2322 109),(R Z6806 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,Z7442,Z3434,Z3434⟩⟩,⟨⟨(R u96 Z811 96),(R (R Z4892 u62 62) u126 126),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u23 Z1587 23),(R (R (R Z5750 u62 62) u93 93) u126 126),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u113 Z2549 113),Z6963,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3652,(R (R (R Z7646 u88 88) u92 92) u104 104),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R (R Z7654 u88 88) u104 104),(R u1 Z9 1)⟩,⟨(R u96 Z822 96),(R (R Z4903 u62 62) u126 126),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u23 Z1592 23),(R (R (R Z5805 u62 62) u100 100) u126 126),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2554 113),Z6968,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z175,Z3882,Z175,Z175⟩,⟨Z1019,(R (R Z5045 u62 62) u126 126),Z1019,Z1019⟩,⟨Z1956,Z6136,Z1956,Z1956⟩,⟨(R u120 Z2818 120),Z7165,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4210 u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1157 23),(R Z5247 u93 93),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2206,(R Z6460 u88 88),Z2206,Z2206⟩,⟨Z3076,(R (R Z7320 u16 16) u88 88),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4722 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1356 u92 92),(R Z5473 u100 100),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2327 109),(R Z6820 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3454,(R Z7451 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z7739 u92 92),(R u65 Z34 65)⟩,⟨Z908,Z4934,Z908,Z908⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5854,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7003 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4016 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1093 u93 93),(R (R Z5093 u78 78) u100 100),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1995 u104 104),(R Z6236 u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u113 Z2924 113),Z7200,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4312,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R (R Z5296 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u107 Z2235 107),Z6574,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3216 64),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z593,(R Z4761 u78 78),Z593,Z593⟩,⟨Z1403,(R (R Z5506 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6869 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,Z4960,Z960,Z960⟩,⟨Z1782,Z5996,Z1782,Z1782⟩,⟨(R Z2678 u100 100),(R (R Z7056 u16 16) u88 88),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨Z267,Z4104,Z267,Z267⟩,⟨Z1109,(R (R Z5162 u78 78) u100 100),Z1109,Z1109⟩,⟨Z2048,Z6340,Z2048,Z2048⟩,⟨Z2988,(R Z7242 u104 104),Z2988,Z2988⟩⟩,⟨⟨Z460,Z4492,Z460,Z460⟩,⟨Z1308,(R (R (R Z5371 u62 62) u93 93) u126 126),Z1308,Z1308⟩,⟨(R u43 Z2251 43),Z6734,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3320,(R Z7374 u16 16),Z3320,Z3320⟩⟩,⟨⟨(R u109 Z657 109),Z4798,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1433,Z5644,Z1433,Z1433⟩,⟨(R u49 Z2496 49),(R Z6918 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3572,(R Z7569 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z996,(R Z5005 u93 93),Z996,Z996⟩,⟨Z1862,Z6068,Z1862,Z1862⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z7112 u88 88) u104 104),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4156 u78 78) u100 100),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1140,(R (R Z5206 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6414,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3033 107),(R Z7294 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z505,(R (R (R Z4614 u62 62) u100 100) u126 126),Z505,Z505⟩,⟨Z1325,(R (R Z5406 u62 62) u126 126),Z1325,Z1325⟩,⟨(R u45 Z2309 45),Z6779,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3392,Z7421,Z3392,Z3392⟩⟩,⟨⟨Z755,(R Z4871 u100 100),Z755,Z755⟩,⟨Z1536,(R (R Z5700 u62 62) u126 126),Z1536,Z1536⟩,⟨Z2522,(R Z6940 u104 104),Z2522,Z2522⟩,⟨Z3599,Z7602,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R Z7658 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1617,(R (R (R Z5816 u62 62) u100 100) u126 126),Z1617,Z1617⟩,⟨(R u113 Z2558 113),(R Z6973 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z184,Z3886,Z184,Z184⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5056 u62 62) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1965,Z6160,Z1965,Z1965⟩,⟨Z2830,(R Z7177 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z354,Z4226,Z354,Z354⟩,⟨(R u23 Z1161 23),Z5257,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2216 43),(R (R Z6472 u88 88) u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7324 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z559,(R (R Z4732 u62 62) u126 126),Z559,Z559⟩,⟨Z1362,Z5482,Z1362,Z1362⟩,⟨(R u45 Z2331 45),(R Z6833 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3460,Z7457,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R Z7749 u92 92),(R u1 Z38 1)⟩,⟨Z923,Z4940,Z923,Z923⟩,⟨Z1745,(R (R Z5866 u62 62) u126 126),Z1745,Z1745⟩,⟨(R Z2650 u56 56),Z7007,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4052 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1097,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1097,Z1097⟩,⟨Z2006,(R (R Z6248 u16 16) u88 88),Z2006,Z2006⟩,⟨Z2942,(R Z7215 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z384,(R (R Z4362 u62 62) u126 126),Z384,Z384⟩,⟨Z1275,(R (R Z5310 u62 62) u126 126),Z1275,Z1275⟩,⟨(R u107 Z2239 107),Z6640,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3250,(R (R Z7341 u16 16) u88 88),Z3250,Z3250⟩⟩,⟨⟨Z606,Z4771,Z606,Z606⟩,⟨(R Z1409 u92 92),(R (R Z5596 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3521,(R (R Z7525 u92 92) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z983 u87 87),Z4979,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1828 107),Z6016,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2700 49),(R Z7083 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z276,(R Z4124 u78 78),Z276,Z276⟩,⟨Z1113,(R Z5175 u78 78),Z1113,Z1113⟩,⟨Z2054,(R Z6364 u92 92),Z2054,Z2054⟩,⟨(R Z2995 u126 126),(R (R Z7251 u92 92) u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z472,(R (R Z4508 u62 62) u126 126),Z472,Z472⟩,⟨Z1313,(R Z5387 u100 100),Z1313,Z1313⟩,⟨(R u107 Z2272 107),(R Z6738 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3325,(R Z7399 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z692 u16 16),Z4810,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1437,(R (R Z5654 u93 93) u100 100),Z1437,Z1437⟩,⟨(R u113 Z2507 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,(R Z7573 u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z158,Z3847,Z158,Z158⟩,⟨Z1000,(R Z5023 u100 100),Z1000,Z1000⟩,⟨(R u45 Z1904 45),Z6092,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2763 120),Z7125,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4166 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1144 u88 88),Z5215,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2176,(R Z6426 u104 104),Z2176,Z2176⟩,⟨(R u107 Z3042 107),(R Z7298 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4642 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1338,(R (R Z5417 u62 62) u126 126),Z1338,Z1338⟩,⟨(R u109 Z2313 109),Z6788,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3412,(R (R Z7428 u88 88) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z772,Z4878,Z772,Z772⟩,⟨(R u96 Z1556 96),(R (R (R (R Z5723 u62 62) u93 93) u100 100) u126 126),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u49 Z2526 49),Z6946,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,Z7609,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R Z7689 u92 92),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4918 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R Z5835 u62 62) u126 126),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,⟨(R u49 Z2588 49),(R Z6977 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z191 u100 100),(R Z3978 u78 78),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1042,(R Z5072 u78 78),Z1042,Z1042⟩,⟨Z1987,Z6184,Z1987,Z1987⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z7182 u16 16) u104 104),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z360,(R (R Z4248 u62 62) u126 126),Z360,Z360⟩,⟨(R u23 Z1167 23),(R (R (R Z5266 u62 62) u93 93) u126 126),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2225 43),(R Z6488 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7328 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z579,(R Z4742 u100 100),Z579,Z579⟩,⟨Z1382,Z5487,Z1382,Z1382⟩,⟨(R u45 Z2338 45),(R Z6843 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3465,(R Z7491 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z7776 u104 104),(R u1 Z42 1)⟩,⟨Z928,Z4946,Z928,Z928⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R Z2654 u56 56),(R Z7023 u104 104),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),Z4072,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1101,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1101,Z1101⟩,⟨Z2021,(R Z6284 u16 16),Z2021,Z2021⟩,⟨Z2970,Z7223,Z2970,Z2970⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4448,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1284,Z5346,Z1284,Z1284⟩,⟨(R u43 Z2243 43),Z6713,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3260 u128 128),(R Z7350 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4782 u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1416,(R (R (R Z5623 u62 62) u100 100) u126 126),Z1416,Z1416⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6901 u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3547,Z7534,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u87 87),Z4986,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1844,(R Z6040 u16 16),Z1844,Z1844⟩,⟨(R u113 Z2714 113),Z7091,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,(R Z4132 u78 78),Z286,Z286⟩,⟨Z1120,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1120,Z1120⟩,⟨Z2062,Z6384,Z2062,Z2062⟩,⟨Z2999,(R Z7259 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z483,(R Z4526 u93 93),Z483,Z483⟩,⟨Z1317,Z5392,Z1317,Z1317⟩,⟨(R Z2294 u100 100),Z6755,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3339,Z7406,Z3339,Z3339⟩⟩,⟨⟨Z696,Z4831,Z696,Z696⟩,⟨Z1488,(R (R (R Z5678 u62 62) u100 100) u126 126),Z1488,Z1488⟩,⟨(R u113 Z2511 113),(R Z6928 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3586,(R Z7588 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z162,Z3859,Z162,Z162⟩,⟨Z1004,(R Z5028 u100 100),Z1004,Z1004⟩,⟨(R u109 Z1925 109),Z6112,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2773 120),(R Z7134 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z328,(R (R (R Z4184 u62 62) u78 78) u126 126),Z328,Z328⟩,⟨(R u23 Z1149 23),Z5235,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2195,Z6438,Z2195,Z2195⟩,⟨Z3052,(R Z7307 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z522 43),Z4676,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1342,(R Z5445 u100 100),Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z6798,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3420,(R Z7432 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z776,Z4884,Z776,Z776⟩,⟨Z1584,(R (R (R Z5741 u62 62) u93 93) u126 126),Z1584,Z1584⟩,⟨(R u49 Z2530 49),Z6960,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3637,(R Z7634 u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3712,(R (R Z7735 u92 92) u104 104),(R u65 Z29 65)⟩,⟨Z904,(R Z4926 u93 93),Z904,Z904⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R Z5845 u62 62) u126 126),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,⟨(R u113 Z2605 113),(R Z6992 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3990,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1078,(R Z5085 u78 78),Z1078,Z1078⟩,⟨(R Z1991 u104 104),Z6198,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z7192 u92 92),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z369,Z4294,Z369,Z369⟩,⟨(R u23 Z1202 23),(R Z5284 u100 100),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 Z2229 107),(R Z6537 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3143 109),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4751 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1397,Z5494,Z1397,Z1397⟩,⟨(R (R Z2381 u78 78) u126 126),Z6851,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3491,(R (R Z7506 u88 88) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R Z7783 u104 104),(R u65 Z62 65)⟩,⟨Z933,Z4954,Z933,Z933⟩,⟨(R Z1778 u100 100),Z5978,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u120 Z2665 120),Z7045,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z258,(R Z4088 u100 100),Z258,Z258⟩,⟨Z1105,(R (R Z5143 u78 78) u93 93),Z1105,Z1105⟩,⟨(R Z2043 u104 104),(R Z6304 u88 88),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2976,(R Z7233 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),(R Z4470 u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,(R (R Z5361 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u43 Z2247 43),Z6722,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3270 64),(R (R Z7360 u16 16) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z618,Z4792,Z618,Z618⟩,⟨Z1423,Z5632,Z1423,Z1423⟩,⟨(R (R Z2486 u104 104) u128 128),Z6908,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3555,Z7543,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z4996,Z992,Z992⟩,⟨Z1853,Z6052,Z1853,Z1853⟩,⟨(R u113 Z2725 113),Z7099,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4144 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,(R Z5197 u93 93),Z1129,Z1129⟩,⟨Z2102,Z6406,Z2102,Z2102⟩,⟨(R u43 Z3018 43),(R Z7272 u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z495,(R (R (R Z4548 u62 62) u93 93) u126 126),Z495,Z495⟩,⟨Z1321,Z5398,Z1321,Z1321⟩,⟨(R u45 Z2301 45),(R (R Z6767 u16 16) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,Z7415,Z3359,Z3359⟩⟩,⟨⟨(R Z747 u16 16),(R Z4856 u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1519,Z5690,Z1519,Z1519⟩,⟨(R u113 Z2516 113),(R Z6934 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3593,Z7598,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z166,Z3868,Z166,Z166⟩,⟨Z1008,Z5039,Z1008,Z1008⟩,⟨Z1943,(R Z6122 u88 88),Z1943,Z1943⟩,⟨Z2787,Z7141,Z2787,Z2787⟩⟩,⟨⟨Z335,Z4196,Z335,Z335⟩,⟨(R u23 Z1153 23),Z5242,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2202,(R Z6452 u88 88),Z2202,Z2202⟩,⟨(R u64 Z3065 64),(R Z7311 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4688 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1352,Z5451,Z1352,Z1352⟩,⟨(R u109 Z2323 109),Z6809,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3436,(R Z7444 u92 92),Z3436,Z3436⟩⟩,⟨⟨Z812,Z4895,Z812,Z812⟩,⟨Z1588,(R (R (R Z5752 u62 62) u93 93) u126 126),Z1588,Z1588⟩,⟨(R u113 Z2550 113),Z6964,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3653,(R (R Z7647 u88 88) u92 92),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7655 u88 88),(R u1 Z18 1)⟩,⟨(R u96 Z823 96),(R Z4904 u78 78),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1604 96),(R (R (R Z5809 u62 62) u100 100) u126 126),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2555 113),Z6969,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z178,Z3883,Z178,Z178⟩,⟨Z1025,Z5048,Z1025,Z1025⟩,⟨Z1959,(R Z6148 u104 104),Z1959,Z1959⟩,⟨(R u120 Z2819 120),Z7167,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4218 u100 100),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1158 23),(R Z5249 u100 100),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2212 43),(R Z6464 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3080,(R Z7321 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4723 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1357 u92 92),(R Z5476 u100 100),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2328 109),(R Z6821 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,Z7454,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7743 u92 92),Z35⟩,⟨Z920,(R (R Z4935 u62 62) u126 126),Z920,Z920⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5855 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,Z7004,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5094 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1996,(R Z6240 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2928 113),Z7202,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4328 u93 93),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1255,(R (R Z5301 u62 62) u126 126),Z1255,Z1255⟩,⟨(R u107 Z2236 107),Z6584,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3220 64),(R (R Z7338 u16 16) u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z596,(R Z4765 u78 78),Z596,Z596⟩,⟨Z1404,(R (R Z5508 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6870 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3503,Z7514,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,Z4961,Z970,Z970⟩,⟨Z1784,(R Z6006 u104 104),Z1784,Z1784⟩,⟨Z2681,(R (R Z7058 u16 16) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z268,(R (R Z4114 u62 62) u126 126),Z268,Z268⟩,⟨Z1110,(R (R (R (R Z5163 u62 62) u78 78) u100 100) u126 126),Z1110,Z1110⟩,⟨Z2050,Z6350,Z2050,Z2050⟩,⟨Z2992,Z7246,Z2992,Z2992⟩⟩,⟨⟨Z463,Z4494,Z463,Z463⟩,⟨Z1309,(R Z5382 u100 100),Z1309,Z1309⟩,⟨(R u43 Z2252 43),Z6735,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3321,(R (R Z7377 u16 16) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u109 Z659 109),Z4801,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1434 u32 32),(R (R Z5645 u62 62) u126 126),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u49 Z2499 49),(R Z6919 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3574,(R Z7570 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,(R Z5007 u93 93),Z997,Z997⟩,⟨Z1863,Z6076,Z1863,Z1863⟩,⟨(R Z2757 u56 56),(R Z7115 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z300,(R Z4158 u78 78),Z300,Z300⟩,⟨Z1141,Z5207,Z1141,Z1141⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6418,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3035 107),(R (R Z7295 u16 16) u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4616 u62 62) u100 100) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1326,(R (R Z5410 u62 62) u126 126),Z1326,Z1326⟩,⟨(R u45 Z2310 45),Z6780,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3393,(R (R Z7424 u88 88) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z756,(R Z4873 u100 100),Z756,Z756⟩,⟨(R Z1540 u32 32),(R (R Z5705 u62 62) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u49 Z2523 49),Z6941,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3602,Z7603,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R (R Z7667 u88 88) u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4909 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5821 u62 62) u126 126),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2575,(R Z6974 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z188,Z3888,Z188,Z188⟩,⟨(R Z1038 u88 88),(R Z5061 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,Z6164,Z1967,Z1967⟩,⟨(R Z2839 u87 87),(R (R Z7178 u16 16) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z356,Z4232,Z356,Z356⟩,⟨(R u23 Z1162 23),(R Z5262 u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2222 43),(R Z6476 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7325 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z565,Z4734,Z565,Z565⟩,⟨Z1364,Z5483,Z1364,Z1364⟩,⟨(R u45 Z2333 45),(R Z6839 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,Z7459,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7752 u92 92),(R u1 Z39 1)⟩,⟨Z924,(R Z4941 u93 93),Z924,Z924⟩,⟨Z1746,(R (R Z5868 u62 62) u126 126),Z1746,Z1746⟩,⟨(R Z2651 u56 56),Z7009,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4054,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1098,(R Z5101 u78 78),Z1098,Z1098⟩,⟨Z2017,(R (R Z6256 u16 16) u92 92),Z2017,Z2017⟩,⟨Z2946,Z7216,Z2946,Z2946⟩⟩,⟨⟨Z390,(R (R Z4364 u62 62) u126 126),Z390,Z390⟩,⟨Z1276,(R (R Z5312 u62 62) u126 126),Z1276,Z1276⟩,⟨(R u107 Z2240 107),Z6676,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3252,(R (R Z7343 u16 16) u92 92),Z3252,Z3252⟩⟩,⟨⟨Z609,Z4772,Z609,Z609⟩,⟨(R Z1410 u92 92),Z5597,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2435,(R Z6889 u88 88),Z2435,Z2435⟩,⟨Z3531,(R Z7526 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z984 u87 87),(R Z4982 u100 100),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1833 u100 100),Z6020,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u113 Z2708 113),(R Z7085 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,(R Z4126 u78 78),Z277,Z277⟩,⟨Z1114,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1114,Z1114⟩,⟨Z2056,Z6366,Z2056,Z2056⟩,⟨Z2996,(R Z7252 u92 92),Z2996,Z2996⟩⟩,⟨⟨Z475,Z4512,Z475,Z475⟩,⟨Z1314,(R (R (R Z5388 u62 62) u100 100) u126 126),Z1314,Z1314⟩,⟨(R u107 Z2274 107),Z6739,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3326,(R Z7401 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4811 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1439 u32 32),(R Z5658 u93 93),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u113 Z2508 113),(R Z6923 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3582,(R Z7574 u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z159,Z3848,Z159,Z159⟩,⟨Z1001,(R Z5024 u100 100),Z1001,Z1001⟩,⟨(R u45 Z1905 45),Z6096,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2764 120),(R Z7128 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z309,(R Z4168 u78 78),Z309,Z309⟩,⟨(R Z1145 u88 88),Z5219,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2177,(R Z6428 u104 104),Z2177,Z2177⟩,⟨(R u107 Z3044 107),(R Z7302 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4644 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1339,(R Z5432 u93 93),Z1339,Z1339⟩,⟨(R u109 Z2314 109),Z6793,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3413,(R Z7429 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z773,Z4880,Z773,Z773⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R Z5724 u93 93) u100 100),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u49 Z2527 49),(R Z6947 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3632,Z7610,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R Z7694 u92 92),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),Z5836,(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨(R u113 Z2602 113),(R Z6978 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z192 u100 100),(R Z3980 u78 78),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u23 Z1044 23),(R Z5075 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1988,(R Z6188 u88 88),Z1988,Z1988⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7189,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z363,Z4252,Z363,Z363⟩,⟨(R u23 Z1169 23),(R Z5267 u93 93),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u107 Z2226 107),(R Z6496 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3105,(R Z7329 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z581,Z4743,Z581,Z581⟩,⟨Z1383,Z5488,Z1383,Z1383⟩,⟨(R u109 Z2356 109),(R Z6846 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3467,Z7492,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7777,(R u1 Z43 1)⟩,⟨Z930,Z4947,Z930,Z930⟩,⟨Z1774,Z5960,Z1774,Z1774⟩,⟨(R u120 Z2659 120),Z7032,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1102,(R Z5133 u78 78),Z1102,Z1102⟩,⟨Z2022,Z6296,Z2022,Z2022⟩,⟨(R Z2971 u62 62),(R Z7227 u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4462 u62 62) u126 126),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1296,Z5347,Z1296,Z1296⟩,⟨(R u43 Z2244 43),(R Z6715 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3261 u128 128),(R (R Z7354 u16 16) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4788 u93 93),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1417,Z5626,Z1417,Z1417⟩,⟨(R Z2483 u104 104),Z6902,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3548,Z7535,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z113,Z3810,Z113,Z113⟩,⟨Z989,Z4988,Z989,Z989⟩,⟨Z1849,Z6044,Z1849,Z1849⟩,⟨(R u113 Z2718 113),Z7092,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z289,(R Z4138 u78 78),Z289,Z289⟩,⟨Z1126,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1126,Z1126⟩,⟨Z2064,Z6392,Z2064,Z2064⟩,⟨(R u43 Z3005 43),Z7260,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z484,(R Z4532 u93 93),Z484,Z484⟩,⟨Z1318,Z5394,Z1318,Z1318⟩,⟨(R u45 Z2298 45),Z6756,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3349,(R Z7411 u88 88),Z3349,Z3349⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4836 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1489,(R Z5679 u100 100),Z1489,Z1489⟩,⟨(R u113 Z2512 113),(R Z6929 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3587,(R Z7589 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z163,Z3860,Z163,Z163⟩,⟨Z1005,Z5033,Z1005,Z1005⟩,⟨(R u109 Z1930 109),Z6116,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2776 120),Z7138,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z330,(R Z4188 u78 78),Z330,Z330⟩,⟨(R u23 Z1150 23),(R Z5236 u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2197,Z6440,Z2197,Z2197⟩,⟨(R u64 Z3059 64),(R (R Z7308 u16 16) u88 88),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4685 u62 62) u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1343,Z5446,Z1343,Z1343⟩,⟨(R u109 Z2319 109),(R Z6800 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3432,(R Z7434 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z808,Z4886,Z808,Z808⟩,⟨Z1585,(R Z5744 u93 93),Z1585,Z1585⟩,⟨(R u49 Z2531 49),(R Z6961 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R (R Z7643 u88 88) u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3713,(R Z7736 u92 92),(R u65 Z30 65)⟩,⟨Z905,(R Z4928 u100 100),Z905,Z905⟩,⟨Z1678,(R (R Z5850 u62 62) u126 126),Z1678,Z1678⟩,⟨(R u113 Z2613 113),(R Z6993 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3992,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (R Z5086 u62 62) u78 78) u126 126),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1992 u104 104),Z6200,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2893,Z7193,Z2893,Z2893⟩⟩,⟨⟨Z372,Z4296,Z372,Z372⟩,⟨(R u23 Z1204 23),Z5289,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u107 Z2230 107),(R Z6540 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3145 109),(R (R Z7334 u16 16) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4752 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1398,Z5496,Z1398,Z1398⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6853,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3493,(R Z7507 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,Z7792,(R u65 Z63 65)⟩,⟨Z934,(R Z4955 u93 93),Z934,Z934⟩,⟨(R Z1779 u100 100),Z5980,(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u120 Z2667 120),Z7051,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z261,Z4092,Z261,Z261⟩,⟨Z1106,(R (R Z5145 u78 78) u93 93),Z1106,Z1106⟩,⟨(R Z2044 u104 104),(R Z6312 u92 92),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2982,(R Z7234 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z437 65),(R Z4480 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1305 u93 93),(R Z5365 u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2248 43),(R Z6725 u104 104),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R Z7365 u16 16),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4794,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1427,(R (R Z5636 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u49 Z2490 49),(R Z6911 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3557,Z7561,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R (R Z5000 u62 62) u126 126),Z993,Z993⟩,⟨Z1856,(R Z6056 u88 88),Z1856,Z1856⟩,⟨(R u113 Z2726 113),Z7104,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z296,(R (R Z4146 u78 78) u93 93),Z296,Z296⟩,⟨Z1131,(R Z5199 u100 100),Z1131,Z1131⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6408,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3019 43),Z7276,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z499,(R Z4592 u100 100),Z499,Z499⟩,⟨Z1322,Z5400,Z1322,Z1322⟩,⟨(R u45 Z2306 45),(R (R Z6769 u16 16) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3372,(R Z7417 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4857 u62 62) u93 93) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1524,(R (R Z5691 u62 62) u126 126),Z1524,Z1524⟩,⟨(R u113 Z2518 113),Z6937,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3594,(R Z7599 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z167,Z3875,Z167,Z167⟩,⟨Z1009,(R (R Z5040 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1944,(R Z6124 u88 88),Z1944,Z1944⟩,⟨(R u23 Z2807 23),Z7142,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z347 u87 87),Z4204,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1154 23),Z5244,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2203,(R (R Z6454 u88 88) u92 92),Z2203,Z2203⟩,⟨Z3067,(R Z7312 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4702 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1353,(R (R Z5452 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u109 Z2324 109),Z6810,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3439,(R (R Z7447 u92 92) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z813 96),(R (R Z4896 u62 62) u126 126),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u23 Z1589 23),(R (R (R Z5794 u62 62) u100 100) u126 126),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2551 113),(R Z6965 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3654,(R (R Z7648 u88 88) u92 92),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34880 ok34880)
