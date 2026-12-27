import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s28096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080966176089964602) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 8265096218100487585864) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 134153036005388) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 103365501976618) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 8264979101420431556638) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 1062965522482430002) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898653896) (lf 7231889370199221420052) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16846315707) (lf 882808893003563058) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970997764232) (lf 8855446054063609479208) (lf 87970997764232) (lf 87970997764232)) (node (lf 7010609527555859234970) (lf 6567806576947399835656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 93469226237994) (lf 794719) (lf 794719)) (node (lf 3424565) (lf 1153051260133146692) (lf 3424565) (lf 3424565))) (node (node (lf 1026913085091496068) (lf 7822347328837284118582) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 90170691190796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040680) (lf 8707655926492527198244) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 954875282128011340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 8855392031758801862734) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 103364831592462) (lf 1695823) (lf 1695823)) (node (lf 13577312605488242360368) (lf 846774598292095024) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 927828394254614662) (lf 8265060166213724373022) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825623061) (lf 87970057125896) (lf 3825623061) (lf 3825623061)) (node (lf 1098995421161226388) (lf 7010564470111323176980) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105585) (lf 114361826410552) (lf 2105585) (lf 2105585))) (node (node (lf 10805797013) (lf 837764097012875308) (lf 10805797013) (lf 10805797013)) (node (lf 12953575611) (lf 8781451894593591590920) (lf 12953575611) (lf 12953575611)) (node (lf 1925349) (lf 97867272749106) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 26940786663461) (lf 7600959380553625829434) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 90163711868940) (lf 13893181639) (lf 13893181639)) (node (lf 15638012073) (lf 140748494667812) (lf 15638012073) (lf 15638012073)) (lf 864780749256523806))) (node (node (node (lf 13221666949) (lf 1080987068958376032) (lf 13221666949) (lf 13221666949)) (node (lf 12819243151) (lf 116010422517772) (lf 12819243151) (lf 12819243151)) (node (lf 1071971074416623758) (lf 1062952875682791438) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419314385) (lf 140749299974192) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 7600833269868454576168) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930791) (lf 7010402333927667777544) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288969) (lf 936852086518841364) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 140753326932024) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399822) (lf 7822347323339725979692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564831) (lf 7674728314962298044424) (lf 1564831) (lf 1564831)) (node (lf 7852597349) (lf 134153036365940) (lf 7852597349) (lf 7852597349)) (lf 3318163)) (node (node (lf 57728186064937) (lf 954865383906115642) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485861384) (lf 855777391849848844) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9224444023324234301610) (lf 9003074047650059616292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 918828887084204067))) (node (node (node (lf 1122313) (lf 7527046288075924013086) (lf 1122313) (lf 1122313)) (node (lf 1071961176731369614) (lf 116011094540324) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192781) (lf 6272631656766815633428) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679253) (lf 8707908134668730171440) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080563219) (lf 8264979106917989695528) (lf 2080563219) (lf 2080563219)) (node (lf 4362543145) (lf 6125057697579801018376) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 1153055654958497812) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 1071971073140834384) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 837769594571014198) (lf 303139) (lf 303139)) (node (lf 141300197728417) (lf 936826793187459084) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443547813) (lf 1153012775078117412) (lf 16443547813) (lf 16443547813)) (lf 3178861)) (node (node (lf 1044931881915957384) (lf 8265069192104676802624) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1663051) (lf 936846584397053964) (lf 1663051) (lf 1663051)) (node (lf 1080994218401956012) (lf 1071960076548161574) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1008906383028650038)))) (node (node (node (node (lf 1138821) (lf 900825489529700416) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 1008916276016054344) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323595) (lf 1044949469739221004) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946281) (lf 855787294702420010) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 909820593553129611) (lf 7527136360068471586846) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1080969475564863656) (lf 134154579509304) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1990867) (lf 6567833605142233874452) (lf 1990867) (lf 1990867)) (node (lf 1711436586065756252) (lf 1098981675117740082) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10738630792) (lf 7084369473998944649260) (lf 10738630792) (lf 10738630792)) (node (lf 9224218816401005428890) (lf 792708304966385672) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517712) (lf 1062942981286101034) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 8781713142954398154832) (lf 3391803) (lf 3391803))) (node (node (lf 10847144904496058220550) (lf 8265096208204882935862) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713432342661) (lf 10737877004) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282160193960214593576) (lf 846774597486788644) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391869))) (node (node (node (lf 2483101701) (lf 1080976073842098252) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1080977168588996686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465358) (lf 7674593210272011567118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107217) (lf 8707664940288851722288) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288457225) (lf 8855364983772758523934) (lf 3288457225) (lf 3288457225)) (node (lf 7852154901) (lf 801715503818178568) (lf 7852154901) (lf 7852154901)) (node (lf 974937) (lf 8707664924895688933396) (lf 974937) (lf 974937)) (node (lf 17248952545) (lf 134153036005432) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832378005) (lf 7822284272944942678060) (lf 14832378005) (lf 14832378005)) (node (lf 12953575583) (lf 1044909887320424456) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 1098976176351641650) (lf 1925351) (lf 1925351)) (lf 3424585)) (node (node (lf 31339370061863) (lf 900822188377571386) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 936838887815544844) (lf 13893165191) (lf 13893165191)) (node (lf 7315742795) (lf 1044938478649671716) (lf 7315742795) (lf 7315742795)) (lf 954870333990141982))) (node (node (node (lf 1006706695) (lf 6346436652957855711262) (lf 1006706695) (lf 1006706695)) (node (lf 11476983951) (lf 17181597708) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412365) (lf 8707800029585975410702) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464107210014928) (lf 1044938479454978096) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013756563) (lf 774711503206318120) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 6493920521460625080328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007699) (lf 140750106034196) (lf 1007699) (lf 1007699)) (node (lf 3293453) (lf 1044939579771912254) (lf 3293453) (lf 3293453))) (node (node (lf 105014166282383) (lf 8265096202707324796972) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047669808) (lf 9002947931467330224136) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 140751448309840) (lf 7315693637) (lf 7315693637)) (lf 3473761)) (node (node (lf 92919941079177) (lf 7527172407557188288576) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 140748897206284) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 6567833615037838524454) (lf 62129722466349) (lf 62129722466349)) (lf 1008900885470511148))) (node (node (node (lf 11342520455) (lf 774706005648179230) (lf 11342520455) (lf 11342520455)) (node (lf 35737416605737) (lf 950357389318963242) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223433) (lf 846766899831537684) (lf 6510223433) (lf 6510223433)) (node (lf 134706416615636) (lf 9003074054247129382960) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302679) (lf 8265006128515753967656) (lf 1302679) (lf 1302679)) (node (lf 11585104751532957909034) (lf 7231862342004387381256) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 801730904363253796) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 1071984267280367720) (lf 3211559) (lf 3211559))) (node (node (lf 1351843) (lf 7822284278442500816950) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151776) (lf 738671705165299724) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 846770199440212004) (lf 7047274535) (lf 7047274535)) (lf 3342701)) (node (node (lf 10994736881380184383522) (lf 8855392024062220468288) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13893214411) (lf 140749434142732) (lf 13893214411) (lf 13893214411)) (node (lf 1648379043718709350) (lf 8781695105466144456742) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 100066497888310)))) (node (node (node (node (lf 1138823) (lf 954868685058244672) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 8855365009061525962828) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960662733) (lf 1099008059235991564) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856913457) (lf 1062952877561839658) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 8855301933377975222302) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 17181597884) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632900) (lf 7674638249566820237332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249034431) (lf 8707908135768241799218) (lf 17249034431) (lf 17249034431))) (node (node (lf 1269907) (lf 8264961094718503436332) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 8560081958509419560968) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 96767761121328) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375425) (lf 8781713156148537688168) (lf 3375425) (lf 3375425))) (node (node (lf 11342766215) (lf 1080963974449463350) (lf 11342766215) (lf 11342766215)) (node (lf 117111747289221) (lf 127554087092236) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257833) (lf 9002812838871671652388) (lf 15638257833) (lf 15638257833)) (lf 3506557))) (node (node (node (lf 4630618117) (lf 1008919577168183374) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025444) (lf 1080987064193646688) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131405666967751) (lf 846773496498749454) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419363537) (lf 103365904629808) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5435924489) (lf 8855446048566051340318) (lf 5435924489) (lf 5435924489)) (node (lf 7852040213) (lf 936823494652559368) (lf 7852040213) (lf 7852040213)) (node (lf 581655) (lf 855765297222058004) (lf 581655) (lf 581655)) (node (lf 3187075) (lf 1062963868517138488) (lf 3187075) (lf 3187075))) (node (node (lf 120957017735316) (lf 7600959372857044434988) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015911309471) (lf 882808890184990728) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925315) (lf 129753110380600) (lf 1925315) (lf 1925315)) (lf 3359055)) (node (node (lf 57728185999399) (lf 8855355991966666555450) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 140748494503948) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 140750106165284) (lf 16040960235) (lf 16040960235)) (lf 1080971123556745246))) (node (node (node (lf 10134560903) (lf 7527028273677414498334) (lf 10134560903) (lf 10134560903)) (node (lf 16040419471) (lf 1062965520469164052) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434569) (lf 765699907515662356) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445818463007429755056) (lf 140750106263600) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220755) (lf 7822239234749645635624) (lf 1220755) (lf 1220755)) (node (lf 104465887019174) (lf 7674512142180183867400) (lf 104465887019174) (lf 104465887019174)) (node (lf 104576584825608356753915930) (lf 8707800032884510294036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522833) (lf 936856487249707076) (lf 3522833) (lf 3522833))) (node (node (lf 855771350710796430) (lf 1008900882853265452) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926222979120) (lf 87970459795468) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906709733) (lf 140753864228980) (lf 15906709733) (lf 15906709733)) (lf 3162467)) (node (node (lf 97318121808009) (lf 8855337980866691924032) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 855780690384781324) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 1153018272770555942) (lf 130307900154029) (lf 130307900154029)) (lf 837769597188259894))) (node (node (node (lf 13490266249) (lf 7822239229252087496734) (lf 13490266249) (lf 13490266249)) (node (lf 7583703085) (lf 1044951123436044330) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595533) (lf 8707601874500905631764) (lf 132505178595533) (lf 132505178595533)) (node (lf 1999080) (lf 103366038847538) (lf 1999080) (lf 1999080))) (node (node (lf 12282159251) (lf 8855337967672552390696) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559979) (lf 1153011673687425032) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241820749) (lf 1062939682751217700) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 1099008064067895404) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 7600959378354602573878) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 801722100888010764) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 9002776810074652622884) (lf 15638257831) (lf 15638257831)) (lf 3342703)) (node (node (lf 12550774955) (lf 1080969472007602240) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 134148203675660) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 7010555475006696325162) (lf 16175194347) (lf 16175194347)) (lf 900822190994817082)))) (node (node (node (node (lf 1335435) (lf 105564056027200) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 954875279510765644) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062963875027697860) (lf 738678309348737038) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129722499121) (lf 8707800044979138199594) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892706443) (lf 8265042151815214858270) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 140751650029648) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 9002803822876323872788) (lf 134704470204565) (lf 134704470204565)) (node (lf 17181917374) (lf 1153051258925187122) (lf 17181917374) (lf 17181917374))) (node (node (lf 10671579275) (lf 7379535393577343860780) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 7231925392399170682888) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 1044931881311469616) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 15503515783) (lf 7822284280641524072506) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 17181179916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241449) (lf 936838887815708708) (lf 15638241449) (lf 15638241449)) (lf 878296495940796446))) (node (node (node (lf 10000343173) (lf 1008922875703066708) (lf 10000343173) (lf 10000343173)) (node (lf 16040468651) (lf 116008409006092) (lf 16040468651) (lf 16040468651)) (node (lf 131405532684431) (lf 936826793187803150) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856689) (lf 1044931877552980016) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1225023082331226124) (lf 6862963506918730334248) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1387172460662915092) (lf 6124958618387998687240) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1630359) (lf 1098959680723943444) (lf 1630359) (lf 1630359)) (node (lf 3318163) (lf 1062977062656868408) (lf 3318163) (lf 3318163))) (node (node (lf 120958896832660) (lf 7822338316140471222316) (lf 120958896832660) (lf 120958896832660)) (node (lf 12819325087) (lf 1071960074534895624) (lf 12819325087) (lf 12819325087)) (node (lf 1597603) (lf 114361827065936) (lf 1597603) (lf 1597603)) (lf 3490133)) (node (node (lf 57727649128485) (lf 8855364999165921312826) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 792726996127137804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846282987) (lf 9002947946860493013028) (lf 16846282987) (lf 16846282987)) (lf 878296496611885096))) (node (node (node (lf 13355835527) (lf 6715389548831227346974) (lf 13355835527) (lf 13355835527)) (node (lf 16040583311) (lf 950352990869733412) (lf 16040583311) (lf 16040583311)) (node (lf 7583965263) (lf 103364831641620) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 8707800048277673082928) (lf 16443662515) (lf 16443662515))) (node (node (lf 1745045) (lf 7084387486198430908456) (lf 1745045) (lf 1745045)) (node (lf 855784546461073558) (lf 792721504474628104) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810587) (lf 8781695095570539806740) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 1098986073835339844) (lf 3490079) (lf 3490079))) (node (node (lf 12953329823) (lf 7600896327959819272246) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744817) (lf 792711602964119564) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 846768000416923684) (lf 16443613413) (lf 16443613413)) (lf 3211625)) (node (node (lf 792726454291169416) (lf 8265060184905422045248) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 936859236700815496) (lf 140749299908620) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 882808892198256678) (lf 130307497500845) (lf 130307497500845)) (lf 927841589735833654))) (node (node (node (lf 2885787659) (lf 7084387480700872769566) (lf 2885787659) (lf 2885787659)) (node (lf 7583834161) (lf 1098994319367241776) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353741) (lf 6494019607249497178132) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389615675) (lf 1062947375842525234) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805764245) (lf 8265069178910537269288) (lf 10805764245) (lf 10805764245)) (node (lf 103916399583387) (lf 7674593206973476683784) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843421) (lf 765703206855852070) (lf 1843421) (lf 1843421)) (node (lf 3326251) (lf 7674728344649111994430) (lf 3326251) (lf 3326251))) (node (node (lf 125905424130181) (lf 7822338321638029361206) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 1044916484389896204) (lf 1663171) (lf 1663171)) (node (lf 1071984270166769830) (lf 846773497975144484) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3457393)) (node (node (lf 15772115115) (lf 7822347338732888768584) (lf 15772115115) (lf 15772115115)) (node (lf 59928820162629) (lf 114361826410508) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974511) (lf 801734195918815274) (lf 1974511) (lf 1974511)) (lf 954865386523361338))))) (node (node (node (node (node (lf 90119) (lf 1080971125435793466) (lf 90119) (lf 90119)) (node (lf 26941055131661) (lf 8855392028460266979400) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 17181409292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958119) (lf 1062942977796014122) (lf 1958119) (lf 1958119))) (node (node (lf 13624270987) (lf 8855274911780210950174) (lf 13624270987) (lf 13624270987)) (node (lf 12953460905) (lf 1098994319501459506) (lf 12953460905) (lf 12953460905)) (node (lf 696403) (lf 8560054943508725055508) (lf 696403) (lf 696403)) (node (lf 16846250171) (lf 936852088532107314) (lf 16846250171) (lf 16846250171))) (node (node (lf 10738647188) (lf 1008898683830009896) (lf 10738647188) (lf 10738647188)) (node (lf 9224227824150620029098) (lf 846770197561163784) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 103365502828586) (lf 778319) (lf 778319)) (node (lf 3506485) (lf 8707908152260916215888) (lf 3506485) (lf 3506485))) (node (node (lf 1026915284114751620) (lf 8265069186607118663734) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 91270202834956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807456308923179341512744) (lf 9002803831672416895012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3187075))) (node (node (node (lf 1089541) (lf 954875284275494988) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 954876379022393422) (lf 130304812916909) (lf 130304812916909)) (node (lf 61028331806735) (lf 846766899428884494) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312604388730732592) (lf 7231925414389403238448) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1006739465) (lf 8855355976573503766558) (lf 1006739465) (lf 1006739465)) (node (lf 7852204083) (lf 738665108095467528) (lf 7852204083) (lf 7852204083)) (node (lf 9003002017000365523092) (lf 7231925398996240449556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105569) (lf 127555966140472) (lf 2105569) (lf 2105569))) (node (node (lf 12684894363) (lf 7379562415175108132908) (lf 12684894363) (lf 12684894363)) (node (lf 12953575611) (lf 9002812823478508863496) (lf 12953575611) (lf 12953575611)) (node (lf 1990885) (lf 103366039699506) (lf 1990885) (lf 1990885)) (lf 3227973)) (node (node (lf 31338833174565) (lf 7822320309438543102010) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 103365099159564) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 855787294299766820) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 878307491057238046))) (node (node (node (lf 13221798021) (lf 123156242071648) (lf 13221798021) (lf 13221798021)) (node (lf 16040583345) (lf 14160429068) (lf 16040583345) (lf 16040583345)) (node (lf 1071970524325265550) (lf 140750105985038) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419314353) (lf 855787295105073200) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10134659219) (lf 7822194198753371848744) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 7674485120582419595272) (lf 34638307680295) (lf 34638307680295)) (node (lf 761931) (lf 1044938477575929876) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 140753863868472) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777367054) (lf 8265069181109560524844) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 8560226073697495678984) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 17181409440) (lf 7047258181) (lf 7047258181)) (lf 3375457)) (node (node (lf 57727649128457) (lf 8855446063959214129210) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 936842186350477324) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1153051257985663012) (lf 1941613) (lf 1941613)) (lf 918828892922937388))) (node (node (node (lf 4899020805) (lf 7822194193255813709854) (lf 4899020805) (lf 4899020805)) (node (lf 1071961176731336846) (lf 1098994318561935396) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510223437) (lf 6493992585651732906004) (lf 6510223437) (lf 6510223437)) (node (lf 8389566549) (lf 8781695110963702595632) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080563207) (lf 8855274917277769089064) (lf 2080563207) (lf 2080563207)) (node (lf 1531963) (lf 6493992579054663139336) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 747687708834709540) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 1098992670905106512) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 7379562420672666271798) (lf 319523) (lf 319523)) (node (lf 141300197630113) (lf 1071934784021839884) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369543845) (lf 6494019616045590200356) (lf 15369543845) (lf 15369543845)) (lf 3195245)) (node (node (lf 1044931881915941000) (lf 8855365002464456196160) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302231115) (lf 1044932977064558604) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 140750106181670) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1008913531129298998)))) (node (node (node (node (lf 1204357) (lf 927847087293972544) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 1080973870054113352) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 1062963868517138444) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 882808892466692138) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3020005387) (lf 7600923336363444011038) (lf 3020005387) (lf 3020005387)) (node (lf 1466419) (lf 114361826435152) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 792714902036152340) (lf 1728659) (lf 1728659)) (node (lf 1711436586065690716) (lf 140750106279986) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1269787) (lf 7527091331768779194412) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 846773496096096264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517712) (lf 1098971778305130538) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506491) (lf 1153051260938453072) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120682653817520134) (lf 8855392018564662329398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 12617777164) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175145191) (lf 7010564478907416199204) (lf 16175145191) (lf 16175145191)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 112161125793868) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907620) (lf 8855446078252865290324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929432590) (lf 846770197963816974) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107185) (lf 8781451916583824146480) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435940873) (lf 8265096195010743402526) (lf 5435940873) (lf 5435940873)) (node (lf 3825508373) (lf 103363219914760) (lf 3825508373) (lf 3825508373)) (node (lf 729111) (lf 9002812830075578630164) (lf 729111) (lf 729111)) (node (lf 17248952513) (lf 17181409336) (lf 17248952513) (lf 17248952513))) (node (node (lf 14832607393) (lf 8265006130714777223212) (lf 14832607393) (lf 14832607393)) (node (lf 1581247) (lf 1098953083654176776) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 140749435043890) (lf 1990887) (lf 1990887)) (lf 3342667)) (node (node (lf 26940786663433) (lf 7600977394952135344186) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503777927) (lf 1044925280483049484) (lf 15503777927) (lf 15503777927)) (node (lf 7315742763) (lf 1062952877159186468) (lf 7315742763) (lf 7315742763)) (lf 1008895937332641822))) (node (node (node (lf 2617319431) (lf 6715371534432717832222) (lf 2617319431) (lf 2617319431)) (node (lf 16040419495) (lf 950352989795991572) (lf 16040419495) (lf 16040419495)) (node (lf 62127843434573) (lf 8781587005880947834894) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014896) (lf 1062952877964492848) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7748434236364146507923) (lf 6863008542915004121128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 6567707497755597504520) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 7674701299961603538964) (lf 1007691) (lf 1007691)) (node (lf 3326221) (lf 1062953978281427006) (lf 3326221) (lf 3326221))) (node (node (lf 720663361889681550) (lf 8855392013067104190508) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 175926223028280) (lf 1153035862943596552) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693605) (lf 1062977066146562152) (lf 7315693605) (lf 7315693605)) (lf 3490145)) (node (node (lf 128104447402149) (lf 7600959383852160712768) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 801737494051029004) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 792724797640802342) (lf 68726792233005) (lf 68726792233005)) (lf 1008913530458210348))) (node (node (node (lf 13490004103) (lf 6863008537417445982238) (lf 13490004103) (lf 13490004103)) (node (lf 3288703017) (lf 116009885696042) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 7010501419716539875348) (lf 7583965257) (lf 7583965257)) (node (lf 17248985321) (lf 1153051258790969392) (lf 17248985321) (lf 17248985321))) (node (node (lf 1237127) (lf 8855301938875533361192) (lf 1237127) (lf 1237127)) (node (lf 11585104751532957909018) (lf 7674584199774221926408) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321749) (lf 90170691354660) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 1099005865044639848) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 8265006136212335362102) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595480224) (lf 747678904554258444) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449927719) (lf 7010528450110397169700) (lf 7449927719) (lf 7449927719)) (lf 3162479)) (node (node (lf 10994736873683535806474) (lf 954868682440998976) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772262603) (lf 12616925196) (lf 15772262603) (lf 15772262603)) (node (lf 13503521126143666995278) (lf 6567833617236861780010) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 107214598537270)))) (node (node (node (node (lf 1204359) (lf 954870336271843392) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 927853681746493516) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 140753326931980) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856716849) (lf 1071960076816597034) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080497675) (lf 864777998195752990) (lf 2080497675) (lf 2080497675)) (node (lf 133603213598867) (lf 1098994320709419076) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762089264516544363790356) (lf 8560081965106489327636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248936127) (lf 8781695112063214223410) (lf 17248936127) (lf 17248936127))) (node (node (lf 1269899) (lf 8855256905078282829868) (lf 1269899) (lf 1269899)) (node (lf 105565801365676) (lf 1153018270757289992) (lf 105565801365676) (lf 105565801365676)) (node (lf 141302345375905) (lf 103365905481776) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408193) (lf 1153052362060709992) (lf 3408193) (lf 3408193))) (node (node (lf 15503532199) (lf 7379562422871689527354) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172896167502018) (lf 129753110380556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608430249) (lf 1153019372147982372) (lf 128108608430249) (lf 128108608430249)) (lf 3539325))) (node (node (node (lf 2483200005) (lf 1008919579315667022) (lf 2483200005) (lf 2483200005)) (node (lf 11879669927) (lf 950352988990685192) (lf 11879669927) (lf 11879669927)) (node (lf 114912858267791) (lf 7674638246268285353998) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191877809) (lf 855780690384846896) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219405) (lf 1008893186271871006) (lf 5436219405) (lf 5436219405)) (node (lf 1387139474911428628) (lf 140746615259144) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 974871) (lf 882786895388934164) (lf 974871) (lf 974871)) (node (lf 3195139) (lf 1071971067906097208) (lf 3195139) (lf 3195139))) (node (node (lf 990895282853200020) (lf 8265042159511796252716) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819325111) (lf 936852085713534984) (lf 12819325111) (lf 12819325111)) (node (lf 1925283) (lf 134151156957240) (lf 1925283) (lf 1925283)) (lf 3457359)) (node (node (lf 57727112241161) (lf 918836586887086138) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 801731996492808204) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846266603) (lf 7674701308757696561188) (lf 16846266603) (lf 16846266603)) (lf 89620801880094))) (node (node (node (lf 11208302727) (lf 8264898036627138740254) (lf 11208302727) (lf 11208302727)) (node (lf 12819161231) (lf 116009886548010) (lf 12819161231) (lf 12819161231)) (node (lf 5436465225) (lf 792721505279934484) (lf 5436465225) (lf 5436465225)) (node (lf 1990771) (lf 7674728336952530599984) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 8264961092519480180776) (lf 14295408787) (lf 14295408787)) (node (lf 104465887019158) (lf 8707529810309797806088) (lf 104465887019158) (lf 104465887019158)) (node (lf 1810643) (lf 9002947938064399990804) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 1044942878306795588) (lf 3359007) (lf 3359007))) (node (node (lf 1319071) (lf 7084387493895012302902) (lf 1319071) (lf 1319071)) (node (lf 106115691421873) (lf 738668406630367244) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443580645) (lf 6272640672762163413028) (lf 16443580645) (lf 16443580645)) (lf 3195235)) (node (node (lf 128104984289445) (lf 900825486912454720) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 936845484885409804) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823949) (lf 103365233541158) (lf 132507057823949) (lf 132507057823949)) (lf 878304194132918326))) (node (node (node (lf 900812293645844612) (lf 8264961087021922041886) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477609) (lf 1098994318964588586) (lf 4362477609) (lf 4362477609)) (node (lf 123709085573321) (lf 9002749779680795328532) (lf 123709085573321) (lf 123709085573321)) (node (lf 2097384) (lf 855781789896474674) (lf 2097384) (lf 2097384))) (node (node (lf 10671546503) (lf 900812292772921384) (lf 10671546503) (lf 10671546503)) (node (lf 103916399648939) (lf 6494001586253917896712) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 1071946882005975076) (lf 8389369941) (lf 8389369941)) (node (lf 3195179) (lf 140753327587436) (lf 3195179) (lf 3195179))) (node (node (lf 3020234789) (lf 8265042165009354391606) (lf 3020234789) (lf 3020234789)) (node (lf 614467) (lf 81367618715660) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1153014974101405732) (lf 16040911047) (lf 16040911047)) (lf 3375473)) (node (node (lf 11611234443) (lf 7600977402648716738632) (lf 11611234443) (lf 11611234443)) (node (lf 15772246155) (lf 17180327948) (lf 15772246155) (lf 15772246155)) (node (lf 16175194347) (lf 8707655929791062081578) (lf 16175194347) (lf 16175194347)) (lf 900827140340645946)))) (node (node (node (node (lf 1597579) (lf 107215269625920) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 8855446073854818779212) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815690) (lf 747685508603494414) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129454063665) (lf 9003074050948594499626) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671480967) (lf 8855337962174994251806) (lf 10671480967) (lf 10671480967)) (node (lf 1089973376418857106) (lf 1099008065611399276) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364932) (lf 1153018271562596372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140754267521214) (lf 1153055656971763762) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 12550660251) (lf 7527109346167288709164) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 7674647250169005228040) (lf 35738356211743) (lf 35738356211743)) (node (lf 876647) (lf 1062946279820984368) (lf 876647) (lf 876647)) (lf 3522881)) (node (node (lf 127005875298439) (lf 8265006138411358617658) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 765702099425329164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 1044925280483213348) (lf 128108474212521) (lf 128108474212521)) (lf 819744752982736926))) (node (node (node (lf 11074084997) (lf 1008922877850550356) (lf 11074084997) (lf 11074084997)) (node (lf 12819243175) (lf 116009482878988) (lf 12819243175) (lf 12819243175)) (node (lf 1071971074416656582) (lf 882808890587643918) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419347153) (lf 1062946276330897456) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1225023082331226120) (lf 7084324435803647606824) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1499191) (lf 6493893499862860808200) (lf 1499191) (lf 1499191)) (node (lf 14094483606) (lf 140747420925972) (lf 14094483606) (lf 14094483606)) (node (lf 3350935) (lf 1071984262045827128) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 8265060173910305767468) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 1098981672299167752) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 127555966599272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359067)) (node (node (lf 31338833158153) (lf 927843786141843514) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 801734195516096524) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 1153035864822644772) (lf 16040943819) (lf 16040943819)) (lf 837761900606865448))) (node (node (node (lf 11208417415) (lf 6862963501421172195358) (lf 11208417415) (lf 11208417415)) (node (lf 855780697633505422) (lf 950356289404665892) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750395977) (lf 1062937482922655764) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 8781587024572645507120) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 7527109343968265453608) (lf 14295408773) (lf 14295408773)) (node (lf 4362543159) (lf 103364831543304) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 8781713109969049321492) (lf 1728715) (lf 1728715)) (node (lf 3522847) (lf 140750643232836) (lf 3522847) (lf 3522847))) (node (node (lf 1581217) (lf 7822257256844736544822) (lf 1581217) (lf 1581217)) (node (lf 141300197744801) (lf 78069083783180) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676933) (lf 7674593222366639472676) (lf 15906676933) (lf 15906676933)) (lf 3228009)) (node (node (lf 1044931881915957412) (lf 8855355995265201438784) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044945627757707400) (lf 97860293378060) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994218402152652) (lf 936852087726800934) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 927848737836482614))) (node (node (node (lf 2885804043) (lf 7379535385880762466334) (lf 2885804043) (lf 2885804043)) (node (lf 11216124835161333661736) (lf 140751649767472) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1008921229322191048) (lf 6567806583544469602324) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056435) (lf 1098976173398360114) (lf 2056435) (lf 2056435))) (node (node (lf 10134659209) (lf 8855364989270316662824) (lf 10134659209) (lf 10134659209)) (node (lf 138001394393259) (lf 8560036922513145774088) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832804045) (lf 1062940782262845478) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 8707800055974254477374) (lf 3178801) (lf 3178801))) (node (node (lf 774711505958748292) (lf 8265060179407863906358) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 1062930883167813644) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7010555471708161441828) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 15771984011) (lf 8265069196502723313736) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 127555966140428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194319) (lf 846774597889441834) (lf 16175194319) (lf 16175194319)) (lf 954870335869190202))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 102265521143866) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416811) (lf 954873080487510088) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114897932) (lf 936853181466918924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958095) (lf 1098971775351849002) (lf 1958095) (lf 1958095))) (node (node (lf 11476885643) (lf 837756400431480862) (lf 11476885643) (lf 11476885643)) (node (lf 16174686377) (lf 14161510456) (lf 16174686377) (lf 16174686377)) (node (lf 1745107) (lf 8707628896098669903892) (lf 1745107) (lf 1745107)) (node (lf 14020088513050675347548) (lf 1044938479589195826) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10067542152) (lf 1080956277868068904) (lf 10067542152) (lf 10067542152)) (node (lf 9224227824150620029082) (lf 7674611221371986198536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778271) (lf 882798996190953514) (lf 778271) (lf 778271)) (node (lf 3359031) (lf 8781695128555888640080) (lf 3359031) (lf 3359031))) (node (node (lf 10846928731713944436742) (lf 8855364996966898057270) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747322053) (lf 93469226123276) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282128667113555558440) (lf 1153018272636338212) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3219847))) (node (node (node (lf 872488965) (lf 1008918477656555596) (lf 872488965) (lf 872488965)) (node (lf 130304812884133) (lf 8855446074954330406990) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 7674584203072756809742) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192107241) (lf 7674647272159237783600) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3288457229) (lf 918821193724297246) (lf 3288457229) (lf 3288457229)) (node (lf 3422855189) (lf 747672307484426248) (lf 3422855189) (lf 3422855189)) (node (lf 729171) (lf 7674647256766074994708) (lf 729171) (lf 729171)) (node (lf 2105537) (lf 129754989428792) (lf 2105537) (lf 2105537))) (node (node (lf 12684845205) (lf 7527136367765052981292) (lf 12684845205) (lf 12684845205)) (node (lf 12953575607) (lf 103363220275208) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 936846589766008882) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 22542605918217) (lf 8265042167208377647162) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 855774093314916364) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 882808892064038948) (lf 1925227) (lf 1925227)) (lf 918841536971112478))) (node (node (node (lf 882795696851320965) (lf 123158389555296) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 16040468623) (lf 14161510412) (lf 16040468623) (lf 16040468623)) (node (lf 1712209) (lf 7674701296663068655630) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 882808892869345328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 8264916056523206393896) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1152999579059339272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007709) (lf 1062952876085444628) (lf 1007709) (lf 1007709)) (node (lf 3178765) (lf 882809993186279486) (lf 3178765) (lf 3178765))) (node (node (lf 88521357615247) (lf 8855364991469339918380) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356228145) (lf 8707800026287440527368) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 1062957274937262148) (lf 7047258149) (lf 7047258149)) (lf 3408225)) (node (node (lf 57728185999369) (lf 1008908579434659898) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 1062942977795899404) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 1153055656032239652) (lf 68727060930637) (lf 68727060930637)) (lf 954857689941966892))) (node (node (node (lf 4899282953) (lf 8264916051025648255006) (lf 4899282953) (lf 4899282953)) (node (lf 1071961176328683662) (lf 950352991003951142) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 7583965261) (lf 6567779561946705330196) (lf 7583965261) (lf 7583965261)) (node (lf 16443662549) (lf 1153049059767681072) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691241495) (lf 837761897989619752) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115755) (lf 738665109437841416) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 765702107344224292) (lf 2056347) (lf 2056347)) (node (lf 3326245) (lf 140751448539216) (lf 3326245) (lf 3326245))) (node (node (lf 352291) (lf 7527136373262611120182) (lf 352291) (lf 352291)) (node (lf 869299194305052832) (lf 140747017928716) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892455) (lf 6567806592340562624548) (lf 1892455) (lf 1892455)) (lf 3244397)) (node (node (lf 1400875) (lf 927847084676726848) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 1062947375842476044) (lf 5302214667) (lf 5302214667)) (node (lf 1080994217999302828) (lf 8560226090190170095654) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1080963977066709046)))) (node (node (node (node (lf 1335429) (lf 927848738507571264) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 7822347340931912024140) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1071971067906097164) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856946225) (lf 936852087995236394) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5167751181) (lf 7822284265248361283614) (lf 5167751181) (lf 5167751181)) (node (lf 3959873587) (lf 116012436914256) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 846773496901402644) (lf 1744981) (lf 1744981)) (node (lf 1711436585663037532) (lf 8781587025672157134898) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3959676955) (lf 7600878308063751618604) (lf 3959676955) (lf 3959676955)) (node (lf 12953559227) (lf 7231916385199915925512) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457348696) (lf 140748898172970) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522875) (lf 1153052360450097232) (lf 3522875) (lf 3522875))) (node (node (lf 10847144912192639614982) (lf 8855446061760190873654) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 107762877497356) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404873) (lf 7674647265562168016932) (lf 132506789404873) (lf 132506789404873)) (lf 3441021))) (node (node (node (lf 1409392645) (lf 112163273277516) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877965025450) (lf 1008922873085821012) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 131405666967755) (lf 7674611224670521081870) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074449) (lf 9002812845468741419056) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436219407) (lf 8855392005370522796062) (lf 5436219407) (lf 5436219407)) (node (lf 7852204069) (lf 855758700151930888) (lf 7852204069) (lf 7852204069)) (node (lf 680007) (lf 1153019371074240532) (lf 680007) (lf 680007)) (node (lf 17248821441) (lf 1098986069003108408) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832607381) (lf 8855301941074556616748) (lf 14832607381) (lf 14832607381)) (node (lf 12953575583) (lf 140746615619592) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 12617777208) (lf 1892547) (lf 1892547)) (lf 3391821)) (node (node (lf 57727649128487) (lf 7822338323837052616762) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 1062939679260966924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 1071960076413943844) (lf 7449960491) (lf 7449960491)) (lf 1008913529518686238))) (node (node (node (lf 2617368583) (lf 6862945487022662680606) (lf 2617368583) (lf 2617368583)) (node (lf 12819193999) (lf 950356288330924052) (lf 12819193999) (lf 12819193999)) (node (lf 5436465229) (lf 1153035863346249742) (lf 5436465229) (lf 5436465229)) (node (lf 8892402629997261095088) (lf 1071960077219250224) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 7084369471799921393704) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 666607515399782408) (lf 105015642841239) (lf 105015642841239)) (node (lf 614427) (lf 8707718968091217477652) (lf 614427) (lf 614427)) (node (lf 3375377) (lf 1098982775300456510) (lf 3375377) (lf 3375377))) (node (node (lf 855771900802187414) (lf 954857687324721196) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175926223028272) (lf 8707908112678497615880) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564549) (lf 1099008062188847212) (lf 7852564549) (lf 7852564549)) (lf 3514795)) (node (node (lf 128104984289447) (lf 7822320312737077985344) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 96760781733900) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 846773498109362214) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 94568939749420))) (node (node (node (lf 11342520453) (lf 7379517371482252951582) (lf 11342520453) (lf 11342520453)) (node (lf 4362477613) (lf 116011094589482) (lf 4362477613) (lf 4362477613)) (node (lf 7584096337) (lf 7231862348601457147924) (lf 7584096337) (lf 7584096337)) (node (lf 17181868264) (lf 1153052358302613552) (lf 17181868264) (lf 17181868264))) (node (node (lf 1499287) (lf 864783495753891880) (lf 1499287) (lf 1499287)) (node (lf 11585104751532957843482) (lf 8560027915313891016712) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321741) (lf 103365100175396) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 140753059151976) (lf 3309863) (lf 3309863))) (node (node (lf 1400995) (lf 8855301946572114755638) (lf 1400995) (lf 1400995)) (node (lf 1153027620231053472) (lf 765693303332175884) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040927463) (lf 7674611236765148987428) (lf 16040927463) (lf 16040927463)) (lf 3211631)) (node (node (lf 90068884532266470469812234) (lf 8855446067257749012544) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13758980235) (lf 114354578456588) (lf 13758980235) (lf 13758980235)) (node (lf 1648379043718709326) (lf 792726996664057898) (lf 1648379043718709326) (lf 1648379043718709326)) (lf 864793393975787578)))) (node (node (node (node (lf 1597575) (lf 1008911880586788928) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 8265096220299510841420) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 140753863868428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695761) (lf 1098981674580869162) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301854223) (lf 7527172388865490616350) (lf 5301854223) (lf 5301854223)) (node (lf 837769598262853778) (lf 1044951125986181200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632852) (lf 8707655917696434176020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846282943) (lf 8781713126461723738162) (lf 16846282943) (lf 16846282943))) (node (node (lf 1532059) (lf 819749698503360556) (lf 1532059) (lf 1532059)) (node (lf 1564735) (lf 801715504221143048) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 882802294725836848) (lf 140752589652176) (lf 140752589652176)) (node (lf 3440961) (lf 1153055660864077932) (lf 3440961) (lf 3440961))) (node (node (lf 12282290311) (lf 7527136375461634375738) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 130852622024716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145189) (lf 103365099323428) (lf 16175145189) (lf 16175145189)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 113260637421646) (lf 4630683653) (lf 4630683653)) (node (lf 12819243179) (lf 116011094310920) (lf 12819243179) (lf 12819243179)) (node (lf 131405666967695) (lf 1153018271159943182) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347177) (lf 882802288551723056) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5436219401) (lf 1080950780309930014) (lf 5436219401) (lf 5436219401)) (node (lf 1387172460663029796) (lf 720654014831771656) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1728711) (lf 936830091722686484) (lf 1728711) (lf 1728711)) (node (lf 3219847) (lf 1098992666072973368) (lf 3219847) (lf 3219847))) (node (node (lf 120958896832666) (lf 8855337969871575646252) (lf 120958896832666) (lf 120958896832666)) (node (lf 12819325087) (lf 1044938476770623496) (lf 12819325087) (lf 12819325087)) (node (lf 1990851) (lf 17181179960) (lf 1990851) (lf 1990851)) (lf 3539279)) (node (node (lf 31339370061861) (lf 7822347331036307374138) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259970569) (lf 103365233393676) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 8560226089090658467876) (lf 15906726091) (lf 15906726091)) (lf 107212987924510))) (node (node (node (lf 13355786375) (lf 8855193846986918133790) (lf 13355786375) (lf 13355786375)) (node (lf 16040583335) (lf 116010289201200) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192783) (lf 801728704534691860) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 8560172052492199690288) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408787) (lf 8855256902879259574312) (lf 14295408787) (lf 14295408787)) (node (lf 100617260679318) (lf 9002677715489687502856) (lf 100617260679318) (lf 100617260679318)) (node (lf 1810635) (lf 1153035863748902932) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 1062957276816310340) (lf 3408159) (lf 3408159))) (node (node (lf 12953329823) (lf 7379535399074901999670) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421857) (lf 747675606019325964) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638241477) (lf 6494001601647080685604) (lf 15638241477) (lf 15638241477)) (lf 3228003)) (node (node (lf 128104447385737) (lf 7600977398250670227520) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 1062946276330831884) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057823917) (lf 936839987327336486) (lf 132507057823917) (lf 132507057823917)) (lf 864791194952532022))) (node (node (node (lf 1138699) (lf 8855256897381701435422) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 116010288349232) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595529) (lf 1153011674492731412) (lf 132505178595529) (lf 132505178595529)) (node (lf 17181868264) (lf 882803388063350834) (lf 17181868264) (lf 17181868264))) (node (node (lf 12282224791) (lf 7600977385056530694184) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648923) (lf 747672308692598792) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369933) (lf 1098968479770247204) (lf 8389369933) (lf 8389369933)) (node (lf 3244331) (lf 140753461805166) (lf 3244331) (lf 3244331))) (node (node (lf 88255274378863047984037892) (lf 8855337975369133785142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 103364025286668) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 6567833613938326896676) (lf 16040911015) (lf 16040911015)) (lf 3408241)) (node (node (lf 15772000427) (lf 8265060189303468556360) (lf 15772000427) (lf 15772000427)) (node (lf 8634004080183119200394) (lf 104466221613068) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 9002803834970951778346) (lf 16175194343) (lf 16175194343)) (lf 918836589504331834)))) (node (node (node (node (lf 1335443) (lf 109962102538312) (lf 1335443) (lf 1335443)) (node (lf 130304812884139) (lf 1008918475039309900) (lf 130304812884139) (lf 130304812884139)) (node (lf 1062970472097464516) (lf 792721504877281294) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312605488510992464) (lf 1153051258388316202) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892706439) (lf 900806795214782494) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 639585914816921608) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 801722101290909716) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17181819070) (lf 104466221613112) (lf 17181819070) (lf 17181819070))) (node (node (lf 12550627475) (lf 7822257251347178405932) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148511) (lf 8560090965708674318344) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 1098975076840013872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 8486322021408760414342) (lf 8855301948771138011194) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 792723697592205324) (lf 1630279) (lf 1630279)) (node (lf 16175145161) (lf 1062939679261130788) (lf 16175145161) (lf 16175145161)) (lf 878301993499017246))) (node (node (node (lf 13221568645) (lf 116561319788628) (lf 13221568645) (lf 13221568645)) (node (lf 11879637135) (lf 116009885581324) (lf 11879637135) (lf 11879637135)) (node (lf 936862535504150670) (lf 936852086116188174) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141303419347121) (lf 1071953475719856176) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1225023082331209736) (lf 7379472340983537303592) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 34638441930803) (lf 639585917635510280) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288981) (lf 855787293226024980) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 1071986461069115448) (lf 3178761) (lf 3178761))) (node (node (lf 10551960965571011592206) (lf 8855355984270085161004) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564855) (lf 140750105935880) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 129754989854828) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 57728185999397) (lf 8265096210403906191418) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754491495030974873608) (lf 93462246801420) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16846250155) (lf 8707908128071660404772) (lf 16846250155) (lf 16846250155)) (lf 864785697394393132))) (node (node (node (lf 13356032135) (lf 7084324430306089467934) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176731369638) (lf 950357388916310052) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843418185) (lf 1098966279941685268) (lf 62127843418185) (lf 62127843418185)) (node (lf 1126034063570387122) (lf 9002947953457562779696) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 14295408773) (lf 7600896320263237877800) (lf 14295408773) (lf 14295408773)) (node (lf 3825655849) (lf 936836692550746120) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 9003074038853966594068) (lf 2056403) (lf 2056403)) (node (lf 3178789) (lf 1044949475376562256) (lf 3178789) (lf 3178789))) (node (node (lf 1843361) (lf 8264979114614571089974) (lf 1843361) (lf 1843361)) (node (lf 106115557105825) (lf 103363622584332) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676901) (lf 8560036937906308562980) (lf 15906676901) (lf 15906676901)) (lf 3309929)) (node (node (lf 8560081976655523119240) (lf 918839885421969472) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044949476249747592) (lf 103366038798348) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1080994218402152620) (lf 1044938478783889446) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 954863187500105782))) (node (node (node (lf 5033517067) (lf 7527109338470707314718) (lf 5033517067) (lf 5033517067)) (node (lf 11879686313) (lf 116010422566962) (lf 11879686313) (lf 11879686313)) (node (lf 1080987069898670284) (lf 765693304271880212) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056427) (lf 140749434191922) (lf 2056427) (lf 2056427))) (node (node (lf 10805764233) (lf 927833890537193512) (lf 10805764233) (lf 10805764233)) (node (lf 102816351084699) (lf 8781397851398063046664) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810645) (lf 140748629737510) (lf 1810645) (lf 1810645)) (node (lf 3375413) (lf 8707800059272789360708) (lf 3375413) (lf 3375413))) (node (node (lf 1026915284316102818) (lf 8855355989767643299894) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 46734412161093) (lf 1098959680723648524) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 7674638258362913259556) (lf 62129453998121) (lf 62129453998121)) (lf 3506545)) (node (node (lf 8633913990596238000266) (lf 8855365006862502707272) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162573) (lf 129754989428748) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943823) (lf 8707664936990316838954) (lf 16040943823) (lf 16040943823)) (lf 1008908582051905594))))) (node (node (node (node (node (lf 1106053) (lf 107214866972730) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 8855446071655795523656) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 140750642249740) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 140748897321002) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 7379562407478526738462) (lf 13624500363) (lf 13624500363)) (node (lf 16174817457) (lf 129756532932664) (lf 16174817457) (lf 16174817457)) (node (lf 1728707) (lf 9002776801278559600660) (lf 1728707) (lf 1728707)) (node (lf 1711436586065756268) (lf 1062952878098710578) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10738647176) (lf 6863008545114027376684) (lf 10738647176) (lf 10738647176)) (node (lf 9224227824150619963546) (lf 6567833598545164107784) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1044928582776586282) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 1153049061915164752) (lf 3359035) (lf 3359035))) (node (node (lf 10847144912192706764834) (lf 927841587118587958) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125907840344261) (lf 96767761055756) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282160193960348811304) (lf 801730897383931940) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375485))) (node (node (node (lf 1409359877) (lf 1008918479804039244) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580123812) (lf 1008919574550937678) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100948774286038799349235726) (lf 846767998940528654) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363565) (lf 8560090987698906873904) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5435940877) (lf 8265069173412979130398) (lf 5435940877) (lf 5435940877)) (node (lf 7852154917) (lf 792708304429219848) (lf 7852154917) (lf 7852154917)) (node (lf 729159) (lf 8560090972305744085012) (lf 729159) (lf 729159)) (node (lf 17248952513) (lf 130854501072952) (lf 17248952513) (lf 17248952513))) (node (node (lf 12684894357) (lf 7600923344060025405484) (lf 12684894357) (lf 12684894357)) (node (lf 12953575607) (lf 936823494652919816) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1062947379332612146) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 57727112241189) (lf 8855337977568157040698) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 882795691481792524) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 936852087592583204) (lf 7449976939) (lf 7449976939)) (lf 927848736225869854))) (node (node (node (lf 1105927) (lf 131954482577520) (lf 1105927) (lf 1105927)) (node (lf 12819194023) (lf 134154579509260) (lf 12819194023) (lf 12819194023)) (node (lf 44535523156041) (lf 8560226076996030562318) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419117745) (lf 936852088397889584) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013723795) (lf 8855211866882985787432) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 6272559592575707807752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761883) (lf 1098981673104474132) (lf 761883) (lf 761883)) (node (lf 3244301) (lf 936853188714823742) (lf 3244301) (lf 3244301))) (node (node (lf 88521357582479) (lf 927836089560449068) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441187619047669808) (lf 8781587002582412951560) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 1098992669026058320) (lf 7852630117) (lf 7852630117)) (lf 3440993)) (node (node (lf 97318121824421) (lf 1080966173472718906) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 1098971775351734284) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 846770199574429734) (lf 68727060930605) (lf 68727060930605)) (lf 954870334929666092))) (node (node (node (lf 9740205152082650513412) (lf 8855211861385427648542) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450033) (lf 950356289807319082) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 738671706507608084) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547861) (lf 8781713125362212110384) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237139) (lf 7822284270745919422504) (lf 1237139) (lf 1237139)) (node (lf 11584834533905444192282) (lf 846766899026231304) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1126020867216195738) (lf 792723705108496420) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3162407) (lf 1062977068025610344) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 7600923349557583544374) (lf 417827) (lf 417827)) (node (lf 1153027620231151792) (lf 87970862497804) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449944167) (lf 765702100364902436) (lf 7449944167) (lf 7449944167)) (lf 3309933)) (node (node (lf 10994520700901422022666) (lf 8265096213702441074752) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99740291179273090748661770) (lf 1098976173398310924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 8707908129171172032550) (lf 1957999) (lf 1957999)) (lf 1080971125167358006)))) (node (node (node (node (lf 1597573) (lf 954868679756480547) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 8265069198701746569292) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 140751447654412) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 1044938479052324906) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797121270128132100) (lf 8265006123018195828766) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 133603213631667) (lf 129756533588076) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 7231916391796985692180) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249034479) (lf 9002947954557074407474) (lf 17249034479) (lf 17249034479))) (node (node (lf 1302683) (lf 7822239236948668891180) (lf 1302683) (lf 1302683)) (node (lf 12685107373) (lf 7674638242969750470664) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457348688) (lf 801737501433020464) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 1153055658985029712) (lf 3350935) (lf 3350935))) (node (node (lf 12282306727) (lf 1008906380411404342) (lf 12282306727) (lf 12282306727)) (node (lf 125907571875973) (lf 114359947362316) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257865) (lf 8707664933691781955620) (lf 15638257865) (lf 15638257865)) (lf 3473789))) (node (node (node (lf 2483134469) (lf 954876383787122766) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 1080980467123880020) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912858300559) (lf 792711603501269006) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192074417) (lf 1153019372953288752) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288440841) (lf 954849990743326750) (lf 3288440841) (lf 3288440841)) (node (lf 7852204053) (lf 882780298318807048) (lf 7852204053) (lf 7852204053)) (node (lf 679959) (lf 103364025581588) (lf 679959) (lf 679959)) (node (lf 3162371) (lf 1044949469739221048) (lf 3162371) (lf 3162371))) (node (node (lf 103364831690900) (lf 864785694777147436) (lf 103364831690900) (lf 103364831690900)) (node (lf 12819325111) (lf 855787292420718600) (lf 12819325111) (lf 12819325111)) (node (lf 1990891) (lf 114359947362360) (lf 1990891) (lf 1990891)) (lf 3539277)) (node (node (lf 31338833174537) (lf 8265060181606887161914) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 1098968476816801804) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 1098981674178215972) (lf 7181262891) (lf 7181262891)) (lf 1080953531370700830))) (node (node (node (lf 9597689991) (lf 7084306415907579953182) (lf 9597689991) (lf 9597689991)) (node (lf 16040583339) (lf 950367283447365652) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412361) (lf 738678309751390228) (lf 53331750412361) (lf 53331750412361)) (node (lf 9445818464106941382832) (lf 1098981674983522352) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5704425491) (lf 7600878305864728363048) (lf 5704425491) (lf 5704425491)) (node (lf 100617327796375) (lf 846758102933078024) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007643) (lf 8707745989688981749780) (lf 1007643) (lf 1007643)) (node (lf 3457297) (lf 140750240579646) (lf 3457297) (lf 3457297))) (node (node (lf 855771900802187406) (lf 8855446056262632734764) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1441187619047669808) (lf 8781695088973470040072) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6778560549) (lf 140753327358060) (lf 6778560549) (lf 6778560549)) (lf 3539297)) (node (node (lf 128104447402121) (lf 8265042170506912530496) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 103365904564236) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057873069) (lf 8560081975002093977638) (lf 132507057873069) (lf 132507057873069)) (lf 107213927448620))) (node (node (node (lf 13490004101) (lf 7527091324072197799966) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446957) (lf 950367284923760682) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858317001) (lf 7674584206371291693076) (lf 114912858317001) (lf 114912858317001)) (node (lf 2097396) (lf 1153055656837546032) (lf 2097396) (lf 2097396))) (node (node (lf 10671546515) (lf 7527172394363048755240) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559987) (lf 8781388844198808289288) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389402717) (lf 936838893184614436) (lf 8389402717) (lf 8389402717)) (node (lf 3326247) (lf 1071986466303623276) (lf 3326247) (lf 3326247))) (node (node (lf 1466531) (lf 864791192335286326) (lf 1466531) (lf 1466531)) (node (lf 1153027620096835744) (lf 792714901499052044) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15638257863) (lf 8707628904894762926116) (lf 15638257863) (lf 15638257863)) (lf 3244399)) (node (node (lf 10994736881380117200906) (lf 1008911877969543232) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772278987) (lf 129749620293644) (lf 15772278987) (lf 15772278987)) (node (lf 1648379043718676558) (lf 846773498377797674) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 878307492936286266)))) (node (node (node (node (lf 1204363) (lf 1008913531800387648) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 8855392030659290234956) (lf 130304007577771) (lf 130304007577771)) (node (lf 990906280989769924) (lf 8707529813608332689422) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722695729) (lf 140750106214442) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671480971) (lf 7600959365160463040542) (lf 10671480971) (lf 10671480971)) (node (lf 1089973376620322978) (lf 1062965524495695952) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206549) (lf 8781442893991406600212) (lf 134705007206549) (lf 134705007206549)) (node (lf 17181917422) (lf 9003074055346641010738) (lf 17181917422) (lf 17181917422))) (node (node (lf 10671579283) (lf 7084387488397454164012) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 846774595607740424) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589652128) (lf 936845490254381104) (lf 140752589652128) (lf 140752589652128)) (lf 3473729)) (node (node (lf 15503646887) (lf 7600923351756606799930) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 134151156957196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 855774093315080228) (lf 15638241481) (lf 15638241481)) (lf 774708756708950046))) (node (node (node (lf 4630814725) (lf 113262784905294) (lf 4630814725) (lf 4630814725)) (node (lf 11879669903) (lf 950373879711924232) (lf 11879669903) (lf 11879669903)) (node (lf 131405532717199) (lf 8707664921597154050062) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057856721) (lf 936845484885475376) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1225023080049508360) (lf 6715389554328785485864) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1387172460663029780) (lf 6051171642093026263048) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1728663) (lf 1062930883168108564) (lf 1728663) (lf 1728663)) (node (lf 3252619) (lf 140751447654456) (lf 3252619) (lf 3252619))) (node (node (lf 120958896783508) (lf 900814491796176940) (lf 120958896783508) (lf 120958896783508)) (node (lf 1564859) (lf 1062952875280138248) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 104466222415934) (lf 1990819) (lf 1990819)) (lf 3391829)) (node (node (lf 26940786647049) (lf 8265069188806141919290) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 936839987327189004) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 8707800041680603316260) (lf 15906726059) (lf 15906726059)) (lf 774711505823563816))) (node (node (node (lf 10134610055) (lf 756691607138664478) (lf 10134610055) (lf 10134610055)) (node (lf 16040386703) (lf 14161510560) (lf 16040386703) (lf 16040386703)) (node (lf 6510223439) (lf 87970862792724) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 8560226095687728234544) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220741) (lf 819747499480105000) (lf 1220741) (lf 1220741)) (node (lf 104465886920854) (lf 765699906710355976) (lf 104465886920854) (lf 104465886920854)) (node (lf 2056413) (lf 8707908119275567382548) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 1071964476071067716) (lf 3473695) (lf 3473695))) (node (node (lf 15100813471) (lf 7527109351664846848054) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744829) (lf 765690004797243404) (lf 141300197744829) (lf 141300197744829)) (node (lf 15638241445) (lf 747687701855387684) (lf 15638241445) (lf 15638241445)) (lf 3178857)) (node (node (lf 128104984289417) (lf 7822338327135587500096) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249747652) (lf 1098975073886666764) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057627309) (lf 1044926379994841126) (lf 132507057627309) (lf 132507057627309)) (lf 878307492667850806))) (node (node (node (lf 1006739467) (lf 819742001921966110) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 116011094638640) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579145) (lf 6494001592850987663380) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056315) (lf 936846584397103154) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 7822338313941447966760) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 846767998537875464) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305037) (lf 140748495519780) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 140753864458356) (lf 3309867) (lf 3309867))) (node (node (lf 95119098552453) (lf 900819989354315830) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 882786895388639244) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 792723698129174564) (lf 15503777959) (lf 15503777959)) (lf 3441009)) (node (node (lf 12550758539) (lf 8855355999663247949896) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 107764756545548) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 1153018273038991402) (lf 16175194319) (lf 16175194319)) (lf 918841538850160698)))) (node (node (node (node (lf 1597587) (lf 109964250021960) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 1080976069077368908) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472298815684) (lf 801728704132038670) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13577312605488510795824) (lf 801737494453698608) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13892837519) (lf 7822338308443889827870) (lf 13892837519) (lf 13892837519)) (node (lf 3825623077) (lf 666607512983797768) (lf 3825623077) (lf 3825623077)) (node (lf 1098999269653364884) (lf 846774596413046804) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16779165886) (lf 107764756545592) (lf 16779165886) (lf 16779165886))) (node (node (lf 12550627467) (lf 8264979109117012951084) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405495) (lf 8707664918298619166728) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892581) (lf 140749300826160) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 1384489) (lf 864793391358541882) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 801730896981164044) (lf 5302198343) (lf 5302198343)) (node (lf 16175145129) (lf 1098968476816965668) (lf 16175145129) (lf 16175145129)) (lf 878304192522305566))) (node (node (node (lf 11074183301) (lf 1080987066810892384) (lf 11074183301) (lf 11074183301)) (node (lf 16040468647) (lf 116010288283660) (lf 16040468647) (lf 16040468647)) (node (lf 1071971074416656526) (lf 1044938477173276686) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057660081) (lf 1098975073886732336) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 7527046293573482151976) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 846754804398145544) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 882808890990297108) (lf 5973385289) (lf 5973385289)) (node (lf 3211529) (lf 1099008059235991608) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613777399830) (lf 918828890305691692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 7674701293364533772296) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 130854501482606) (lf 7315726437) (lf 7315726437)) (lf 3490139)) (node (node (lf 57727112224777) (lf 8855392020763685584954) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 103365501861900) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 8781695104366632828964) (lf 15772246187) (lf 15772246187)) (lf 878307491996762156))) (node (node (node (lf 7305658333200028598407) (lf 7379472335485979164702) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071953479747289230) (lf 116009483042852) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436448841) (lf 140748226986004) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1153035865627951152) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 7822257249148155150376) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 1062937482117349384) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 1153051256911921172) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 1062963873886077008) (lf 3195173) (lf 3195173))) (node (node (lf 15101075617) (lf 8855274924974350483510) (lf 15101075617) (lf 15101075617)) (node (lf 141300197728433) (lf 855761998686830604) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547845) (lf 8781397866791225835556) (lf 16443547845) (lf 16443547845)) (lf 3342697)) (node (node (lf 1044928033423917192) (lf 7822347334334842257472) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249731208) (lf 882803388063301644) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8855504637150434525356) (lf 1062952877293404198) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 954870335600754742))) (node (node (node (lf 10403045515) (lf 7822257243650597011486) (lf 10403045515) (lf 10403045515)) (node (lf 12953460909) (lf 950367285460631602) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898670280) (lf 846770198366470164) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056379) (lf 855787295239290930) (lf 2056379) (lf 2056379))) (node (node (lf 10805747849) (lf 8855392010868080934952) (lf 10805747849) (lf 10805747849)) (node (lf 138001260109995) (lf 1153012773199069192) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810637) (lf 792727003643379754) (lf 1810637) (lf 1810637)) (node (lf 3391797) (lf 1153035866970128452) (lf 3391797) (lf 3391797))) (node (node (lf 8412490009117514285188) (lf 918834387863830582) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 140747420631052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040712) (lf 8560081973902582349860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3252619)) (node (node (lf 1417261) (lf 927851482723237960) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 130854501072908) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958123) (lf 9002812842170206535722) (lf 1958123) (lf 1958123)) (lf 1008913531397734458))))))
set_option maxRecDepth 524288 in
private def p28096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e5c58281ff030e2c6c55880790b56067c0b381e905c6169458781690cb20a5c0f586f10d621bec51b8f7a830f2c9c1518b4905422b440b381ff1f2e07a41468b0516662ac403c8225168a16ac1728b3f02ee16945878f9b030e072c5a1853f0c2e1ad62e687610d621bc40f54187960a16ac0cf8af903d61bcc35a86e9030e06142b5804d168e096456145e58d761da22a3c7830dcd059e0b28b051f2e059c58d81651efa2c120f6cf9702f107a62d28b0f02d207a40f681ff1f4205f228cc211156107b60f4816903da15747c8817c83db07a40bd8b4102d22d1432a81791f2e2c140f6818100462ac403c83ff1ee107b60f48519169205e47cb8b050caa2d142a3817b1682169458785571686185c558807907fe3d7c0f6417b82d2010c2b1818082f32d142d28b0f02d23d9c0be817b1682155c5a18ab10832185c1ff893d0bca05e412b864c8cab2d142d28b0f0b4e16ac5a38b0504a2179228ccb450b4a05a42b0817d0302008c0218ab116821ae432a85ab0a311ae63e08b448cab2d142a483ff0b9a1d9c35c86c9011e01e428ccf97160907a62d28b0f033e07a458d8b2705420a8c7b2856516662b445a48b0503fe05dc112865515622d1437886f30b561ac435a86fb0ec21ba47cd8fa304f6173416d85190a7e061c5a181cb15f13e8e2d287c18f822c3a7c9c3f7011d1bae7c986e68d6f1adc3754fa1956215741088b448acb05a415082a315a215945a44f9b87ee0ffc7a38b409ecb05a415082a316662b445a482190acb00fc2b0818288730ddc02c84390ae60eb20f4c5a5161e05a42b28ad1007e03147cd81830a46155c2ae829b16862d1430b8fa103d208147b241e9833e09ec37d86b10de207a47b2cf65160907a62d581e89f4315945688169007e3e6c0c18523018a0a6c2d28b0f16660bbc59f8345164d3e7e2ed8f9d8b6616d42734f9b9f360c3c59947c18c2e1f045a146558b4a19545874f9b9f2e2c140ff856515a22ccc1128ab1168a01e42d581ed008f1bc437986b10d6a1bec3748b27018a05a414d865b0a6a0a5401f819f0b4a2c3c0238a3783960b2c5a18b3f0c2e0d1413d4047857628dc57c8185008e01340108ac3010601fc7ccc12d09cd066e29d80210336008407b82d68acb15945828f7d1f2f08645994f7d82d23df4290852316660bcc14d801703f93df60b481830012002c7b2829b0a5e07f22b2c56505763df47ca8b49055e2c9a7cac1690ac219640c1800b05313e4e35887570b013e461128b328acb15947becb2703fe067c2d28b0f055e2ccc5a4822515622d1403c85ab03da1bc435887570ec23dec0e58b430a7e185c2e683f707fe2d047c383af0b0d3dee0f087c18cd62d2a2b2cb27055e15945a44655956201e410181e68acb067c2d28b0f02d2158432c81830016003c011804305322ac45a080790406079c37886f30d621ad43748565031e2be22b2c1870aca15ac7b0853b168e0ffc2d88b448b4b05a47bd8b271efa2b4415087c1055e195458d8b051692067c0e381d30cb205942b08af91686060c2b4800b0ea20a6455882e30576061c2d28f8f8dd23e363c286f28cab3dec7b38b4102d205f432a817a8b4b01e40f785a50b5a16ac5a38b450c5617727c5c63d0bb93e260b481828d8b3dfc3624f8786ea010c2b183969f0b0dd4021856307313e0e0b181869f0305a42ab817c9eff1e0c3784f7d807e3dec0b48183083f155c2b086708833107c26a84189ef7087c5994f799e8204da7bbc08f0ece3dd63a086c89ee713f424f4f7183da3dbe37886b11ec13db636387238efe1c8a3a8c6590535195601f8ad11562008c005837102d2148c29e85570aba15845a18b4516920ffc24783830e3e1c8c35886b70dce1d443638655160a3dae03c820b011d195611c823704662d1c5618af90b4e159c02681630a3a063432a82bb05322c6a7b4c16902f53d9e0b480430ac605fa7b1c7650dc31dfc37040878b7e021c0fe47c18f822b447b18b269ecb0bcc5994f6385420abc5998b1b16920bcc3e1c5610cb20a6c00581828f8300fc0c185230ac22c9c5a482a316662c6c17980c5053505e657c857b04ce06b445f85690f821f0c005802302f22ac42f28f63160a09445a38611127a19342db85e29ec701e47b086b10dce1bc40c381e705760a34171829516353d86362808e8eab1adc3aa851c9ebf173437887830ec13d7614a82970016148c0c145e59562029456145e18bc214842f24f5b82ca01340c44f598f2a1b4a7abc16f0222045414d4f55809615a40c44f538226021c2734f51890a12ea7a7c1ad03422bb27a6c10f0295354e0b1816102ca354a7a5c3c509753d2634186810a7504667988151023200827a3c3750932157c1cd4f4582d2158c0c14f438b7616e42734f418222044c0104f3f8e8a16263c587368b0f162428c85869e7b04640444f3b8f161d1279cc3f108853cde1d083e908de10f279ac3a108811a6e33f869a9e6719fc34f8251060d0c0e33f865b05350be617c808503f90c0618184e506013cc6077811702a13cbe08d814c9e5b0b6c18b828d05913cae03883da9e530a3415b4f2782a63c7a792c31b1e393c8e307860b1dcd3c8628084bd09d6143278fc10f02993c76072813e9e3714cc2908f19807e060a78bc0c505312ba60b08174955f2ba40178029155d2ba65d3802515d1) (q (ReplayFast.packedGroup 6 0x1324464473784f217e446344c98a0a132446382790e6e1a8c46284ef08da143c3a5874d0e321df41b4834d062a0c6445c86710cfe15ec34f88c18bce188239bc3690cdd13261b487b70f721a8433685950be20dae33d8d3686d334ec42488c106d622ec39b867f11720c644648369099209e446386a11d9e0cf445b8fb11fa93c76255850c9a77054c1b448c18e6e0dac45d867f117219dc2828319021a230438887950da61c1c78e82eb116e0a2c461c33d1f4923061b5834d11751cde1b588bb06d2197c69d86a10d46232446388c50a0213bc0a9884908da09e428787430e8a1d3c3ca878b0e3a1b4c39b87890da234fc45c88c3118202ec030810501be03b40a1831b116d230604a88c1066e181434f48c3819a03644618483097a125269dc6970bce3f9c4618fa306d622ec1b4815d118a3c843a2874b0f161d343c4877d1a76231c23682790c4215ec3394fe78f6e1ee47f2c6650cce3f4e2ff86030a753cce08a81369a77197c35088c90efe34de2fc86968eff19dc344436b82b60da67e984c90a021dfc18a836b10920da445d8319117219fc7be869f0d42179c30288c9118e230427784550a1e1d0c3ca86d30e6234dc04a8c209a6f0244799842b021612c409e43698efe0c5426486a506d10dae3bf8315099234dc45d86a50d321a741b584e5048a053a69bc77f0992350c1a184c90d4234b41a282891a251dfe2648d3b109234dc3db833f067222dc3bf88b89a7f19e43444d3b9a7622ec19184c911721edc69b8327116e1dfe146877f1a4534ee4648d3b0cf222e42648d371f620ccc45b4d3b8992197c46484ef0d12350c69b87890cd61a84349878b1a76231c69f87130c220d327f1c7950e853f8613c88c69fbf3c847eec34b1faf1d2c45ec74d0e311ab62ce867282bf057c35644c9917a13247eac15d1189132645e88c902a6056c26448bd917a230c27e8fd510923f7445d8fd7116e3f7c7e788c49fbf3ec44644fd7917a230c7ee8313022a13f433287b70f7219fc1998fd70d3d3f767ea8849117a230c27e88c90f6e1ee418688b91fb622dc33286a5064e19cc34c869d0ada13947da4fdb821a19e428280e5051a0c7417587090f161b5409f4fd581d23f527ebc6031f693f5678f8fd5065a22ea7eac34306720c4a45ecfa311793f2606b80d100413e8e27988c8917b3f24241865f1faa1e2c39b8fd7092a03347d188bd118a3f6627c8516917b232445e8fc909920c4c7d0c3391f413e8e7e488bd1192040c07484c91f453f5e25e8fd29fab3f243a28f211fa723147e8c4f91f9f1a8c28b4fc99f92054c4244fcd9e761a227e5c78b0f113f2645e813b02ba231426488c89f8f141418c810d027d22f60ad88c9061a22e432f8fc7117a21227e3c6ad118a12f433c84f3090603a408180cd1f8d1ab627c86ad0a2d3f1e24a8fc58e721d343c886889f871a2479d8f209f830a341754fbf890612f424a8fbd9e7e3c827ddc3370d310c8e33f86a506461a627dcc0e902053cee79d87888be3162c29d867d0be21a5a45fc0ed020522f618688b90cf2043424685050d4a19cc2a986690cf61a6418a8327116e0a3417587090f161b5478e44c989de212432f87b70f7222ec7d888b701da22f43c587370f121a3434485c3099219dc33c88b906660b4c16b869f0d320bd432c85750d42231c2e288bf09fe3ed44618669097a3c842af84950e9e033438e81050da2018420c841d088a10b413c88c11f6f025405d4fb5890a199c7a1853a917b14143a28f210a1a230c2608485117a03640828f9b1f670f1c25d4fb189de197c7d6c31b1f5a3ebe16d834a9f5b141438887130f2a1e2c36987891e4a133c3444fab8e9a1b627d4c34b1f4f1b4c3ca87109f4b03b41694fa38d4623127d0c0e91e5d0fce1f984e682eb00dc0ba4f9b89fa12727cbc4fb070a12727c8c57709753df633f86988f8705ac2bb87c29ef714bc29980c905353dc62a885de964f15642f14085810a139a575cb2715a32ccc56e804715d60aac5684f6f8a5e1772568c12715a1061e0b781869ecb16b47ae4f5f80ae12ea7aec07b03d53d1e2d086709e333dfc36e4b4982de196414c47258e821c925a3c5470db92d060b7852305312c6e1d28020960b01e40474af986e2123c1c04ac38c0e176a558c5530b4528de31285a28f8701740ce47c180823d1a3bfc659052d1d6e3bf875a8ed316c42ee411d823e047401046f38c4e1772357c6f50d6e3d6a002c6af00091ace35980048de315742ee46e78ace160630885808d930dc42a6848f07051aee0b48f188d6b104c20584e68cab138420d418182d2155c0c045a58aba15960b481808a33016c0f4439b80b212ea0f6c375073507a602e84ba830715b42d1417d8b5605940c141798ac2059e0b4817c808f011c0b481e903022ac4011817903fe05ec5a08167166608641128b05168a195403c83ff1ede07aa0f4cab102f207fc023855d03da2c142d28b0f0aae2d0c5a286170caa14f40bd8b4102ce060e03c83ff0d6905e602385a5161e05a40be855d168a14640bc404782ce07a41718169008e2c9c2b28b1b0d722d2415781828d7305a43e1418395a200fc06281830a460a6a358c1691eb9011e59380471f222d120c3c0c50ea1011e0c38b1b1f2e2c140ff816703d20b8c2d58b33156201e43588b49055e2b4402381ea8d63) (ReplayFast.packedGroup 6 0x24a2838c42b085212c4837c4cd02793cde495892d08da12f4275850b0e8a3f2c4978f3720db24942e28ffd0d1941ae1d0847c9ffb198c4974f37925624b423684bd09d6142c3a786d102a6217479b906b00e23ff41b4506b9256054c42e8f37097a13ac496846d0a161d142c4892f20be24ac496846d097a13ac28587431eb21ef43df906b020a19cc06f85970b1e050c45e83150d3141ae495892d08da12f4275850b0e8a1624835892b125a11b425e84eb0a161d243bc87431eb21ef43df86711e8e04142bd85970b1e0da406f88bd04ee050c31083150bce1a7a835c66b2083410408250698b62177a82fc0cd20bd419e35086aca0cb04c409c81150625410625c83db208219c2831c4e1083941861718312a0bf198c24a505d812a1dea82dc42920b31ccc36b505787d614ea82ac1f7060d3cde04880951e6d414e0488095124e0fa4828c605087d411e248837b208d10de7a1843707e9410632f9040a09f0fb420b504d8b861a32825c39f084d412601e8394a08f105c20c83eb0bba1664822c5590ce1410e2ac85dca0830dec248503f87d6139a3c1c0f70f053cfe79f8490a07b16243a2850ca077124c2c487450a1540e60778020a06f171430f503582160454087891710ba0c7409f50338abe0e5a818c3e9087540be2668426a05b1514574501d8a163cfc24a4fc381de032a7dfc18f05ad3ed60c781e09e8b010c7a24f5d87c610927aac18f05a13d3e20484e69e53171420084cb0d152bf61d083d69177197c3424795807200f424e478b81ee1e1602a84ba8f0703c401047818cca3ed23bdc50320391dc62778fc28a03140445d46d38a021b4a2cac6a10b291dae2758fbe82fb082c0be476385b63ca23afc47515f91d2e280874a82eb153c0ba475382c63d723a6c1ab1e9d1c760d98f54828314140a0418582c60612288c5010a2106260b18188831b058c0c641eb82ca07aa0f3c16503cd07be0b281ee86ff0dc41bf438186e20e021c1c3710705109e2818426892b120c24a449189061242287c5010a1d04f6282813c828714140a1442b8a0610aa212c503084910a628184288e1b1c7438644d18e9a134228ec7850a391ace3c286b28e431e1439046df8f0a1b7a39dc7850ec51b3e3bd86ce8e031e04380472b8f161caa396c78b0e591bfe3c586fe8e1f1e5439d47078f2a1c1a1f3c70f07cd1d0638787708e7f1c3c3af47278e1e1c9a360c7410d8100163c180048e7b1e0c3b5451d8ea61472268c73f09a11cee39d84d08e571cf426843e78e560f9a0c5c163031514262808508a057039409fc505027d142e280850aa053005c14d5027821e054c074814c9e4b1414792500388ea400a2f8c16f0be13e6e2428f9a8d9300d43644f6582ca3d923a8c16f0ea10c0e0b7830287270dd41c9439986ea0e6217cc16d05f1032e24580ca82ff05a40bf419d82d60672251c48509451276242849c8943121425043f586f20fd21cac37507290e5e1ba8396875b0ddc1d641fd82da07f214dc16f05350a760b7829c853305bc14c429582de0a5214bc16f052d3c5e0b78f169feb03b4083433186623fd2043c16d010d40960108fc901ce0402811c03d082d40861be83baa03f13fc098501d827a1334213501b8b3a19b280cc3a10975405e32f8670a02b0abc1588d94a0271c2436a43cd879a12ea808c37d1249403e2ab85a2a01b1a847dd500b81da04127ddc67f1f751436280850ca0131c441a647298f021ca2801c5fb2005401e2f39005867a1a7a801c09f1e69124e24184929fdb14147f650018ce63ffe2b784ba9ffb018413b80ba9e6f3cdc4934afd87423f5239cc74d0e711b4638e86d095df2d3c57781a715f91cc63ca87309ff719b432e85949f2f12147cb4ff98e9e1c6c1a847798ef61de2793c5051e4d3e9e1a58fa71f8d3fde7e587129feb03d408d81509fe70fa42734ff181b222fa7f7c3331ef93fb609f8fa7069d3fae7a081308e131e2c3844fa989060df424847058f2a1c1245cc31b1f5222e27b9c4851ee51c6e38e871a8e671dec3994f2f86723cba7f4c27906993f9e27f81348a13130423385089e3b122427345158ae2168a27bc4f902ba145a23cc4f708f214523a5c4c108d2142a369c7110e321e543a686d30e963c7409f46db8e3a1b6a7f1cd2d1a820ab46764f279f5204fa3c4c78b0f121a2a45dc7110e321e543a686d30e9604fc263850c899303a419a8f2686d30da426488bb1fc31a943374fd58bee10ea69dc32d1e3d23267f186d2917b19f433d853a8cbb122433d865c8db31b6445e834c893f121427d849e918f121424f47b7890a13f43db48c587d2105a45cc0e51f8d22de27785010e221d0c3c3834d0a1e186434548498aa2177224dc48509351ee63a6874a8f6f036424f45f1818a0a52264c3690be21a8435188c9118e231427782790a0211b4287874b0e9a1c643be8fd509921a7c2f386210af619c2264c4c9109217c446486a1118e09e435188c508da1404277850f0e961d3438c8fd506d21edc3dc84dd09ca19fc33e867b117234ec18b88b701ea0b5c0a88195013e19c425d85710a76165c1d64fd5862a0d322f8c4c9109217c47d8c3410e6f17e434e45f186860a2426488490be2394439b8fa38cfe0c4a39bc3410d3117c639b83410d3916562ca85f09a771a847f0834c946f15b42a88a368993))) (q (q (ReplayFast.packedGroup 6 0x43fe87f8b9f04022f2a87fc207040635d287ecbbb1bd608346b250fb8aba059a87cc42921ef130c28550f589da142a879c03f00861272878c4fd026543be277850aa1db181434d50eb822a04d2874c4d709b20c1a873c3f10041439627e8139821e04c2097c12f09b204e2871c523052d4386087901ea1bf160c86ec73f0dc9436e25c83daa133426481550658cc61daa7e1d06506fd045e08b8fc29e3f080471040ef81de3c7a86cc20d0426325286bc6c10eb9435621a847ca1a70f8c214503983e20c02079c0f3207143462e286790d15433e1fa84e6a19b044414a4133822a0c3409944d189a21e427e2cfc50929432e33e869e8e07125438182b6a1932f5c1038df4a18f1b8436350c58b961a2a85fd0bf218e43146f750c7840208345df50c5840e2f3a85fcd79217e35a2861c201041e3842860c2091c9542fe1018ba2a17b08041068bc6a17700fc85cc5611f1142de02081ec87930f2425d50b3a16610f285ac4eb092942ce12c843aa163196478b41e780f6079a60ec1f1060d2d4604a8c428e071ce43814ab596a22ad40578c1ca15f11b428750ad86360394280834aa10b045484250ab871a03747cd50a9a0da2482853c8c9213542967e58688a147020401046f98df207aa378c5b70de142861bc84e6a13f17e434d509d80ca02ea49ac37b082d1ab635586ac926324d42fb8930a13713ac285509991923c8284bc6631a7d425619586050d39424e2b688bca1231a6434e8fe10ce619f433d856d0aa614ea847c8bd0d2d4236790831d211704343a18f592055076e0c781da8b37164c2cd853aa11318144a3508789fe04da841c0092105421633f8304a10713fc7bc4f61800a3d82837c09520de10a2840c5a10ce541ee0fc8306816f025405b507789fe139a83ac3eb09fe105a832c7270dc93f6630085fd0a752cb62ad8396925b0eb425d42dd925a0b745968fd8a09b1e1c3425007812a412a794c6790e1d2cb635182dc925f0dec20e492d82ba0b72495cf590e62249e83d813c92473d640a0470d85d61c343c9491787da1072460c7b90a19217636887928eff19fc34f42dd925e1dfc54a892b09de1dfc16e836901b213f424e837b10ba248c26084690e9601943a38729165a0f0242ed0670efd1efe1d0843a8eff0b7406c877e8f7b132c201477f85ba13f483282dd09fa231c332849d0abe0dec3bf892b125a24bc27787bd0f7e054c42e846d0a1e1d0c3a387491eb21ca43bc8f29200e248c26086730af616441dc83c10a760e74258839f00c2249c08283ef118241dc0a18917062a3d2434c50078b424132794c92d06d23d9c1448277193636141558e408eff0b7406c877e924b1e443dc850e8eff24ac496892f09de0b7427e88c70cbe19ac82689230a121d147e5877f125a0b7427e849d06f6231c335904d124624ac2608467125e13bc28487470e52414c1b4905f20ca24b449584ef124614243a28fcb0e5a1d0c3988f5908ce0dec8038f291249401e0a9885d05ba13f424287bd0f7e0e448038f411fe5417e034905d81d60412803c92b125a248c2339006a0a715f403283c0a09b0b7427e88c7093a157c497892d0f7a1efc7cb838d124a17847c485c5209a01c40828ffd03c6077c07580e707ba08f4010847d047e3ce2826c369125a0a2413b8d81192a0aac71d4f5d873e3d72494c59f0ce50b7649582dd125224ba81ec4eb097a116c1be903a9253033449484eb097a413481e8494a09b198c494501182a23cde04b809b00410b7679b8923125624a427584bd125e0b74492845b06fa142c3a2858920990b7616e907495330e7c82e42dd85ba24ba202c3330d3d0b7620282dd152b167c48442dd925624a479b8923080a11a479087470e521d142c484eb097a0da403282dd01fa198c248837b2022248c1b4806509fe2cb41df839d073e249c23883e90976105454c863515292cb62bd89098d4219ca16ec10501da242435082dd1659411e1a09026880b24ac79b8923125a1014497892909d614243a28589097a41341be9047124941363318490a08f417c83a4ffd89720412202c92b1e6e248c4968467125212f4275850b0e8a1624202905f125d3bf62cc853a9183024405488c1088510160a9885d12563cdc491892d08ce24a425e84eb0a161d243bc874f0da21d1c394892f080a0184829836900da3ff449285e109020e542e2837d1df93ff62028929125612f479b8923125a119c275850b00c21d14823847f07d213fc495892f1f96162427584bd1ffa12441bd904d0839411e4958929097a13fc79b8923125a119c275850b0e8e1ca43a786d10e921de48298369125612f4275850b0e8a16247fe9046a0a715f413b83c1077e02ec310837d073a0e7c04885e7124a249c81ac3e908851016495892d125e3cdc4918467125212f4275850b0e8a1cb43a18f59206a249424085c506fa2bac2028401020a028c26680df027940d608284ff12563cdc491892d08ce24a425e84eb0a161d0c3988f5901be12dc07690771212245c81a867f09ce0fa4803c47f124e414c1cf9006a0ff158c0f64f37a0ce3cda83ec7330e9141ee2588426a0f311247ae507781da03a4484885d20db0c74086902a9e6f24a479b892b125a11b427584bd125e142c3a285891f96417c836907589fe4192839c0eb2049401e215877b200e03944844f379e6e) (ReplayFast.packedGroup 6 0x4da905c783241548966ca8e71054a32ba386c70d1a7d488e26d8442a4433e440ce51f78a3e47da3c5c11309be03b48cc8fc50f163f2290fc0ed05ad487610b85e0a4370364577815b021201c401e91a4a0ff010c83f5219807e159290bc55922ed4856088829ca42700fc8f65211818a0a6a907c3a9097548361e88795072d482e1d28f50a41316dc0fe520782d205b41135205862217828c6d18d0f1d480e2b186baa403045433f8306a3ff156c2da85daa3fb0a0c1b251fb8c0a1dfa6a6c3110bc235328fcc5b70bb547de29485daa3eb025421351f3844217828f8c2d105ae03c414d4ebd832a0b5a75cce3b1d72184475e5129a25232dc638829f1951413633c8de9209947be2ac855b09453ca6291852f0bb537a62828f288d4f1a9c6f450f5889243d28f6c55d1f1147ae2b08564a3d30ea422151e789fa139a8f2c3a11ea1478e0f8825ca3c3027401051df9e7634fa8eec3a30af1476e2e7853aa3b30cac39b51d78b960234201506b87b641ac1ef51d5827a024422151d38ab642da79fc05300e5116e22d837d1e7e142a8e8c6050d3e13848e7c43f08860e8424051cd8ab2432e89390cb0bb509fe13f8366a397172c34351c9915a471e32f87b6a38b04541878134a3873fdc1a651c184e609b41b451bf87c6025409e9059084d46f613a826f06d146ee1368350a373043418c8fec8f7b13143de51b781aa037401051b58b8a1a1a8d9c5c90b96271a8d8c3ff1ca546be19b867f183b04541878c1ca35b044c09a51ab9d9638441728e86a35307f42908f888c3f172430f51a7847e08ec34f51a595de40cc3db51a3846a08cc16b51a181ce032a8cfc0eb00bd467626b84e502610fc608983f10111466e5bd8b69041e2dba8ccc16f02d60b528cbc48905360b528cace451c9e123c6464f29821a3ca27dfc33d01da3efa79cc0991e711e763cd879d0041464e3d987b500410406075806b02013d8e1098f62a1a313d4868443789aa10da3b8c6630ee145de2db9176a2bf05ac8af5131840644c280ec4eb203944de2db9136858f0abc16350c1840243021f3c37307cd0ba62af82e8995700ec655504f89fe413a0bac16102e940ee25e84eb2075464636c8140a1cf110421f83a921cd463e28484670e9246363bc8622a317113c1cf84248e1f3d6428286791f8e0434257870ea313139c21bc083086d3ee60a98fb8a2ff01541e383ac9f8b121c1bb84ba9e0b3a9477882ad1b55357e3318fc4965313fc20e4aef89fa2ca2571cae315de06cc0df8d5e9e071a943394de986560db26dfc37506f2107265ccf031cae18347824c739d0e36ac14f8ea4969f319465c829f18e52bee0e8817e95c72d3c6f481a51b7d1d36571917f0e9a35740db8afaa30f0dd41bb83daa30b436c0835113a226383278fcf1f1b11460e2618428a3032f345f78205177945fe5718b111afe06946e7517d821a429a8bdc48706ee45e607684baa14f429c09f4c1f812a307a8bbc2170bbd45d63508696a2e7449c2ed85b30d2d40de2329036a2e311d457e4499831e0cbc16b42e989320e62173c2e9099e0b9a77ec5911df916e62b685b90a751a36138916e8d0f1a1c262868ca2df171c30f45f588be273a2f9c5f50be614ea8b6c18f05a945ae0b7816d06111c762e0853a82c7058c38e4b479ff23c820c2cb470309459e2ab9166a2d3049c082516783aa459601d817ea2c7075c3228288a2a307d40f9915f22a206728b0c3d500e5457e296819900414576029804f04bd05f62a4817ca2b7014c0ce51598b5607aa8abc5a70b99455601c8072a2a713044e65151802a14ea8a7c04b228545361608f82a297012c0c551498b5a07aa8a3c6110ace160a8a2c04d228715ac0c451418c0e449a89fc5d10a7544f602685690311426e25e909a919323240a1513b8312160c78cc73f0ddd12ce78c81ea858f0aac6d742c5858e12cc162513980522ba289bc55d0436178a7b1c54b226a3d8c2e650df8ace151486f9135805e2ba2899c3d11f0d44c603c81eaa25f056c09742558d2e095434c512ba25632d46cc82a51ced44b615582a11ae944ae8958ca505563632895c29f054231ba894d12905560a846c751299b3a0a9473c51278b62176a758cc5f19ee0aac69a4cd599aa36ec1558eb699a333446db82ab1d6144961e98555007a0e6205bc44d016d448e2a885590cd944862608510a23f036488ec4fd0261446e5e78d790426392a88cc03d0aaa0f4c1cb4b2981b21272576cb291b3635740d78aec96532ca40d181bb15f52ca659481a51bad2bce3bc874895c72b8c0dc81ad03862b82571cae3037e069c5794d91a2323942571cd9115c544666d8820d1805445e6c48dfb040e2f7288ad10d1b61444e6d3820717f144268899109177e08245d1510984164422889cbfd1b56081c708511184163b7a019c033006e00bc5bb501d897a4072764cec905ca383a887c6d10e9d429e25e90a6a21b300c1038e16a217369c5fc820d1c8d44261098d689cdf080c5ed4c9b9c5e390415182a1053e39bc64d90bb1b09441e5d78dc10422360a882c2a719c1440e6c28bb10422370a880c29f19ed39ee0368069004136460d98d54995707447b44c9d993a32ac104820717c932ae6c7820b173d32766fe8d6504262eea632cc9d195636441578c6499570ab41558caa993b39ec64e82b11b0d)) (q (ReplayFast.packedGroup 6 0x3fcc24289eb09d610144b780e50f01251696b867f012a25142f387d9263a130c95849458efe0c5498e93150e8523263a7871b1f5d1e0633f877f062a1e02280c67f0a02101430288c8925f170c96a48c98cfe1404202900d066603b416b85750bce2bcc277892f0fb213fc08a90a104960c1c093830f25d22324277846d04f242bc3a787490e361de41a8868d11f73efc1708368919328844a28f211f7e09b43a788fb0e364c3a3c0cff3096a49948188091088a2322280c5010c07181498345018cfe4034277892f0fb213fc19b869f0bce3eb418d850104f242bc3a7871b2641140618d80e50cfe13bc3ec8115214246bc30189450f0249c451084bd0a013eb627792c1130a143c3a48779235e1a34486492f89de056c806867f0fb224bc8378404925f056c806892f1f5a13fc08a867f09de039499386052566499496c8091119323242874fad8cfe13bc3ec92531f594c9e33f815b201a13bc3ec83150d3e41be2f386051f5b13bc4f1846d235e143c16e87490ef21a32497c67f02b6403427787d9022a13fc4b3896d0faa3fcc2428969260e13bc236850f0e921de427f81150cfe3fcc24483e92142179c7ec868d05ba4c2c2ec892e8fb3025422b930d0a1e0c543a1869f1eb21cc42f3906e8f031edc32f87811f5a1f62992cf210e863d6479284cf0ee14c8e33b8ff2a6430b6c1a7531d9e424c7493389eaa63f09e48579275a4ea1d3a98ed2d72242274a98dd125007a0e642af8670a63327fc98bc46922414c5622b902ea62703348325311a3824c3e1708350a61b115c287902f0e851906320863508314c2e08a830f210d43de26084bd13f11dee22b809509821d2c1cf874321ee1cc43bd530985b642b2983c3370efd45be22a916ea60b3c9c1a590a5899e429438953038bf245d2980c65925ff1584334518f8afa463a97ec22d0b4a089a97dc21117454be63dc90aea5ef198c93652f589de12f46af52f38aae1aea978c2ef05ad4bbe2ac8668a5db2d840578c32a5d7122c2448298a5d31e0424f4fb58b3e3ed2953c3e923d14a7e953929f13a14a9e23392a6917719c42e388baa05f1cc47ac809502860504258902ea5cf18144ac4fd788da3f5a86dc07121b53f5e7eb8510a1b7436c0824f61817202ec0128f60a5cb0fb404452e389fe176420d841d070e11fa850c48721414b86277868aa5bf11b428852dd9e82139a96dcaef070a274a96cc46908da274296bc46d13e14b5620e841907d211fa969c06920154b462af841ca59f0fa421f52cd8bce1a3291fc115247d4b2e4b682dd12a625bc2e392c98cf213bc92f92c79e761a2a962c4eb092149961f4926508854b0e33c85c70d154b06236845713094afe0308104a57b25bc4f5908d133d4ade0cb825c924f115c04a87311eb2133c2658926a3c302648f0503b89fe138c20e492f89fe0334497903a926b13fc0668935092541be95b906ea5771c843ac506f88ae41ba95cc09520e14ade258842aa047408c09b52b58c0a4ace1f4846f0f7d18061f486011e3943de36b8f590e661d0c87b8426a56341f42144f1d8a763d2478e450b898e142a957c3270d394ab61f192ab812a249a87cc6d71eb21ccc3a190f89fab0fa42388fd4a45748ac20b529f88ce4a7a5a1cb431b6a06946f252a9867a469c16b52a788aa272a952c4e302614a8e1d384baa54303640845055823a4154010529f889e278a94ec55b03d945ae08a916a85d30104174529b84de0d3294cc2131a354a5e369834c8e831d043775295893a40cc4635079873e44843a1873120f123064608718a52700fc7b4529181ca0c6c0a14af382de05ac16c462195e61882947d1b71ee54a360b7816d06014a2e01f91eaa0a30244828469b866e1a6a944c55b0ab2126a943c7350db604f2942c55b0bb94a0e29485dca5034a04233844f13714a064d08455134d0be62db82f8a04713fc27190231e8149fe2718134a4fb14cc2ee527b8b86460410582111bd93d7e02c8f5ea027404c176527986363fb60728feca4ef1494010525d8cfe497291ad2350e8949d638d834ca4e7172c2e28912a4e309b41a6526f8cee42927aec3911eb949b62e386869ebb1e5487980448db31b6409f4447888e3d72935cfd3200949a60c7833d05ad499e1c28aeea4cb12d4273520b870a3e5c827920aa10b0cdc842526389e6470e33c91c30d11498613c80952321482e855920b236d497e277850ca4bb17e4802492392461c428b7c26f22dd10c6076877f086212ea92dc60520091cbe2e5808d0f7a1cba92cc27506a1495e8d78288a4ab0ccc8fd52538bce0cdc34f52519f7e2382927c3e3080549362fc86051449492e27e80d9026d30d65ec8b13014630d2924c27311c1491e1398900a48b02544c1524387de11f2920c795020948fe1878136a47b0ccc3bf523b89fa03648d28795201548e61978c1ca18b03b403881048e5f13d4862461f84de187a257c465011a1cbc20144ad812a0f8c27a8505021a0c6433c8141095a1b54257872aa46f179c3bf500788be0f8c803509f866e427a58dc377163548d67e58686a46709bc1a8472f81721b44397523184f2282a8dfc33d0e6d100e232808d0b92100a256c50507c6025422691bf027a12b439586d4a45f0cf434e522d840236c2913c4d7244d1e2638984cf0f1148ae2718136a453044c273522789ca) (ReplayFast.packedGroup 6 0x136c26e871ca58731646a082af1a594af62aa8398a55707fc2ef5277854a0aa467a4c5f98be33da93ac5290b4549ae2b891df8f86067402d84baa3ab18348ab51998c16455a8bec04f204e028288dc189000607aa0a8c10f02a1429626390a486770cec81350f181b2056c87850a1a1420aac1528e7ca14332ec14f8cac9ba306940db8dd098bf317c1528d2aa0d741ac2405095967a0ed476d5071806e1b7c39081750b920dfa1f7c3ef0885419e1ff8f62a08305ec2b2855707b53fa688780b88b4b16941168f689a771e443dc909a82b305640748d3a9f5b05a493b85649ccb3eb4732860f1cbd3eb630986111e0d3d8632c82969d13150c0b1837f0e421ba23c0c45725811cae3c0872a99c306a48a64c6d8b7a07f2633ce891b5e0a7c7544afd81ca45f2579c109020e035c25b80eb25b9277e22b91de93771d0c38382eb05160b4a4dcc15b1fe126d624e8668926b086417985a90536005c8d448e78076060245dc1b9226900ce01988bb16d200d45d348bb805a00c4636480f9aee366c0d68d568fab319c1548d9e829f043c0a747818f02446c1068bfc8f03084c1078bce8e5736ac97d911a8e1f3e4449646f98e623d6495546d788de2bf2261c4ed08c6143a212c7730efa1cc43dc850f0a22130c25384248b5f338476182ab1b89142e2428501891219a2214c457213a1d0c28084288857115c98a842b0e86142a2d4c00b00120bcc10c81fd0a5e0a6a282c0250a7e0ffc213c3b506fd105610d91ec87cf4b644e7846b13d90f9618b834a86e709e47fc90ae8267033409942ed8d4a3f8478186990d3a19642a985b88283043418c8140827f037c25c91d481c71f54049c0ed233101f6352909480bb101402e845708d211b404980e3027e0fdc79087810632043428284ef0cf2497c36984ab094a49c47e386d50e121cac176807d0b5e0f9a09fc45715e6499c79089b481c7017422b846908da024c07183190e863d640868141015a49d2071c40500ba2bcc8338fac8127056c4e5906713c5017602e80932582426c3c0409381c604fc18c805d07ee1d0c3a78f590e3641b404989871f7e0f9447e4093821a0c643a18f590282024c3a7871b0e8a3f2c93885a8827f038c02e815b06e604fc3a1909b0df104fe0868f590e0e41b409f896701be0cf416989e5051619e4175437382b6101418e896713ca1b5c27789df21361d147e5909713c904f645e926a81c71014071874f0e3604f4202805d02b6265c1b986a1125223741f2c27306990dce3a7871b1fd226e209ec40500ba056c4cb831b12b226ec277850f0e9e1c6c7df88dd01c309cc987405d81c2017418c894480bb2514202805d01c7426c287931709de26a493389c080bb0c54070831b080a13fc3a1909d0bce1a7c26e84e101c62584403880500b9038e27f840501c21d0c18a909d0bce1a7c49387451f96038c3b884e109ba0c6c18a87fb0ff2256c02ec0ed05ae12ec7c8805d117a0eb42cb8387208a1072071c31b0f6e1b5c32f896109de1a22070c94502b6038484d850f262e13bc96d89ea81c30c54387831d021a02540ad840509fe0fdc3a187450e9e3d643988927213a41c42c48fcb0da204f42f386a101be12ac258869f1f8a109c26e84e109860dcc1f284bb1176038407183a3101e46641698a99117a19c41c381870ab204141e58414901f138428387d525964b8c45e40e3862a056c202850708fe24d407190972579038e16b810500a63e441d640e1821a04f407180e1101e25a44f589e91f7e4b0c7b088e691771edc36b865f0d1225ba387c15b080a1c3c84d899924ce267c85089928e1f10140ad87ed0fde141c3a187451eb21cc48178927213a41c42c48fcb062a179c350869f133a267c26e84e109de1c3c9338999097a2a6482084bb074622f497188bb05b9410607e80f920812a662cb858f11791c3e4c98a9901be039425d895305ae065c0ca83ac8df3277c93389e52142272a2d4c10d0e0e13bc33c870f0d160bb42d483e787ce1be2285c143028212ac2854f6184ee3d8287cc6730cde154c7d7509d8e623d6495c473384e6427236bc31501da0b5c1698aef0f6e499c06c83910cca0a6c0828013031e01ca215c6d721f21ccc253842a8853143c28884c308514b06277850ea0e302547ac8731205e0c5434e85e720e14ac622b8945a05e1d0c4a2528789de4b0a21bc4e3086d42d625e90b4a50b12f496251ff881647fa8a8c16b22a12a662298a98a4a719ec11f91f0a3bf11b423489fca3b34a1420b51838d4a4762850c4ef0e95192e327840f0c9517061f585c0a0df13bc8ef925ea0b713bc69f50598b420f6a7d7c6590cd13eb6236845713712bce22b84691341251604a8457261a144426384c3094e050482c91f4885312ac2144501898e143a202c603201a140420293070bce13fc08a867f21422514076833315e60b5c2ba824b060e049c9748faf04f211b47d690af0a223c8426384c3095610a45114fad8e861d3c398871b1f5a0d441708fbf11f93ebe5148a2f09d61f624a2d3070bce19fc4a2827908da3ebc85785111e42131c26184ab0f0210a604a928708513ebe23685e70e861d3c398871b1f5a261c18d93209f5b02548c187d8928b264451480e50636025422b87d90286130c82d4781a632499c51144058a02056c806811509fe25144f286050cfe)))) (q (q (q (ReplayFast.packedGroup 6 0x1656b820b040a2e1c56b8cfb15b230642a4820b0b8607fc0028f69261a2e5c01f8aa116ce00d438f87250a8e1d740b18b83047e2e5430485670afd306656b820b0a2a2e0257cc72515f11afe0d986be95b32b5c105851515b200ac5c08c19041607445504c19841608145c34ad995ae082c1028b8715b215a456b820b1832145456c85690ace33ca56ccad7041608145c38d0515ae082c56c8c19838e2e0a56cc51515b2341460c823d19c52b660cf8d0b0a922b5c10585151eb634643ac872106fe0fdc56c8b83038e2e0256ccad7040a2b6268cc19f0a921612679cce3047e33ca685c5490dd24d1c3774d05833e1afc56b820b040a14545508b8703a22e02680c75d0b091afe2b483b50056152435f4cfb8b863462672c1ff1ed13146323828895f31d742bf4035806a2be25c2c1ff1e892b5e28a8ce503fe2b5c7a28d0495af170c28a8ce519f6349c56b837b000a342c62891d7170931466808c509a4f170c7f44cfb8b8633ec7f44d1d83fe341e01d8f6899f714546728cf983fe32aa56fc24122f91bae0d38569009a44ea361c569009a1baa28ac20904262e12060c1cd0a2900160ff8179217642e40cf8023008600ec9a68fd115be4c9c0e386c31a12316c6a28d1d1a9633ec0b2807906e215a402580670d7a151c002914b01820aec7ca8d268d87082c6828d0719f20ed4282804b0e4e1b0c033534d833e07fc7e78b93171a2a8499381c70a922e445c183b50ad21afe02580670d7e1b0c9a3c7210e7e0dfc2e485829a3334645c54feb9fd615fa7b8c6391ee14c3e2b486ea95bf2b7c1058ad695f700ec57d52bf807a2cb295dc52f0ab20c4c33484fd022a3e72938cd03040e33b286bc58521ae019a8ebc1ff0d7614f42ae91d69e333c642c2521b8a8e058a8ebc1ff264e009401f8f69033e071c8eb820b1a96351468e8cfb0ad216143ac8721011a0dfa8ebcd091a0e341467c8505076a15a49874d01855e3402887c56103fe3e2427e90f29a3b352c1da8d449a3334f41058d029a2b157435d8f7298a7314c5c282011701314e106820319c92b667f48cff170e07fc1038ce70aba1aec629802d0bc2178c56c8d1d055e344256cc52f0c0e05e485c8669033e010c01d859f091a345456c8d190a860ed41c09091a576161a82dc52f0bc5407685c90f30cd13fae3ad86f49fd33f3c7e8cfd10422082c67f4fd19a12080c68d4fcf970e2e4c1028b8489433d9c2504f4d80e2077a24cc0ed0931357e8d28394932303cc25d498d821a1b624c5c0d9020926161f191d68e67443c399466d8d421654336497d82a603a404f8f4c92eb0c6c18e899c87770dec1dd496d8b420f724afc44d2559244e7ff85a290eb3fa428747e7a57e02ea2ddc32b2121055e07493430482409a080c9910fce055c4af815302ba21d44c681010b75235627984bf1abd1f9e3f381571f42257a3f3c15712be21d44ba84ff238a244c0808fcf13190406080896d02ae257c27787e70e9e1c6c938831511a925d60ab895f12fa3f444c687e708c61d143968fcb0e5e16ee8d7891287eb16ec1fa48d58cfe1a7c3ec860513091f9e2778f2109861d2c4c5897d24ce25d20abc67911aa21d40ab898d0ee2262c3f2c0d91f7113e618a902682af235443a815709f2043c3f287e701d24d0c04b809b1f9204c246ac8d525ae263246ac10112da19e4277877113161edc32f815f9a7e1e1c3c88f590f723f1c255925e8267147c2b686690cd904069a3813312fa118c080898b02be033480e86631321057e0ad812f132204cc4be815b062248144899273011a2e4a080c13312fa056c3f287e701b213f490d88d5268e141c231815f215604047f5415f92ea1204962806515b904ce0af898d0266499c4ba87b70cbe43c44af84c108d214443a28fcb20b62642099c991131613fc0ad815f131a12f492f87451f9613cc84b90650266257a9a5c0e702054d268398106a68f057c4c651c589fe47129a2c4ff24fe1072168c16f02d60b42213c543084d446e2b585ad22351d4e2a38f7f1eb6146c3a94b43a68a356c0d98b42a68b05c40df8b42a687054c7a646eb8dd60622557c02b155d4d062a885daa67f13fc9324085810e16dc04281fca67b0a7c74b52eb8cfe4bac273533b805e4ce62d58079011e4cde36281eaa5d70cdc33f92eb266b1dfc11c830aa66705bc0b6830aa37303948dc533189120a6a200c24108850ee6200860907711c3618e870ca65f014c8aa532d8d26097a995c883051a21d2475d1c105ba09ac13888ea9a1f347468782a719cd4ca65c380a315b14a0e18c831b11953db67b6808e8f0b03ac3c250c1a182339a6b1c20b1ac5430e28f9282a18333fc1038b869e4743047918edd0c123b7a860cee11dd218547775015a02a430c8608deea02b35e46d582051ad13aa67558db10346378a657ccaf202a3aa2738ce7105460ab46c44e719b2a0a9c738532783a63e0298ec0c51e2e0c7c14d53198ce6154c7f0509d88b24272987d2bb0b094c3610f8caaa5f7152c1099134a5d3172c2e2894aa5c7118428752dd8cd219c2848c6a521212306460834ca07f40fc29d451789f2055c28b45958b2a19ec8ba43e585b60f9292cc2e124b11c3633c828d0e194b6e83686791eb222da96bc6a309ed4b2e075806b020d3fb616d8feca58b1e5494a46af8d5e1d4a38ec4870912) (ReplayFast.packedGroup 6 0x65c16b498598f2081c5b7494589fe13f40f644a182f21282490c54f1f8605d2420c54b15d1032617a80c90ea120ee6cd81b31aad20de1078211170120a615282a91b89209e27d8f5c901f36741088ba0835320a4413880f035206c46bf482990522b640da81bd1b9d20a66ab8d5503823572413c1a1034e2482403c5b7164d200e8828c748fff14bc29086688fef059c7b48521001207f23f9ce8f19a60a8475a47b596562b541508b228f4f2dcc5be82a316e11e962a591388f3f11344c24775854a3eaa30fc1fd0009121e22a842522dd10ae96b842b106e1ffc19b842b106e1ffc19188170f4e3df43bf86a10bce2104422867f06f2121c08a83b9183a139c41387cb09fa112c41d861f0eea3f2c33191ca8a5b0234605442b8a5a20dc3d386a90fe6200c3fb85e7085610a43cf442b8bce1e9c22b86a11efa0c5421587a50f6a434c83e87808fef1fdc34d88068fef1fdc3cf869b8d421a6a3fbc7f709de115c95892c10e8a1cb441447f7a01a1fda414c985230620a418d900d1a4e1f4a414c7ef235e0b72401c095201a1e7a3f9c8030a0e11f400a801b01421e9c22b88370a6214942ed87f30cfe2d3c62489450f6220a427687d8928b115c5de894508522f4618a9236977b1e942e287b4969f115c04a87a50f621ed43d1930704f2179c21290369007141c23e8015003602843d38457106e0c8c3f9c5250a62176c3fb88070f3e200c04a85c518911dee3b9868c8a5b0ee43d388370ef61fcc7d88457169e1d0c29a852d003e006c00a86a922f602843cf829d0fa6067404a931500ba307c1618c1a969f4b04403477b906e1e9c5e887fb09d62d3c3bd80df1f892d3e354879e8a0713ec24e43b98cfe0de4243811520ed0e7e22a909b0e8e1ca43a2872d09d613041cf83e306fa0ee483c44d18cf2140c1f184d08fab080c5cc445b897a116a195cb4f18ca0a8c15387d484ff0cac13f4ba5977a35ec6b58203174920de792883698cf39c46334b95824a3e6241bcb9525ae20dc3d38fcf0d521e8a7e7c81708ae0c744a24b95906e121c1bb8b9522f21f5a7d8c0710b42461a5cad18325ae121c1bb8b9522f21f8a5cac2e30f4e003c00f801b002a3ec45ca8fcf02b21e727e7c4290bce3ed6352869c972b14d400f80ed17293ec618a87a7001e007c00d8015064a040422c894506521e727d5c2ab1a413cb632f904c9b3f090c34c4837a5ae20da464c6c522b120de41b86a91192043418c917b0fc6039416d8f26919320dc96b87ac906f1e9c35488370f6a1e9c35488371f8a037c7e38f590e863c841ba8aef107920de7e280df06ee121c8bc800f003e006c00a88370f3a0c5c4648780906f13bc33c8319021a3c9c7e386d50e123f2c17582a31a7d1aa60748fc488f31aa423c4833850a3ed2417c0a31679203608690988d471a847d845178d46145a3edc28d062e39ca3d3c7a725ae20ca3d3c37515de20bc792880d090e0ddc41b8fc522f203a43ed93250f4d2d3e6328b4f05420a946cf48e783aa239a792cbd10a6a14946f8c6691fc12f461ba8aee9783137425d4bbd977a08341038df0977b2f441008bc08bdf063c14445ed97422ef41048bee8a3717b428d85ee9baf087c0bc4dcb8baa476a6a2cf9d109134ee32c91f11ec1342e10c82f32351341610a8afa979b16ac8984aa1814a310a4ddc4ef1a76425a4a8c0a5154125365e68ba104022ef24a3c663216924fe3318702926f438c2b24921834638e248ad16b20a921a619386a5171a1a623e6c7cd208e21a23e7c28f05a51f3649b92d712a23c843a18f590f9a24548368921066e342c16e9291012a47ec4a347cd927e1f3492a89208f9b24fc076893725ae2544790810d067a181434f86770f9a0b7418c89ba8f9b1f3c3e685ba927f24dc96b89511e421d0c3e787cd128e4c5449f8921063216ec16e493fa5ae25444a384290bce48f249bd2d712a225342428dcb10d2375c49f846309861d0c7ac87311e4a248449b8947012a0f8c8fa839d21e20b749489179122924de96b89511bae24fc26187431eb213b44a68d45126e121468290189e4b4b5c4a88dcb10d2375c49f84c30e861cc47ac8463129a351449b8485021a41b49568915128e0e848bc4dd7929a351493389369b971f944a64d4b82a643926a2d2d712a24c5c3a18f590fca21a46a289b921e242a448a4d458e9e1c6c1d787e510d20b7496b895101b21d0c7ac84c11a8a417c6a5924b0626372c98489149b973fc4202923a9a971f3c3e6810b1e823c94036900b1229351698883689a4f1a848df4d198e224c82685c7431eb241b419189209a0b03b4074891510d241b4490867f260e1f6484444d189a2434267dc0e926851c3e87990b883d307a43874cf39ffa10ea24ac4f30929338e192836c9833162c3394b978e0a3cb25cac29b05a52e462a98ad68d4f0a1c35344278056109a5c6ca990ce52b666eb81b91b95125625f849495af1a7484986988b2b1654339413982a604e2491cfab20d90d1e49183468c4b154431285dc8bbf150c1d8860f15f20dfa28ac5b10c56177a002c51515b2001456b820b170a2e325c1c02700cd2d9e2b3858324361d5a002c51515b2001456b820b17222b5c10585c303fe4c9c7e74ad995ae082c5c0457f8e7a17aa002ccfb15ae082c1028515000a0ed45c08b87261a2a8201ac2af19e9)) (q (ReplayFast.packedGroup 6 0x48f4212c5e70c0a283422a842522de46bc49c4ec3a5ae285447b8a1706322b6413a908291ef286454a88f705c24b5c50a84ef20fa3b0a841cfbf11ed3b0e80689ac95eb069c57a46f38a66149c3794e7d96ea33141058c7e9ce72cf46d881bf1dd9365e6018ef30416385a658ccb11b2e0a947394d9d991638fc1548e1e8bdb420c70185ed040e36726c3cd871b4d37b673e8d8f041e37b273ec29f0546441a6d0cda11cfa364c1568e9a9b8b0ac47164d8f973e35d41088d8e9b4337146d082a71d853da687f90fc9bdf30441548be499e339446788e169b0f38341008e46995f385c9168e508bf70ddc1bc843b085513c62788cae8be717ec21585f29a37393c60082031c2934267188c8d05423882678c2031805339e6f78ce719e2080c5fe4cf19c22339e1088205177d2f1670f8d87041e39e25c3c00517262e1c68d4b93800a34225c3c20119e120de5c3883719e208345c94b8799ce4a645c34bb9978a2ee233ac03b22ce42e433a4deb8406322464c82a31915321e01d81c91ed131f61088dea98f731ec63e8e05055237e263dcc7b190e0a846ff4c7b855e0a8c63d4df59bea2f1c1088e1aa1af435c101820b1929435e5b7820516f5434e35d8523242142868f68d6e9d13362c2d48f889adf3a246b750998e1e126a6b1c201041a2f225ead0991b092ee65ea8bb90426358a5dccb9d04122ee27e1cbaf040635c263ad0a11f8631d2860c0710b42078a854d0a92182322c1528e1ea1830aac14f8c88a15335dc8968c62a13337dc1038bd89ae7084c5ec4a5d854629725d8cbb11b0a080c6b95029842229d2809ca592131203e4078d76997708446ce45af8b5e32ec15682af18e932ee65d82b11b41362e2908523205207f2650c10d202641b2635cc6b1b163282635c29f054231aa703cc9b1c0e080c5f94017852e0a54297801703f9426606484e6a12f099c05a80a925d93b361339103041e08346094e7f83e608aa735ce6b06c20d7c68d4e6b9a9e0d747354d23822a0c1a62ccc591a463f8c0c38ecc9a4739fc62ccd2d1a460a7c15182a11a8233b49458c589d9b34b467682ab18b134966778d2f053e349273fc56525861d4400591ea8acb00fc90885230ac932f674e8da31cfe0ab41558ecd030e32f273fce9d1b460a7c73f469589c21a54221492589de43442308924a1273d84337508986f64a1273dce7b021137ce33f830a97ab2f146c08df3040e2f523edc2db0fb5371614f82a31b89420e2f6820b0426359a71bce37210638b414f8d82a1070ab41518d749cbb2f2c1518bd69c6f38fc6bb82a71c3d38967128e370546397283ec10d06321b4c1a5501b8d42406a68bc60922ad2e3e2a4803106fd2b7668b8add015e2e3a83cc545037e2ba2530c20714c141de03c81a5040e3572838c005172634241038cf0a0ab13ec7f94e198aae074c2d14db79c32302c1038db6a09b157411286baa0932cbc58182e5162d3fc633d8fd30d393f5e7678fd71d153f860b5816d04b93f5e1728e169fa3024c3f04fcf819a042485088e71f8736841508d929f573f6c0804a7394e619ba764c0930fd1362e1558d8a9d0b002c0394a738aa619ca538c53b032e47c21d6c573075929be33888e7058d29b67648e8494d700fc0c04a6985c209cc7184a67a3b21782532c7070e212966245933094a70b847184a4b8b8a46348684a3d84f2219a519c3d120911af62a4860d0b4e0ffc2e64581835a44f22a0c5b12085070631491268317159c2a081c10b01009e5298a59004e239c5298a590ce200ae244848525fd009e51e8a33004e02bc533402794a629645368a5314b200ac0bc8fab1466294c52c802b2176292c013819f038e074c5328a6b14e2012c2b48a7314de0ed403386bd0a8e062c15d82bf1f2a29a2539ca531e8a2962015cfab14a629645398fc31f9e067c0e381d314ca29c42a0920314e215a4519804b14de00ac1da90d69f9f294c9498a589f873eac25b81049f57294c52c8cab14a62964536c21f14d93ea631d85da9f3315140d385690b053e3e2b385849efb18b486a4c1f876a307a529ca6b0556294c5364f5d826e3c9607f813494a7292c0938a529e1713fc20d4f018ad645143a0c7410bd52d5e5ab80ab17853a3e0ff82050d762db26f7ce4b179e082c6f74e89a4f646041018e029adf49ec71d4bc5978a083410882031add2f165cd8bad04022f125cdc205041e2e6a6f6c2ad2679373e32384809b3715642854d7f88d211b44fb4d7b890a479a663c2c705de0caa657c4bf1f51301e232846d13e90fe61fc8c071dfe0ff478043f987f23c2c1fd8c1287f30fe41ff8c0e858f32bc1638c69055a331a6b5d2d5090135762d6914f1f1e07aa288c5111aaf13bc963494d929a355c6bb82031acd355e10682071bd9314e62990c09aab033481e4d0b82e62402632c63321a9307e0158e889837153c8384921806e24823cfc4f50f3d22ee10688ba88b713b422d4bbd89162ef25c0c01b17012dc62a78b708de3086c3784aaf8b52342a312c5b10c4918060308aae886f136c21b42f9843a0be22fec5fd0c01066e168819a88630ccc21844af84e212ba5dec4b7232d2e0600c908296e713cc84b4b71806e0e0a5a7c5910ce5263618c898c8e671ccc3a54b2b84f21b641a684ab1fad2b6608684ef252d0d3e13c9279069e131c97c871895ab) (ReplayFast.packedGroup 6 0x4c9c1ef500f8146023c621807921fd248659e8c0307fa0ebc6d889211de602c477280291ebb081c70b82371273028c6214029a022063428389391dda00a436e8f7f0146310c63282371dea452470b49398c7e0634283855122ee385c051847d188610d449c49219b622cf41ff8213124206946f1857f814611ee11e8c4287fb15fc1fe8e5108f6300a548c1ff23d911ee0598ee5031a141c0528c4308f610cc5488d431abf03f425d4af99b6205d40dac1b51d5518ce2b6863291df198c3e6464981663942319c1d5201d18ae0578e508aff0ff4282ce5123b6300a1fec5050c664afc76d8505180615fc319863f1dca0ff431c8eed202218ac0c680310762150c053845706fe310c4f98727046e2be43658e171b62081c04746338afe181c2828c03031a141c77986491dca1914319847b1dda3bd42d38af91b6223bc76d803d1abd2be60e8803b00e60154027844309aa138c7ae48ef9806419c3d2c1bd1d55192622287a50c92029c1228c428f4b06340eb83fd014e11a462188ef009e08f4039803b1d5115fe2828c03031a141c2408ee507fa35fa282cc03210614147798b3d0c7e41da282c607167a063428380b11dca19143198ef50a0a108423d45058b4e3bb42b38b3d0a0a3b6c7c38db11ce6084c3d2857f0db914162b3853f076a2be4282509f83fe1782808c07900ee404284ac0b11679420e59e8c03031a141c240907781623b921fec3fd07f63bcc95f8edaa02343fc6214ecf87fa0ffc7728b5187a23b6a532c23d1bc524e611e8ef520ee378a27bc2511885063627b818c8edf36c41098c028d370ebc23d418d831a427c3b745f78bee1a6a3b7c18d235e47d219ac33513da09dc474418d927206323b6c5f70d2a1a5a39bc1ff051112b684a8eec831b12b453284f716a22e447678a950c0e17e439b8ef5031a39448089249152a09cc7ed88d2831b0c541338241046a08ec1a68c431c2e378c388804d00f616b42b58f590bd21dbc3b686b71f1a063483681ee9d9f2e44650c99b12d63f6c4f74b51911e2a5442982e11d552996256828702b60dba45cc7030486481a28dc23f1bc512b619684ad09ee22cc8418a64895b13dc8fa81ff16a2478c4f689c3146212b418c8679144a49347678ef50d2e0cf428d84e102021dbc3b691cf1172328435b8f8d04a60b7c88d8de2a3c7478c53285c5138a09e408683191fda479c76751e3a3e227ba5a8c9d9135e286c5a88279021a3b3c7f691e2a3eb178449d8ef2a3e31714532ca651de5479e19e898ea3c70cf44bd4b51862a0c6413c869d1ca218141228b511355476e0578b3ca3b322242e28892a3af385c1058c02a10722c42e288a0927724ec518908314391b163629148a37b14fc987493ba37a253c2e2893a9edf148c7b74ced841a33b28e5cbeb1b2a081c700512d9a7a44b467651bf97d636541098ea4a37b171c2e58a1a892f125c7ce4c9b85e6326a8d1d28922792e261088b889ac306ac6b04cbb841a32ea82dc52320b542667a290989d0f36ac14f8e86a32f465c2e385c913b9465e4f885cb13b5384e6d68bff040e384a159c171056546363558366a30f239c59e518386b238c2873cb0b014630c283cc20317152cb6596823095b30c6456c473388d21cca176c16f05d940762fd90e69a2f14fc68b4b9b84222e6a250d29309412e3e1938fa4867319fc19c4029805241e25c0c3ff171d15063138540900f087440348bb8a8a22ea008c01117012d9e0d98b668b2b1a842ca4ffb8d423fea55ac56120391bae2a286ea92a32ad499480a912a1460614091e28847108c780411f823e0fb478e4ac5814a2b1208dc3411fe103ce079811a96872d0c575517d917a1a7a7f8cff10d310d3e18d834e8e1f4b9c34f45c189f617047e6870ea2eb072c12d5173867a40141688702a2e31994333916f8e064c1a761cec325d21f32808c27312050cd613c92468237046c19a90109e873dec7a151578cba1c0a8a5c5f722e93f767ee84c2a0234ccc808503f9e9240fa89fc48525123e7a89ecf9d0bb944ee1268eca85a70bc417982d2a2630b6c17088d2a25b084c5c550578b3a45c220dcfcd0832106c1c39056a20b11a450550ff846e385a87ec317263d3f4e2aa85a2956319bc5588672818315440604fcd8bb244fa798cecf068a3aaa5cbcf3105310ce619c811b061524b600980e71259177e2b385de8ec73f3492f47038c0a10ac7e946fd851a1d8c38186fd095612a45cb49d785b6275a7f6c31b1fd92e46339809322f60cf45c8866ea1e3419444250e5a502270c94089a5250211444db50e381d6041a607cbd916ca02b460750838b921f32761d2e90b9228ba532d12322e528668e7847c84ff1a9413f4a178c1e39224ebc317051a275c1a44a0d86e60d2c26384c513af299417549ad807a10724bcc9791f7e46f24bcc94b04d23efc47f489f89ae138420b4875898a143a411c27110e9208622b8a20884b110c21541338266227c21289d710420c8c4d648218266227c21289d71046208450c86a51e064c6456b83271fb625e2196c15b1a8504ce50689d7065a1a9434c867b1f6a208c410813314e622f250ac2791ff128362129047113d24e60a98d4291ef03b48d14425943223dc50b92d7142a24e44bc831b084a4b6c4d64425a5ae285447b8a17084a4c1a49cd2d7142a23dc50b8ec3135a))) (q (q (ReplayFast.packedGroup 6 0xfdc03a808f14ca2cf420a8eed0afe378c6018c1f1db617a620790768aff000c03a808f14ca2cf42bf8c02882b000c03a808f04424c9a047c0031b62023c20a8c43046e443220acdb10bd23bb420a8de3034e058403a8ef5000600a41fb804d228a1ba43908c03202200bc41780a71dca350c2078edb06e22dc435980cf01fe332220acdb1011e105488645e9811e36c42f5910c811f36c42f48e171dea16b4001802907ee023a2f4cdb10bd23bb42a28ef5000608dc62184151bc6069c8a286e90dbe44d460145e99b623bd4001802907ee17ac2f4408f9806404404745eb800601d431c8db10bd616dc42445eb80ea3bd4001802907ee07fc10b85e99806385c80885ad011f4cdc2a54075800601d404781ff195610d2047c0751de6023c8eb4515876e2d9a047cb3d1806023c49c44358ede3bca047c237000501d677a8ef30b4e000c01483f7086a3bb42b386091a2e1d843b28f7f0e7a1c8c28a808f167a17a470b8f65229217ac621807508422b7a2f4c1d11a0a08542b085631dee3b6c36492931991023e77a802907ee345c3b38f750ec2151c04781631bc5023e001802907ee08cc70b8c0300f2009404745159dea00a41fb8d170ec23dfc2a380031b62145470b8f65188608f46f181a72235152e0178b048a2b00a41fb8d170eca1b846d884151bc6069c97d8c02886b3bcc21a91870006300c01483f7004a14540e982151f0110d6779802907ee36c4601802f086a145699c8e168a0b232404744359b6200a40018ef3180600bc1fb8233046e310c03b808f0d8e1b8475492fa882b08cc00141b583fe1892001cafb0a0a000c0da803b152206d4001855d0a0a05a40148c03081e3b6c0188e5107ee145477a81cf1dda150c2a58e1700f2023c7b686c7075e1adc20a8de30b02310c21a842b04b23fc22a5c5151dea300c2a58e508a2b06d400180291806103c76d80311ca20fdc2f28e17043614541268aa08bcb01e4362808e800706d4014840f1db639446c880030d8e1b8457c400380063bd40da80291b22300c2078edb006239441fb80a5011e310c03c85e4800706d40148d911b62300c2078edb006239441fb8af90dba1b8c2a38f75014a023c621800300f2385c1248de30342450a2f2c2511c2d06d60da86728a97094455044f78e7a17a220ac03b00a6072403941b5836a239c28241cf87aa10520dacef31ca236c401483f7180608c40e78de3036a3bb430b81b91ec6169c2d58ef50496385a0e7c02f1ca2083c2a5802907ee068442086dd0dca3dfc2f28bcd09ed06d62828db11ca2083c0e781b506d113de05291d509ed18ae84884268a2b3944798836705b912ce03980531bc606c475544158c5a18ca1fec62920d10e0632283d5090106ce2318d7e831b306c374402998060ff40d98edb0702156c01483d11dca063445d8648831b06cc76d802922323bb41fe83d11dca0e042ad83af180636c40c681ff1b22081c28a8e171dea08dc3078c4304661bac6f1418d83663b6c01491191dda300c1fe83d11dca06343248545180600bc80884150d8e1b843d28ae8882b118c047402998062cf431581b31db600a41c082211e8900a66018b3d070218ac6d88c03167a105405880291dc910566d88f5d16790e060d98edb07fa0ebc6018ef307020f4488c8ecf1dca105432481d102f511ee03c85ab199217340168f76882b3bb47798ee50c2a300c6d88213082a378c23d82310ca224f223dc0a708f510560d38f9921ba4bea1c0cef318062cf431581b31db6300c1fe8381167a0ebc0c68507082a3b941e78eed0a7e12cc6218c651dea18245b38de3038e05ea259c0a31805105684a8c0287032cf43158db104262cf41d7818d0a0e425477283cf1dda39cc0518c4318ca3bd430490de83670ff460181b3070200ec3308e5112423bcc54883fd03660ebc1c08661180639444908ef315f60f547768543031a141c20a8e1700f2029462184b31dea18442b38feb2291105601d841495f7394460180b31dc924861d78ecf0a922e04108872501663db405287671dca01e462189211c2d19861c081b30cc23bcc532c55d1177088457d4661870206cc1fe83af18063b3c3308ee507aa3bb467c8b810e4a1d9c2a4818d0a0e3db468b80771dea319462146618cc2082c70b82370eab029c621466197021c943b385491eda466403c807709ef3bd427b8e16870306cc60183fd075e06342838db10a9e403c77983811ca202cc77283d51dda22ec0dc86e50e7e02948a38c431dea12ce31490d48703300c1fe81b3201e3bcc6d88381040e385c11b8c43014e3b9431f921c8703300c1fe81b3201e3bcc8088db10a9e0ebc0c685071eda0fec772863f07960f5423e8eed243a385c8338ef50ace0e0425981a714c912ce2d684b302e90e0677a85ad0a9e0584601803106e2310c2218f6509aa138c37a81370e461d5406683810cc21daa833cc65047e310c6f181a70ea71d4c36e81749edb00c47b6837ea01f36c401883af1d9e2e0410987250e4e1d9c365808f00f201dc70b8c4312423b9405982371ca124861ea82511dda345c77a41b398062cf431583fd124206cc807863f23e5403e11090668367248459e8c0300620ff41d78ef30a920ffc5c087250e4e1d74365900f03fe082c70b82331bc64c9c77681b30ad2028c2c18c430c12094477a506786f6) (ReplayFast.packedGroup 6 0x56c8498d2a8f8b25e448787cd09de0c6c07287c70f8a0b6c856834b1e4e12a43888713099e1c147e582c90d120a2c32f8ffb069e252a4bccb4d123a1f3456c8d2712f12d3691e85e70c0a10a44a0491584ce30e430c460f86422452305c60f0c1636f46f381a5169932e67328e6d1e26186c78646158c2a395c730860b1cc5185665c86150c1e399a65ccd7f1cb1186665c86130c323c4261cc6110c363c225adcb5b014a02b45f64b5b987202cc5ad4d0d9bc6315a3eac7d51a193aa61538cea9cbf33dc6a782131731036e06d92409bdb135493f4c3588d6397a503c17b21e647ac24d457fa1e608c20d9c1b30afd0c7e18f8d228aff15fc503845f143529c61688a7096cb118c234889486230364097427f862209fa559cc35156602a40578b649ba3319c2f882c69ac301a487144958cc61252489c3cd122530be04a8c2e962713b42758132926f118c6f6476f8ede24da57fc4e309b2105a578caf1162637446b04af196262bc40d08afe96272c4c6e88d849d1f103c1184e85a10e4bf401f82269ce710148e24e6b830e1d4470381049cb733a41508cea9c332b5409e4e098422391a703c0131d0937b623688a28c4318842864d9f84ee367a01bc525006d358e6b18eaa9bc70ab4627482388da208a6e9c65f019a29bc0824da988ae278a6cfc50908ce15f43104d95a20234aa67ecd351a560afc67e4d7f8c12396a6bcc48520a924fe25e893e965b3e1c5964d738326092c8be40b9889602e22f2c2030bc92e6e1088b9a94674834519469d8d421a726b1c35723051af610886bc8b8314a42e04d1783fe381a08fc019023d34161338dec925b122c4964b9b9d1e2e6a67fcd9b2575332652c8f42995742f47e14c9f813e10ac79b46838d0641ea5ead1031d9a35cc7354bb197aa358c5d84c69841a2db2632c2eb09560a8c8374c4d897a454a3b1c4ef0ec52d8e5b18c0708551cbe2618f3b0986118c3a2872d0e5d30b613688c0985711a423189c898471edc4de4c218f6e279a60dcd0d06be33fa268c4f509a11b365f98e4104223b02257c99720da259a05cc271011a02541f180b9095e1b3426386f8980f18149174b97866e43b2562c10d1f810cc61988b9695672b145594bf581fe4b125e6c0ed05a92e0656d900896cf12640804b63867a3fc25acc0a5016631325abc5c70b96228a1f8c1f307e12d4651f820714b52cce850894c960b11647db4afba2fe357a57cc3c71ea12ba624291a28f13171c137929b0db2131c3c44adfa4663fdc9364adb88b240ba550c3371be52a760ff83128a5b11942e4852c94cb02b40598a9c94c302c45ac4a37946e2d8c0588c4a946f02ac0518c0c8a2b14fc28a482f96ae028c0588c2c8bd317a441749399856081c61147a58f4a2aaa490c2ab1d4123260638294905f3b7459983b51da11e96581820715cd1d9e3d28767105d22ee1018bf8908313fc91547a58f4a2d7234ec24d0d3920be61880a71c8d1e965e780ad17f11dbe00582948ecf02cc0528c3c8ec313fc811474196ea2fdc2478c008e7b10ec1d3908e8e4f05540974723804e298452246eb9b522fec1038e0e8dcb368c704820717e91b2e9388b8a811f023c6bc8b0b037e3922259c6cb15b5070e0e184b28c570ed431546e39c1a44445fc46df875e1202365cb8b01463082363c03b23d51b1602591bc8d5f0f340dc466195b62e2c0588d388cab135c32a46519b3e1a5a324c4d720c518ce23f92a70901060e2ab81828c5f2c0c59b820b155500de29a83790e0600da2c8c5910b322b5c121908e8c4b0ab4771457f88d6301a2a2c5450afe3a8c0d18da88bd317a476983b7166117ae03c8f6c8bd30ec41d98b348b5716ac6c482a118d116ae14f82ab193d15fe2a281b1034e36522a5cc4116ba084c61145459bba35640de8dd28a373b7c6d3821317f1141676181328967439c5e7447b8b4211fa212c2a917b9108e021841c8737028402b839a882b15e484741c383862aac0528abe838702a40578b5c83731e1403941b78b4e108a02bc0570141023e0478ae7038636a2047c1b9036e2cd203ac5670ad6377201bc377084900a61d78396804b15ac3a0914e8007000c012803714ca2cf40148c030bd200a41fb800300ea009401b822114ca2cf49938eed047e023c6f1403780ea000c012802907ee36c423d819f09662cf411f8de3034e3bb451b83af07a63b6c20a80370a9e0dfc70b87270d96300c103854a896736c40d2851a88f736c40128075000600a41fb847b167a105470b8c03005e081c2a586c70dc22ba40ba85451db63bb40eb83d3146d11ee23d8ee50162300a23dcdb1004a00a41fb840f1db6300c2a784151c2e081c2a590c722710096001802907ee3bcc0128eed0a7e300c2bf85ab033e141459e84b31dca106430a85631ece341490c81ff08f6385a259c0750006141459e857f007616ac0cf80291de600947768c0307ee091411c8c431c2e01dc10591590dee3dd47b5803116a212ca2d5c00300ea3bcc0128eed180608fc6f18569047e378c1228c430472385c2d5820b0d5d141660189390006091403a408f983e3b6a012cef300ea000c014862f0ada300c2bf8e19011e000c03a82391c2e082c03c802907ee0094282457f8052300c77983f71b62084c20a933b1c2d1056001823900e9023e59e81cf07a6106203ac0030052)) (q (ReplayFast.packedGroup 6 0xdd43d583390ffa210c19f87e1062e19e416189d70692131c3898fcb16e634fc8e3883886eb05b40b783750ffa0454550437590863f6c7e8433f82d605bc19f80f505b1066e0b4816f03350d4e00692d71029066e0cd9224860318fc0a7427d84fa01f2161c2db1fa108a64148802833705a40b785aa803b05b40b49207217e01f200cc229202a01f2006c2c3001a0d5c1af827f02da05ac00c86f304b90066161800d06be09fc03e816d02d22ee2006c00d04fe01f40b681691761003600782c304fe01f429b853302d2007400680190a4e05bc1a9819b06021fa414385dd0202171c74c8ec1053e370a180c2c306ba05ac0b78cfc858709fc03e816d02de0c0429981690a4e0dd4161837706f23f5c6c482091f1646aa1bac27f00fa05b40b48caf02da05a413f807d202a149c29986ab0bb90c0613f807d0a6605b40b4852706ea40542ee86ab06010dd61ac830184fe01f40b6816902de36c47458e17053e08046b142c386ea05b40b7830104fe01f40b4816b05061eec0b98da31ab20b0c16887d086eb05b40b7830104fe01f40b48dfb1b120dd40b982830f750de61bb816d02de0c040b482e519790dde0b6816902de37ec6b4829f1c010dd60b4816f1e3d0da60758785020d057660e807c806f003c0b690a2803f0c3c03e401b84fe01f400d835f06ba397a00dc27f00fa057441b401584a208b2007c525001e0dd457785351be1003e96b85250a6a0dd457780370cd245ec00f8299001e00543f187eb0fbe1dc433190650cf2350469492770fa60c3c7c44015a5ae149429a837515de00dc33486a9001e007c00d801506d21ea43d187ad232613cc33182db06e6354435087b086d314d429c852506d2206c7ed916f0fdd0da696b837515de00dc215837705b60da4422883d069e211c82b8fd52296207c4168d5523390da6292853506ea2bbc29c8fdb06d245bc3fd436985b63f1406f84f30cc61f1201bc15302b600da0aec36117a900de8bd815d06ea2bbc01b85250a6a19a400f8299001e14e400d80151f8a03e4337832b0d423eb47d884810e0617ea12bd1af00f900de292853506ea2bbc334842b22f6007c14c83790a6213fc6df841708e2177401b8127044a0caa01bc3b90a6214940ae84ff1b7e10ac1bc8375082e11c42ee844507ee14d4577866922f6007c14c853906d20c5445c82571f8a00dc06f80f90482093409b8d0918f6042c3b182db17d63a7c75380310bc91d8e007801f003600543f1879d214e1f7a1b4c42b1f8a181407c92270d3d08b6673822d00f90b766ba8d830552318a12bc8170f461f5c4098afd0fdd08be68190791a25053e117910900fb0da416e815b029e01f427e80d921321a94758414f8ec60da416e814f0f9a0c340ad825720ca033408188c91e061a947e7476386d20b743e6815b04ae26e445f931300f90da60a7834320c2095c3cb807d0f9a1dc433b9065019a053c1a1831309d61d8c1b482571f721f2442c436984ae1e5c03e814f06860c4c790874f0e36216c1a882e109320da242dd1c1029e0d0c24c83128f2f0d0c0a78313066e19fc08a8aef06ea1edc3bf93331fc91d8e12b82db0ec612ac25e807d0f6e197c06c8343029e095c3e6831309de04543e2879702a644723e2c31b26091e5e3db8aef0abe1e5c3e2476385b6095c984876300fa3c847ef874f062a1c6c813835110b6403451e476384ae053c16d834315de1edc2af865f0f9a0c4c92f8763022a1d3c33b871b06960c5499987c58cca45ba286c317051a0d2c38887190e0e1ee43e2850c8f33049435a432d819a251a0a7d047029d0c8e16d834e829f0cb41918257029e216416d879910b6217c03e84eb201a0dcc4334799865a053c191885905b6095c18b828d141a219c3508eaa829f0cb419182570f32217c03e84bd029e4c24483414f84ae0c8c196879910be01f479087451f9612f4275867f0fb2053c27f87cd0cc64c24343890d1216452c939414f84ae0c8c196879910be01f40a78f3290bf13f406c8f3301b21edc27e9099120e3d8416d92248f33095c3cc807d0f6e1f34406c65f02bf13bc0af47998632095c27584bd101a21944608101152a4702196c2dd0d4a0cb2191c79905ba0c8c1938fb50d4a1a6492983668f3321a403e87cd1f7e095c277836923820b841a883730e321ee426193170f024b04222879915b2217c933891b24ba24f242fc919126248f23ccc7970f322184905885e90d323ec12b8f210e9e1c6c1a88fbf23811f263ec87c890cb13ac98f414f819a23bc3b540ef81de327c0a74257a5ae095a3e4c6031219095e823886510d2244412b891f0f920b7418c810d067a3efc8e09191012202544a18c070c0a1a7c2708fa3087e3144721486984ae247c3e482dd10c70c643e5c0e505b63e9a3e4c15b0f92056443247c984ae247c43180cd01b201f43e687c90f9619e4279866311aa24cc386886912211c36086870c90c7247c45f8103122223241468f030d4a3f3c65642578646095c16e84c910ca4034301894f128609e45c042578992219416e83150636244433f923d01da126430192a905ae0da48e0894304ae0b84617436586ca0a0c62c47c789de41f23e2c4c7098a0baa03ec07d25ae252203ec07d208e218a03ec7c505ba1a943e3890f255e179c214807d12811f1e3e282dd0646247414682bb0d4a) (ReplayFast.packedGroup 6 0x13fc08f40f1875e168a02dc00f09fa4a242428355001a3e6c8ff87b302be0c3c02d8f610ea2404c0788691117a3e4469d405b86aa13f4944815f00b615cc89f415f99fe177202dc00f1f36103c89588271f2e1ecc1aa92d723fe199432f84fd090a00341878223043a3f3485487bb075612e43e4857500b640c47a090e51af604c434887b10f96064c0af47cba53e273c4f0845113d9057e3ed810104ea235c469815f10951f2625c866b0af21a3c6bd857382461dd21d5c00f090a00347a88f910ae60eac7a08d7b0d2209723ddc48501da3e4416a47b398ea19947ab84fd001a2ba41878f610ea203c4339913f001e12147ff8fcc8f63003c25d8991028e3cf201ac7b10f660aac01a47b39a660ac467547758f661dd472d47b398aa315c14f8c4e8f63343462e47ad8ab23eba3d4cd851c820a7c717470b8e16297c54482a714f91c2e3858a5d14c51c2e14f82ad1505125e6cd849725dd17066dd82ad1e1d13ee6348c78862731ec189861e86ab1a941aa436d86da2fc41538bda86db0a7c1568be686ab003c27d827f1ede07ec03e800d06aa410c97785b10b6616dc2e08bb086ab0c3438584fb06aa0db409385ae86ab07ec13f84ff0e1613ec7b7807d06aa2ec417c87ad02611c2e27d827f03f61bc42ae85dd0b6616d413f807d0e1613fc27381230faa347a385c02714f6080c52444fb84fe13ec14190fa89f709fc7b784fb25de0d7c6d085af061a484227dc27f03f613ec3d491ef0a0617747a285b70e151ea60fd84fb04fe1ea457447ada42236823d4d04d05f21c2e1af835d04ce09fc03e8b9919ee081c60d46b19ed242a44a6829f05420b62189c2af05520c4a30fcdeb0f4d14ce2998e05053e37fa299c2ad054e37e2292c00f1832372a224c00f0a5e003497791b70f390b66630820316d10b0e00790c30bba14cc2d8908e83f7056c16181fb19c609fc03e82d9061a112429b828d0a4a1ac40fd82c30c3e056c902836d062a1ea40f282e706521c2c49183788f5309fc03e8d6f0f5208141058e5c83f70b6413f807d02b607ec002437996ae0de20fdc00f061a056c292800d04fe1fdc3d887ad0a4207ec7c4800b1cf51eb6292827f061a07f40048f890aae1ec403e82d90fee3a241ab8f550a6e0b0c30f8f4525ae436c3d647b184fe01f416c8525061a1fdc74483571eaa14dc161861f02b63d1496b92f30f5a01c48c247ad836612047128211180a2fb415e8be08f572e2468842c38a4a1eac186827f05851eae0ad827f00fa001416c47a38f461ea41508b9b18f11ea663e8bba8f47435c102820b05422f2a30fc15b0a4a0b64186827f217642e47a28561001209fc03e879d0c3d0b660ad92051a9e0c3413f85251e8a481403e835f05b2158485d90b90d7200243ce81fd0f4335bc3d082a10ec51e762978f9b0cd11bce379879d1cf20aa475f42d982b6481469882d902b648143d182af18b51e8e0ad8d4c8f3b1bcc15782a11d2d0b661af830d0a4a481413f807d21a61e7416c87a1054639a460882031c351e867148be5040637f216cc52504fe3c6c18690d306ae0d7c90292d7010e07f404087a104c6473c50c8c8703362d1416c80a91c491e8696b86050d1e11f40cd8a9717291e760ad92051a6117ee2fd8cde8f3709fc03e820b0422326c6fb479785422f923b1d0d719091bce66e8ca9054632da354c55725e63e2466f85a90bf70a8474c45399b1e38a41068be48a6f04042e485c712fd14d67cd8af9252914c686c919a86ef0ddc1098e69041a0dda292d205003511c66b88dc104162eba224d1b31362171c4d9442b98e208448cd4379916a172445243779822083c5eb43759c6e34145e28cbb17e20a9c5d043539b1a36e41518d98862739bc70f42d984fe01f4902830d18922d84108821318663094161c2830fed066e161819b089a115c50d42c388b211942368a0e833728942318a1081c732ac8648d82801b00340cd80e310320b0c16c83770fd90b6616c84ef0e1a34fc3d087911f721ce406680d9128e204216cc65f0cc61edc408419b85b20de41a9819a85b30de4066837505860b64189867925ea036404987dc8627024c3e842d983360de40068313019a0dd416c82c30a6e149c21580d908e219a43fc87f5207a406c3f8442b85b6033433c831725ea3f7406c8471026508ae115807c86f30b640b4816f0d4231d21bac2d905860dd440283790a4a1ecc298842b1d920b6c072930906963c9c2608719098e20743dc92670a1e19fc415914b089220d2298c11502da05bc18a8df28a4b0de46a5842a86f3066c1ba880506a70c3c03e82d90a6e149c09380d90cd205b40b4907118a618f41a9437583360034171831305b20b0c1ba87b309f211c441583791fb911c60b681690bae0a04115442b8a6e05a4293816f0cd20caa0cdc53702d2149c0b7819b01b219a463343b99ce601f219fc4ef0f1209bc25588c085b30ee416184ef05b20ddc400833f06e50ee616c880506ef04541bb437985b63b221bbc16d02de2a8216cd047058605a40b782d906ea1f1c0af865f05460ab4738832b024e33a21bac3190f963b2216cc16b02de0dd418a83170f3603b416c437585861ecc277931f0f5d0d4e0b4816f19ee34ac1538d50867f024c16d87d08673285496f42c3a5ae0d4c1ba87ab058609e4351883e85874b5c0b7816d06a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11643bd475f8ebe13848a549078502003410e92b70fdd24063ce81fc91f7021c20e45958bf21652477c0d90649032e065802091d71ec469b47dd8cbe1f7246ad09725da028c5e948c18aba055245ec5610cd6078401d8326917315743b446199bea39a41058bd68c2b185448a86170c3122d62bc853a916338d471c862b161122b65f48b7f05523052451c1f30111220e6b68ba9040635f2434cfbd2509219e0878fe682733c843319234813706bc6e6409799f6025c04d87b3027107fe0ff8e888a0b07fc28246a983fe1aa23b4c1ff0ed114960ff905a858707fc16143ab83fe0eaa03ec52500f90fc61f8807c8aff15fc03e441b883601f2430d03900f9217e742807c90b73a3c03e427f84fe01f242ccb2d00f921560ff90c2909307fc599484783fe4592422c1ff1275210e0ff8f6e87fb07fc1fe483fa30201f23fbc7f700f920f60ff913c907307fc6c548379cfe01f241ac1ff25e519d60ff8674802f07fc00b408583fe0212416c1ff109115060ff8540905707fc533482983fe23aa413c1ff241112860ff84a0903f07fc6a247ef8fde01f22f7c1ff0bdd206e0ff9292903307fc7c047af83fe2ad23c0c1ff1a291dd60ff8f708e4f07fc67f46bb83fe2c9a35cc1ff264d05e60ff81788bc707fc7d145e183fe31b22eec1ff217117660ff90428baf4c2c03e45d5a47e01f22e8c1ff2425173e0ff91a88a6b07fc8b3451183fe458a24ed15100f90f960ff90fa86cb07fc85d435983fe3d9a043c1ff010d0d5e0ff86b8869307fc7ca43298ba201f2112c22500f90886110807c82ef05dc03e432783fe3e22111c22300f9087e10f807c843b087403e421b843601f210cc21900f9085610a807c842f085c03e41f583ea01f20f9c1f300f9059e0ff816682ff07fc0bf42ed8b9e01f2140c28100f90b162eb807c856b07fc2f141fd83fe07f2118c23100f9089e2ec807c8343175403e4159844e01f20aac1ff0bb903be0d080ef02020c9c1768b8e81df28c40d0827f02b203bc458815b225e036451584f30cc61c344e181151fce286c49d82b481df05640d0827f00fa20fc0878155065203bc39391fd1fce00fc50d85e11276342c0468bac82b328c40d0830d1386056416242b5834209fc1fb85e10d4a3bca0d0c2b50202068403e91af138628c482382c59fb622c215ac1a100fa0ad4162904711610c9627e833d093a3dcc2af866510010b1619e8a310cf227b418c810d1f7e3e94480828b05c20bac3848713066a0d2215ad1af13850a2691c807c834307fc0d089ed01da3efc4808289103d068615a81a1116227b48138cfb000a09041368e50856b2a740d084c9116106860d08a25020203944f682b50c06270a15ac26d1319068608080e513da0c6c136809502863d6468c401b865e3af2007c00f25ae27b400289f109de003400d82b50202036c4f484bd0cc641bc0d040db81da041445f848509fa1edc06d85350f0a199c02e857525461ec46bc42b589de3f6c0d0c99d0cfe1f6430189e28037033406c906513d1003e007815b020603ac0ad8109025e00340fd835509fe04c427189ad0ae9003e13f80d9001e0d5c1ac8321064a068413f8dd100363dbc977401b84fe1cac03e400f82b609fc007836503420d5400d400f81a2035c0ad830d022a47f409a815b061a003426984d721d2003c0fb92cb03721f8a0d0c41f0d75001682380050d4a2242002c00502a622d496b81531162068440c82b5058a038442a42c5a5ae22c415a8fbf07ca040215ac4ef0e261c647e587b91a7e3c848e441a1a5ae22c430191af115201f43c0874f0e3646ec170881b10a9001696b90470f5e22c445a882b020220a40d0905f02060424073806d00e2008444d84c108d244843a1874f0e621c6c1f28883260e180c8d781f70bce22a403e80052316132c28841a1a08e215496b88b5105620a445887af034222b427e87b7140e1f843329307052e1dd20d0c8b502020b7c33184bd104e220c995831716e61e1c3c687930e0a1c0438d82c5056a06841a448278c0604548d788a900fa09a47fc90f5104d20a696b88b1019a0364414482ba5ae22c4277833d1f7e22fc7d28855019a036414582e1127e22b2414d0651159209e80f88a2903f0b840b9826d03fe35dc9498d070209206e16d8b669033054c441481796ee2dac54f8c1f16f11d0668d91950e82080c63f848f1c15204e01a87510ee914ce2998d651ae20a8c6b3481186c22e1a307c78305ad003e007860e81e7003c079441b801e106a402c00f14e1200e00791e09003003c70c413d801e04f23fec00f1ae5105600784148e7b003c39e4591801e16423b0c00f0ec11fee007908e8ff3003c81f411b801e046a3fbc00f1f991fd60078ff08fdf003c6e547eb801e2e323f4c00f15ad165600785948fc7003c9a447e1801e3f923efc00f251d19b6007866c8fbb003c7fd45bb801e16ea176c00f05d91f6e0078af28faf003c54c45fd801e17f23eac00f1e391f4e00790728fa3003c8db4783801e1e0a2dcc00f0b711f360078efc823b003c08e459b801e166a3e4c00f1fb11eee00790248f67003c7e447b1801e22f2312c00f1ef115d60078f408ae7003c7a44119801e046229dc00f0a75008600780208757149c93e4107896e041a1bbcaa303462a92187c377220d07c60f8807c82bf18946d3411f801e) (ReplayFast.packedGroup 6 0xb14077846b012e113c9598898812f003427f8096813f11341f3809f0b8611b422b814b058a277c233813924ce28820a5c45708d2089411185c313e6007c50989ab0cf24b843c990c10e36038447a409f8236111422f809f087e110427184b902a6052a22fc3e704ea046c22f849b256624da22fc44d07ce09d408d84450b86003416288a516ca04e479a83a1026642ac7a880e710051136231827f25ae1194077845f089a1d7c351837888bf0f9c13a92d708c6117c226889912fa27ea1f3d2d704fe12941f384630be90f9e252827f25ae046c1f38463089a1d7c4f044a584fe4b5c08d83e7058a11142e1800d13ba27642778c2b08ae275479a87bf2006027404c83e11112007c09c899502664b243ef84a51e590f9e20f83e7096212ac959846d13b512ae2558da8896303bc4ec92b30955126e23684691135107e231846501dd046e00686050bf2046c349868f083e1c0c89384b10935132e96b885304ea23a2258c46d04fe409c22744ab88da11644f0449b8912170c27f84ab0cca231c3cc849a89574b5c077846710424b5c09c80ee88cf115c514441fa5ae089c0cd411ba24617e4302800d25ae09fc5b18fbb0236107c23384ab133a3eac4f844aba5ae328422a89e5132e3f6c4b34467911e222c22a8890883f09fc30285f9001a046c96b8275083e1146236844f88b20de220fc0ef08ae22a21ddd2d70f9609d41dd80ef1136113c45443bba5ae0eec1bc845111310eee2338455112d0de696b88a704ea27821a1d2d7114209d44ec401785e6005a19ad19704ea0de2164c00d0b2909d61a182c9066a09d40868319001a16545958100868709d4171834308522a7407683350632003496b8d271f7e0cf47d28ad505ae29643678705032a45e400580d1052204ac03983cb064a200420d83a1083e2c4c0cd907d19960aac6d943478f5634c219ac2c925ae0cd4006834704ea246407782790f6e262418c898f0996498a1a3c65f066a0b2400692d7068e1654077898f066a09d418c82c925ae09e44c6870f23850d1e96b84b101de0eec335833504ea043418c82c9001a09e425590810fae44c434b83470c0a4912258c3bb0cd6154c006858b11d512ae19a83bb11ce19ac2a9827505c63d84006850b0f5231d43c2859122a90eee32f833504ea043418c82c925ae2424077871700c209e44c791c324c2464436c834d09e613d44c1809101be12ac2588715131225ec30291e5259e1ca45778973088a0eea38bc9090cbe4b5c077833504ea043418c82c904f2263c8e186d90e1f13cc06f898b13110cd619e83348d9f29643a886cf053510a6076890c866b349c07682d7031e3e941458275021a0c641a192d7066a0d34388870705d619dc33c92a912060b8471941b99f6606e213ac42904ea1c5c133801f01da0b4c3878127020a1be4358894d05de0d145d2471784ea150421442d5a5e20b52387cff518a61be601d86d3883e0c9a2a0c0ed06660b5c3e7923d1fde19fc169801f255245cc301841f0da607a42cb86710a822ee2369ca7514aa296c09382ab1309132e96b865f0cc61edc4c4442984ea180c16492d70852260c13a898f003e403498380ef0bce1dea214c275059219fc2149303020110a621482750cfe007c164800d0b8e0cfc09c83150d3e179c243860313021f843db442984ea0b242148603130d10a62148bd1256109d616484cb12c2132c13a800d1f7e349c19e88e51f4a271c17087050672049c25e80db1381132e36982750592132c7df87b70cbe13bc0068a950fc2040498f90af062a1d14937869e899709d436984ef05923efc4ad8a950ee23c8408084cf099619dc3a1846d263e1be418a870e8da71b4c13a84ef0592003496b88cb01da349c471827908da42bc19e874f1f4a1b44382812b024e048c06d87e711be024404a877111ba19dc302926523a11b4e170827509de0b2407083730e321ee479086d312b6349c4df46d389de1c4c7e5800d0f6e036432f8689099e19dc369831501b6243c08044cd91ca419446f4275a5ae271426692d701de0b244ae80ed001a3efc19e8fa50e0a049c13a83250cc626f2382ca5901da3fd445f818724221b3e3388523122509d616492d712ba0cf47d28a591f7e238413a80ed001a04ac093812324b20c9408287130e2e26f40308fcb0d9e13cc8da8b050d1226bc99189b6899b4b5c1648d2712b912a67ce855b05690b2648d8863122a133400f82db01ca0c6c00693091fbe3c9c1a584a90982131c388870505920a2c48e87891381247618d80e51e4e131c1a587190f72143c3db865f0f8a26a493384631365246e4318915099a007c16d80e506363f7c79384c712361f1432f891d0f6e26fa48ec3231229246e98f89c6922b0b6c072831b1f4e245248cc5f90cd92456266801f05b6039418d92d7138a3c9c26387c50fbb197c3318c22899b0d0c54e900d09991e263ee87c4899b0d0c26682db04da0c6c99087111fda131c98f9315153a039418d860314523f7c3e291c7144113361a184cd153a039418d92d70f12403407745e39ed2038c15482a718c5133696b891501de09bc1a185e3153a045418d93211fda1c4438984c7099a3d6456d872d08064a445138a1d0122181499f4915868624462f19302921f1a8434c490da2d23fd2485c55f2636142c7d948ef81da0034477477ba13a)) (q (ReplayFast.packedGroup 6 0x177c0f0824b0531112688792ff260214cc02b836508920fdc2ca444982f2167c30382f90a66067c5c283650892333c3158cd6889305e42cf860705f2443c97f865701521584285819f170a0d94224862b16ee080c0a58c8088930be488792ff0cae02a42b0850b06ca052c2f24409833e32a465184a50a4a181c2cf83f70c56329a17cd10f25fe14bc980853300ae05e45c2836505420be420484490bb2162a2efc66b0d5111261b28179170a14cc887930125fe015c15082f9081211242cac5250b1702bc2c5444982f2015c2cf8b85221e4c0415082f9033e17d2204c19f1c52388c25285250c0e167c1fb862b1c4d0be688793010bba00ec58380a90ac2142c29985dd00764c0497f8b1f1552195c1018b0102970be422484e68153015c0bc819f0bba00ec0118b8506ca158426a814b0f5e02a425285250b3e0fdc20481e10b2a0a842fa8ad1160e2c7458c8aa90bbe080c590824b160117d615083f70c0e17d4713862b1c4517d630383f7015e2f8c3158bde8b2b05e42ee803b06ca2e1405484a50b3e078426a87af0a4a10241fb8607033e1654327824b0b8217942f9862b1902080c5bb45f3958e080c54f45e59906080c5bc45c199262b243158c8e8b2b2e142ee803b02f202a426a87af0a4a10241b284a50b3e07842b0814b09c613843558a9d0b820c2c12985948b8309242cac59116de32440588ac88b2312ac84b8046815313542b08365170a052c29980570bba00ec0bc87a10bf622f412485910542325456980a9182d164658f8e29015230da2c5c79716f514ce29980570bba00ec004817906ca2abc1a3859503c216442c5459584964c1c1a3c347153914ce2e1805706ca15843d183650cb22e1429945918cd61e6c5f482a116fd162e2ee8179007607842e18b8525ae0d9408481530256167c2d092d5066915de29f86c28a673e6c97f44b1991e31dc35f8c9288cf2f241028c1280af12c4233836100ad0d1e2ee8009170a0d942b0830d1201015e02b83468963015c6b784670ac22a74178817902d21ff445e446780ae1b32064ca4320522a1a02bc0c902f2067c2ee803b00122e141b28d9b094a181c22487af08ce195c292863b0c6a0fdc7f98105116203a402b8b5a88932e142ee8009000e158422444aba12e2992252d09f08bf210c28192ee889313fc22482b481932e1426c84e30192117c17c87af0a4a210c20b863b1a2d119e494817888bf048c1a3444f885a0fd214bc36d052d1136633832b024e113c226844f18ce0cac0938cf4889f319c1958127055a0a7c694444d854633a21a9cc6b19610bd694586c702090b765a490b126950a966ca8d3485330a641528e3b1c520a8464a42a5854a0b741508c970c12324a16ece390c1238f2152ce2b0c12389a14cc2990c1a185c66c8e9305423aea14cceb905320a8466b861119b50a6674886111d2903d607a88c8852f2e7c1518bae844b1ec434f40ad815a029c55342238156235210ed2ed016a298204fc2dd013e32241538c98813f0a946e240839a663aa4690407d81ae1ecc3c287e280b7016c03e809f044a007c093821d1a4a061c041421d80fa016c0928127043a366c14b421d8ce2016c03e8125024e08746cd8223052f08a433d911f25dd088e04f805b024e007c10e81870899087603e801f00b6089c1fb809f043a0894111800d010614cc71b91570cba1fdc227829706a60db401785e51d660a7c74642978e16049411486911b41020e09281272422196c52c82291a8e34bc1568cee80b701f41948227013e0894041805b0cd60cac165801f14b20a6433d8691100a0a5a02dc07d044e0b1404f8225003e19c46cd805b25de3ebc32b912b053308a408881231025098632e87f6845310447a7411ba2563d84165408380fa089c1128083081e104408d814b0b5d078e17a90cc829719644da411b88121044207811b1b3626d432b84e70246317a041c09f044a335203ec14b0452068400681e301063ebc32c807d0fde17cc31a8261030e3d8427e819723ba4b12130c2290296020c00681a10cb217cc3f78faf05de20fc48385770532031c7a84083829608a404f822504c218ec31382cb018a020c14d8f1705de241a041c1e3043a088c11482610c4e089404f863b0596052c00f808285970b2c6378db9055e3662165c2cb19a60ab465a42cb85560ac475a4083a2ba0034062803901060082130c1e3029608a404f821d044a088c00685af08be031401c862922ba008400f92110107196c24485f1172a020c13082cb04bd078e0a58229013e08940f186370c6a01f422fc5c11d6d01f6006865900f9078e0a5822903420894111800d03c619cc31386711b363ebc32c87ef08be061c7b087511f36065c00591dd2065117e114800d0fde052c177883f120e066414c80c72441052e114814b0c7618dc339444d844a3492114c229089a052e04f822502963492114c22504464b5c11490c1090108a622f8223043a08a412f826123ee4b5c19e91df09b62862114cf29089a0894114832b00b64bba114c00d25ae034406b880308f9046e1148d9302363a6a22fc60525ae11f2227c56d0ae20972226c00d089a3ca48fb833d027a47342a88670889b007c794829687cf39dc6cc82a71d69052e093912a82370ac4656409f84fe113404f811b208e0d0a08dc09f07ce09d408d92d704fe) (ReplayFast.packedGroup 6 0x122411f8245025600342a292e51fe610641dd83891636008425d8051233d124e6db84a10426124a203c35d080e0d7c7df92ea823f15141ae812b153a0454093800d25ae19c435c8cc70efe06d42b685930aaa17f42ff855506560454006853b023e1f542448293080e33441dd83891e9603ac010459386be3d1c96a4545a13e0cd41ae812b153a045496b835f0c063efc97593070472066c23e83f51b6e002436945339c3614cc6428127172514ce1578e0284132f1c1048c1089432ea4605820917850f9624083e4884b136c2858d9b25a10fee34b82590d310f960d98d48804f009c5a88201040628ea1afc1790e6d0be670a8207180100660b4816d00310a160e4915a850313fc49741c59e7614ca0dbc80323d200820bec35f05f105e614282810a8a0f940bc82390a8a05a40db85610cd905e60bc8281038a365a0bcc285050215140e285930c8e1b8c1ac84190c0e059c0bc8d1d19ca206c250852302fa002c73e83fb053610922c9c1c50a911636401901c8a930cdc9004545850207142a2863d0a9218fc60187551dc9152611b91148a8b071414086a1086905f67788ed9180205f470a450182d6457c3ea43fb87f602c459843fb81620fec59d8acf091e04ca27dc237029d06de142828102ce13ec0e2814f050a0a040b384fb038a08e411b82330a96181c21a86470c86146c2a280a7176a2ffc0db8bfc89f718e431e8672892f3a641548cde850f0a2c7d241c585020a1c48841b18362071457044939ada082c5d4444d8472053a20dc5ab24490d6e0eb86728693239c339431f86323e9a04dcb0b013638c2189c4df0f0a15d214bc0ed09d612f479087450b124a146e9849280570a5c242802b0ac6140214bc67100560f3c242907f02d212242698b8502f6164c20d402b863e0c4c14b803b0056177454880c98192125c2268a39055e291a015c313075e122424584d309f600ac02d8219004e175414d8349072e0d6c292c54907fe17aa27dc4d309be0c4c09b4297896a0f6c14b85a11031125e0648a51055e2a6a226c5c30422032452682af14f10e5e51c8a47055229021adca5115360aa454043499526293c1548a7e852f05a425a83db07b2155c26984df062604dc02d821906924b5c14b848908fa163c3e4871c869318b42c6871c862712d401f831311ce01c43638670863f137c269831f06924c347924349863e00fc25a83db03a6410218fc4df096a134c18f83db0d72087c09b431f89be134c986813686270f6c2d09040852f0a5c26d84b509a6107454883e50076416215ac027148a080c53b429782d2136c269841d00b6086c194822109be122425a885f0b363caa10ec27f213e0a1c10e8297061a09fc2db82b51072157440381fb0656049c3534297843a16dc13f8525213e0ad42ae8559231a177c163421d86260a5c2fa8159043a09fc1b29227063e2efc6fd844d05423802189c2970bea056410e827f06ca489c18f831317ba2dd41508bea863f09fc1ab831f06910c4e14b827f0bea056410e8365025e489c1018e5106b6348c1ab8d08843b09fc2fa8297043a17d414b827f1a3605643c0907f0e8204cc0468beb055e2dd214bc5f504fe0c3429282970aba413402b832700160a6c182c31318f6187c18282031c5a0db61508e3e860b0c4c1b68bf0852f09fc2fa830501c60a5c1cb8497056213ea24bc27f0c1e31821cbc5f504fe049c629430584fe14941828397024a125a14bc27f052e080c3068525061a17d407185e31ed2484414d8c6300160abc42445e38bea09fc14b82030516178c0938d0e852f183413f8525061a28ec30b812d024a48447ce8305052d185e2fa8b9d04fe0e5c5b48cab0c1f0abc4a6460d84fe149418685f5040e08043068397130a0ac45eb460d947e04b409292111f3a3da418282a717ad0e5e13f852525de13f42ac830d03f617d44da86b10d5a0a6c0058396889b31fc1018c8c86db0c4c3d382a117cd0a5e14b836d1741020e22680828bf7383445d8e468beb09fc143909e8b2b05fc2ca81588bbf4c7463345958b2a1aac1aa459582fe09fc4088018896f35843d943638752027421e435f81ae04ba0bfc28306c60d7c13f84b702fe12dc1b1835f0b2a12dc143827f0bbe17ce2db81548bbf0d8c1af86cb04fd12de2ef84b68bcb3a940d88dde8bbf0a0c1b1835f04fe206c09745c1807e04ba25bc36306be44b413f40ad896e12d424580ac8b4b24e45ae417f82fe04ba2cac5591fc50be627f82f882ff157401f817e86030c040ac45918b6e157415a458b8cce1eda06dc0d901b514ce27692e285a30b44307433583f60cd2255c5210f391296235905281ef16940ac401b81ee006a224c16d16c50fc6393805a83ff07fc10c409981320fc2204cbb904550d1e2ec805a860b1aec02d4159a17e0562147c32f251a15cc1828683051e14ea17cc57502690af616d86fc84631cac118421d845a174485f40ad80be008201bc04f006d011e10e80470b2202b455d4223843a2bac05684ab15750876111821c8533344c6768b8a8297154415a40a9904e086a02bc3650ac217740bc8b85007614cc28580a9221e4bfc32b82f90532015c569814b0be50a660cf8c95094a1494303859f07ee170202bc36502f22e14299910f26024bfc17c84090a5e015c2ee803b089217643d0834705e233347aa82bd0202))) (q (q (ReplayFast.packedGroup 6 0x45a063c0c7024e154c2ab80350105031e2a98557006a0caa04fc035013e1ae402b883501c60c140fd82110de618d4378409f818e00d4006809f0aa218d44218855153a427c335870b01e7045427f87f8813f03cc01a8c9d0cd6027c15185ec81e7031c07a8a9d0cfe0bc401340c7806a09fc0bf811f018e047c0bf836104fe00d402b88350de6038c10880f31a2103d601a80c78cd60dd201ac66b006a09fc186817f023e031c0ff808714b20c3c07a92110cb62e5207ac2a9101e0abc2158c62818f00d408f817f06c23fa413f409f88e2082410382131c3500d6350809f003e00d406380c50be210a407681d70d9d031e04f801f00b61a840a88102806b027c00f8a590cd603d40638fff036a04c40c18035018a0c0c8024183801a155c3d89004826306d404f801f0d4219ac96b81e30be200d4473876f0262168427f8182836b027c00f805b0d420542063c0c704d20c0c34f4151824e296433581b511ce05420dac429119204120a8c12702563dcc96b912501fa0f3496a8481054103d604f801f14b2016c2b6869301ea054409384090496181490f8295119224b41e6810482a3027c349868f01ea054433580348207040c07688c882a3007c52c805b0be204b420482a704a2092c168803912a103d604f801f11ce03d421485f081eb027c347869300b6007c350866b1ee605340a880f509fe4a9420e40f591ce1a8404f801f00b61a4c347866b1ee605340a892d701ea060e24081b315b903d6473809f003e016c349868f0cd63dcc0a680f503fe296496b85a10ede0604003800903060f241678f7d04b5060e1ec83a10142088a0a8c8e714b204ac0918cc909ce054421b81b50302060c004844f052506d60ff917482a3048c0958a5925ae3fcc20c847f14b216841e480ed0edd0536107817a81eb296408780f5097605340a8812b087246241e48f4b0831027e54e82f305de1dfc0da82b1013e1022158ca9d05de0bcc3508a9d0efe06d435c801720e10aa61588530813f20d404f42a79ea608aa150c1b305950a4e20c83d90742433a134c2cd1191083e2d08f84840b3ab465982a91ce9080610f88e701c608041028acd015e322a102c0e3043e239c0798205054602bc5654205815e1ed2100c0e3043e239c10080f3055e0a840578b228403038c10f88e704021ed40578e3e8403087c47382a91c3e02bc58a41fb81e63672071c0e30f4d047e31a8354822f4b5c24081b307cd03263f982af05463292019c2671d9a03242338c0300ae305401983270a4624d45f482a317e50326133821104063bcc70e80571e2a032401f85a9092d03261088ef304ce015c78a82031c3a0c9c29189351d320a8c7604033807e16a4456402784721a7a00dc00d0042006c5a44017823e009c01980c9002e049c08b9129101e363c10882a12335045e106820f17de0a7c29c40178066009c08f801703f5032608f80270066032408b81fb953a0bcc5dc4117819200cc013811f002f0d845dc830d002e20e422440c98066047c09390a88067009c08f80c903f600cc08b40f381e60abc1508e2c81e732641518c8880672e1402b812701e635bc0198619055e435c63c4117823e009c064811706c2119c5ec4117819207ec5c2802701e5038e08b80e317cd045e15782a917b503ce186812b11f5032608f8057004e2a7408a81270256027c17882f305f603241cb877f09ce0bcc5c28057001a07dc0799157049618141fa83f70832155c5c28117102e08041548be2822f2e1496b81171a39080640b8def05522f7c5d986bf155103ce5f38b7d01c70a845f840c9953a047c013812700ae027c17980e304220324716836d1931032608f8a9d024e009c04f82f10192092c3bf40c9823e2a74093812b004e015c5c284a3013e038c10882f305e24b5c07988191eaa03244228505232e14dc16d8b4681932a7408f8027024e015c0958b85013e206406482fb022a4b5c20c8ff308f503ce54e811f004e049c02b812b170a027c08a82fb01c608440fb82f3001a4b5c1008d1d00760324079833508323fcc08bd0db08fd03ce08b80f28403080415484b1159108067118dc9160e1afc71340e3953a047c013812700ae027c17986f2813f015c07186190402027c3b182af1c75027e02b80e30c32082c04f8c788403015c0718619013e2dba071c0570066038c86b8205013e3042071c057006637d45b6809f855e35ba019c203042214ca013c11f06aa009c09386f11172015c1828a9d05de1dfa013d09f07ee047c54e8115024e04ac149830b01c6009c40f883d0a7a156c8f7809f05ee08a401982010c1e318a100c2b1130900ce0938033041a08041588b6c8067049c019811f110602cc5b48ba71756123c1d8837f0c361c944f4875d04d2161a04fc0e3013e3da415382a905b10c2e54e8127022a04ac14982f306550a4e84f84250ab220f208fc35d0526047c1f88346823f0a4c0a985c3023d0a4e1ae8a9d260e04ac149830b0f5e1ae4338430b8526091411c824306ba2a7408a800d0c0a2a84381833106ba4b5c0958a9d022a049c2a2830b083211fc1af859921b50c2e1ae8407070e0eec24942938472090c1ae812b153a045400692d70a4614ac297868106161964149835f0faa10b47a3847e85270a4c5c2841902a61512149c15304720d742498a9d04860454340830b0526) (ReplayFast.packedGroup 6 0xd6a081c05b023e417c006806d0aea040c8d088370041040e00f805b023e417c006806d0aea01c401a8b4f02060a6c095867321f208ac5fa892d0f9a16f46bc411f801a00d4093812d01ae036425b8a730cde24a48408399006a4b5c3ff8347122e0f9208bc5510b7103d67258ee70c223bba070c17f04fe00d4117803504fe05fc0708299043a13fc09a90eb022602a2070cd3d1a2608445c5408581c2021410e803502b63f9a042c27f0b2a139426f84d905fa0212071c67f0bc103860bf8231006b1a9401a40c9896a122445a40c795da06f40d8409f8d6a12a2041cc0b18121824606405789aa13fc50c403580ae09d401a92d70192411c3508005010622cc25e827525ae22cc06383388107123413a8663013e038427f80e30f224bdc041805b01da19c4214890b084a03d420c83cb22f1038e3dc873921364a14228849b06f61b5a041c4bd04ea4bdc5b9801f010621aa070c66304ea3c843a28fcb25ee2dcc8da801f10f9027e2798663013e123413a92d701c61e443c787930e721de438d80e1113212fc278849106860dec07ac4ff25ae19c43ff834725a9038613a92d701ea038443940f584ea4b5c13c9321062a0c5c440801f0efe180c2f384510d19038686280e0813f123413a92d7019a0494068809f0cc613cc83280e30f221e343c987390e02125444c871b04f203d444082bd10e619c43a888c281eb09d496b801f022e21cc076867108521ffc1a380f4822f0b6c99082b9056e0c540b8817305161dfc4298df304963d32071d2d725ee2dcc00f8880813f09d496b809f1165038607084ca8193411c06482750d42001496b803501c622ac13c846d09de4b041b9874505b63f2c33888710cbe150469f887e81c709d4002827525ae045c07182e105b6214c7df887281c709e43db865f01b209d400692d715be0d4400f871311023f2c33c8d3f098e275c0718872822f1edc32f86650b16036424284ef04ea003498f8373215e0c5417082db0e8a3f2c9368d3f0d12007c33b886b109a1a7c8bc90c525a61f241d640c984ea1a8400292d7115e22cc57780c706720dcc26084ed113a0e1445240c784ea0b8416d88571f7e21da02bd2d701921a8402b89e7018e007c08a8017223d031e96b80c9208e223c063805713ce23bc4b58fdb1335038e076832480af031c06480e30d424b5c01a90470ce203bc4478483091a13cc3ff834700ae03b4214890b01ea266c0868b730f0e1e446f4873907c22ca41a184d109e20de44e783a11782496a07ac01f05a60b5437c85ef0811015e01a80c70192411c07186a10ce212343ff834709e64b5c077888f12d61c344cd801f022a19fc00b82710b8e0b7402b83372669015e71d80571c520a7c6c040e3a5ae197c3318c2081931a8406480f50fca313407481530276031c2778035001e4b6479780e321de26643a286791f96405c34440f5806a405c06384ef01921a8400792d90a1e1d147e5858925ae03d493686871a7e1edc00f85c5132a2664844828081eb1a8496b80c70192003c96c811709de00342c48fcb24da1a243438d3f003e19dc2e289950fb213fc140899701ea10941bd83e90246044c08892850fb60da401087951331045e277888701c6142444687450f6e3f2c32f926d1a7e007c43c40c98192031c350800508da038c08b801f022a005c88f8fa11119045e06486a1018e001423680e3022e411c8ec888910f219e40e292e0822f499c823888c81c7198c4dd909b0e8a16247e590b525ee1a1c066801f0b8a21e44ca815321c1032606380c91fb6038c350800f08da4b043a2872d1f96045c09c92f70b8a007c4ca411788da003408b85c50d0e4b843de865f011a1edc00f8998822f265409991710f6d038e3509267018e3f6c15d800f08da4b043a4877901c6198c4cc9307259a007a071c46d25821d147e587431eb213bc344926d124e007c95a84ae8193032406384ef0f221ee428786a108da003a064c0c9018e13bc006803501c619c4214865f00d601bc3448d3f0d0e15d433b86a101eb031c277800f0b8e007c4ca87d909fe10947f9899681c7031c4b2926712d22dcc4a986a1003e4bdc00740c9818e00d4338865f0d42003c2e281c50d0d031e350800f208e224c96b89ef001a00d423680c7002e007c4cf80c912de03b433880db085227ac0308f210e9e1b447df833d11da3e9413b8e6b14b22c1480c89e4819341b418e86d51eb21c243a188751589031e96b89ef208e031c449800d117e25bc06489eb090a2bbc9508369007a15d488e40c989d642344cf867f0c061f644f240c7a5ae27bc01a80cd01b227ac04fd0170ed5020e16d8338806b19ac01a865d0106031c00680c9075e163c2d087d70a76027c7b980e2813f045c04f803514d6016c385822b0b7e2e52071c09f00b600d419586f30432053463d80e30a4a0812064c09f006a0324100832a81931edc35080350cba020c04f805b001a0494093812d01ae4af407a88e7023d020e01a865d0106032401588e7018e003496b86a10b1e1f5c2d0853b030205ec01f81091ffa04ac09183d909ce0fac92140c9806a027c04187b71f0a239c02d92d70262042409586a11ad64b540d980c8826300d432e808311ce00340928127025a00fc08fc10703021f3425b867d07e5045e04f8035043e19ac041c32b024e020a07ad2d725aa)) (q (ReplayFast.packedGroup 6 0x344a116c0171d4108ae00b8d2c843f005c5e7421d802e2c2a10cc017187d083e00b8b5c8413005c1844205802e3832100c0171b8d07fe00b8e0e83f7005c58141eb802e2afa0f1c0171c61076600b8bea83ab005c59241cf802e3a720e5c0171861072600b8c02838b005c59e41bf802e350a0dac0171885062600b8e5081c3005c1b34033802e09fc0ad8115031203840194189802e09fc10e85d1210d049600b8cf0810b021409281b082b7056c0c481b3802e31620c4c283031103860ad80e08363005c11841ad802e230437885b30b6a0ad42734189802e06220d5c46d2209069e0e583588317000400b8e0917f10626070836e8307005c5fd82111c91049600b841b024a319a0c0c00512ea04020bec3ed245105ce00b8d2282e3039c0104161802e34e20acc01702b1054600b8722829f005c117414b802e445209dc11325c904e600b817c82632b8c3058b4281eb005c6d380171241029600b886680ef005c81d908680eb005c65785b70296005c6c882c4805f005c5da820b1b8d0056017902c8003005c03a80011dde005400b815100eb005c0d8801700023bbc03b8017014a2ff403a8ddf00023bbc05380a31dbe2cdc07a821503a2073c77382430bca005c0008eef039e3b9c2b48e11007601340c486e91f1a079c17191ab0aca47ac6628ef1055e3a9207ac0170002113477740a5802e0004777835f014a2cdc0e8844c814b005c5fe80011dde028c03bc245188101d600b8001047e3bba016c0170459006e00b824d0459000600b801b1c96000476f80b317f9006e00b801b166e000476f80b117f9006e0168075003500b600b80011dbe04c400d8bfd005a02cc725821500ee09047088ea51d9616b403c81eb047a1bd46ef86b7229900b600b8bfd00023b7c0538c408003005c0008e4b005a2cdc0578bfc805b005c000822d002e02940168dde814b005c5fe80011c9602941248c40805b005c5fe80011c9600b40528c40805b005c000801b005a04e42a386fb1c963a9401d81310bce013c1268ecb068a09ec07a81d522c104e600b8e4b0ad63a940988ce1228a3b2c1268c40805b005c00d803b0002392c29a8ee70ace00b40e48ea51bbe04e4620813b1de2062c3ab854719c244ea09dc01b0076177209cc01700361604377873f03161774778402d9a3a006a000c0170036000410a802d166e01d60e88160805b005c0008bfd046e05ca000c0170262006c708800103a2074c0e38b371dce377c03a8171229e1bbc39f802d1daa150c0a7402d970a006a000c017036616b41af8bfd00f207ac37a86f70d6e3dd40c08b3700023e4c00b813b036604e40c08b370b5a006c1af8bfd00f207ac37a875b0a2604c48998dcf07023b541d78ee70a863e3a000c0170262000401680312286331476a8ddf07a24cba0c0c01706be2ff40b88ddf047a05ce0518c4082e3005c0988d5d00f22ff2098c0171a7a005c0988c4102e22ff40538edf02f205cc098801b007605a42f3818125ae01ac3194181802e15d496b80ff00ae04da0b9c017026231040d58b3682e3005c09881519882392c0528bfc8263005c0a88b3702e2392c098822c82e3005c0a88b37047a377c0d78ea482c306cc1af41518036054411e80170036067c01d8a8f0bca3b9c69e80fd0d5d054600b8e4b045a09246ef81ad02a101de00b856b00ed053e1da858480ef08f46ef4067846e009600b814e803f453c37686c10b5a012c033845308d6009200dc017003e392c27d801a803f005c13382308037005c6208bfd02e6060c00b8231003619140a783d503ae381c00f81b30a2207c447b829d18e5006e00b814f046236ac773801b034e05c200dc01717fa060c00b814f046208cc00b81811daa0dc46d58bfd005e01dc0a781611bbe01348a286e90d6602fc7528f0505563a1c6628751007207dc00d41b3802e06c60bf8ef28357028c5fe4181802e2ff40c0818381462cda0c0c0171d4a36ac1e882ab1e0a0ba46624173802e31045fe80a71dbd05c61198dde82a3239c773413b802e34f2098c017035604c209cc0171de504c61248dde825b005c885412b802e3642093c18705fa0bfc1144125802e0d940ac85b70bb21a846c84123801a14ea08fc01718cd046e2cf8819002e08c432184348007005c0014011802e0042083c0170065031e0638aed020e2bd45724107837e20ea081ce47142e393202dc5590be500ce0198e50806b0b1c01a85ae803f148c29585a2802f016c01a801f21f203b43398103002e10a457783d3007a39ac79f82d4803f040c00b805b1ec20c3400f835f1692002c8f582f3006a2ec202dc2c9001a16ec08f8103006a19cc2a9801700b605ec6eb8aef0cd2195c1fd8ab280b700d408f8673001a040c2a987e90852005c96b805b0ca2495c12090470cf61fac3d886690ade036434a83bb08fe046a02dc103006a19cc2a9805b020e102202dc0350586016a083c035020e049c63a4107806a19cc00681030aa61fa41788109020e01f454e81f2823f040c00b8035023e03f433985530a164004357806f1561047e08180170d8e00d41524103806a19ba00bc0350cde00d45a7800d25ae005c3398a73125242043f487fb0f62095412c82430c0a076423f8046802f00d40818675023e24a400b88bf05ba31d2081c0350692048c081811f006a196463a4123806a) (ReplayFast.packedGroup 6 0xcec0bf81cb09de02e430382b301da42bc3a2874f1f961c6c16c887b0cf2249469f834d0d16225432f8315050219c49348ad51fa50b660bf81ab01720cec92a81e885ab180c43d41aba5ae05fc05c81cb03560b5491e85e70172095c301848705b10b560e587f102fe13bc23690af01b61d0c4d18f590e620b54175c6770ee106ae18c810d0cf21f1c45b8f590e0e31947e3417fa5ae06ac19d80b9113a025416c833d1f7e180c47989a9063205fa0d5c33b113a02e40e5860703560bac79087431eb21cc40a089a90cfe0b52175c81d01b62812173c67f0fb2180c16c42d5a00a496c2f392b905b10ace05c815304f2226a05cc03313a600cc96b81cb056613f44e680b920ca03347dc42b38172054c05c810f026909be3fb8648817309bc05c85f700664b5c0e5826f13a60acc61592c10e8a1cb44e482d90f3e095a05cc03304de221c96b81cb13a24b644e992c10e921de405c83b90d1a179c98340b984de095c01992d70396272426187450e5a13b424089d1110e02e4046840305b2208c1f09050856700cc1378115110e4b5c0e5840507cd09be164803325ae072c4e984ef110e264c086880913a24b6496087430e8a3d643988fcb20da4a1c4b1826f05b21f644af84e5139201741f3426fa4b6181426b84e109ca07960708136839700cc4e781e5134a045433f8257066e12dc981930704a2009c50480ef04de171c16e81cb0002427c1148293014e087a146c4ff1fe60b620f2ca090066273c33c81e51132043418c82c901de09e41a68fed0e2225cc143c707067a0a1c17541e58066273c16480ef04f200cc4e78a09067625cc16480ef051a0c5c16d86792642275c3888713098e1c1c37f8fcb1a7e1a2c1738b7321a2197c2e181e5140227d424f80cd056600920f4c1e925ae22620f4c52310da13bc16482d911361154283847f263e0b5418a921f01da07a2291d2d711320b6428384ef0592226c23f852321fa21ea291c45709de19fc13c8373263e0a4c16091a70515123e2e5800085b30b6496b89fa85b30b6444b87e50a4627fc24782571341148e01990f713fe272c27782d9112e13e4616448f8cf20b6444b87710fca27e216cc2d9134227fc01989cb15b20b2413c89fc85b340344fe848f006619fc4e584b703e20cdc013826f05b1123e019867f13960c5418d848f0d3e25c4125921e838b144c0e2451b807606c2281c11524290a463388bcd05221d4222fc179058a06c21b2c249156506260c480af03910cfe0f98158864305e409540cb8aea032a13fc24b02b106fe46b81bf25ae234a0dfc1bf201a0c840dfc033119a09fc4259283037d0c8612b80330202233413f884b04de171c19f8001062a4a0c84f84b70efe101411c822e84ff13e40dfc27f02021a840df815310964ac419088cf172e232a190c033119a19e43b888d1101a1eda13fc033119a073e277931e82ff0b840e7416784fe15840bf816684ff056402d81b082ff0d945c2850306ca2e140bf85dd00121bc43ff810703fa22f4125930682ff117c016415b89c604da081c4d709ca04d2070c0d701a2026440191e90f65021629092748067040c019827f010a056c081832101c100ce019810382fe000a00bc0170205144600b85e88a1f005c4204301802e0c02284c0170c5d141600b85a489f7005c7094019802e0062273c0172395136600b86e28997005c2fd42b5802e0ad225fc01714d9026e00b809a852f005c14b42f9802e0be2188c017062112de00b85488967005c37544b1802e152a147c017051d12be00b91be895b005c3d244a9802e1702251c0170959128600b91ac8937005c8244497802e146a24ac0172109057e00b815e803b005c00e4493802e37b2248c0170afd123e00b92008907005c430447b802e216a238c01710b1119e00b876688a7005c372408f802e023a0e1c0170385114600b8660889f005c259444d802e1d82224c01714d110e600b8d08886f005c87540f7802e03da21ac0171fad10b600b8a528857005c5374429802e361a212c0172689106e00b8f22880f005c8b543fb802e489a1fac017210d0fce00b928c87e3005c20d43eb802e492a1f3c0171fcd0f9600b9112879b005c88b43bb802e43a21d6c0170c490e5e00b8a8a870f005c5da4381802e35621bfc01714890de600b8bfa86eb005c6ee436f802e30021b6c0171db10da600b8bf686cf005c61d4361802e3a7a1aec0171d890d6e00b8b3086b3005c7054355802e39121a8c0171d010d2600b8dd8868f005c7684345802e30f21a1c0171dad0cd600b8ee08663005c59c432b802e3ba2192c01717fd0c3e00b8de0861b005c6c4430b802e36b2184c0171ad10c1e00b8ba285ff005c6d242fd802e2b9a17dc01716e90bde00b8c7e85e7005c65f42f1802e2f72177c0171d050b7600b8a7685b3005c72142d5802e2a32169c0171d8d0b4600b8ace859f005c58b42cd802e3302165c01714ad0b1e00b8a348587005c5424135802e04d209bc017026d04be00b812e857b005c18342bb802e388215cc017165d0ade00b8edc8563005c59a42a9802e3922153c0171dd50a9600b8ea28547005c72742a1802e2cea14ec0171b5d0a6600b8dcc8527005c723428b802e376a141c01717f109ee00b8aaa84eb005c5c54269802e369a12cc0171985095600b8c268463005c57b422f802e)))) (q (q (q (ReplayFast.packedGroup 6 0x13635c807e805f01fc35c801f0002033c04f802f00621afc02640cf86d2082c1ac409f80fe071c1af404d83fe082c1bc403184f6027c0fd8079095a142400f835b00fe0d7c046819f03a6071c158823103aa15a401881eb048a090419882b90b5a0b047c186e91f1a1c840f782e3028a126a018c07f013e12b41af81d30562071c1188569003e0d6c2a1819f04f602340fd807902ca14241b880311eb6013437487210d660e0c2e880ce828b17441ab82d10d920a8204fc27b058e01fc04f82370b6e07ac0a2877506be029c0e98aeb05fa075415682ab053e0a841688127059d051603f835f013e01fc00f85110c7e08cc37881de819f033c168409f84f6007c03f8001046608c404f82b1028a067c11c8237030615dc0f5414586be01fa04fc07f04261ae417e401f80fe007c04f81450a1208dc2278085038a018a0a2c09f00fe007c0da820d028a0a0c0e4851304e908360da809f00fe080e11b844f010a018c28981c8836b02c40518203013e01fc11b844f00c6144c0da42038162007c000820b013e2e4c26c85130005027e00f809f170a00920a2c00106be00940e3802f03a6111404080b1048a0de4192841b0a29027e03f817900fe0d7c00f8001046608e411b808500c6027c0a280a300920c941c381fd0c120de40e983cf060e12bc15582ad05f60ba41b741fd8b4e067c780842108fe168414c4145803e2e14258409f803e000413d8213170a0bf2042c08104f6029c0f54081815602c4107406395d605441a24023864a084c185401f8102008c242814f0ab6427c8ff8155081e104c1c283910b66114404f8121064e02e42568063003d02060a780808047053c2ad81451f0a0e641c980230082103c209840b0be6007e05c807f07ca12b41db882b0ed212cc04284fb0182139c0cf81fd003e08061008207070d007e00f82ab05ed07f6184801f070105160a78145081e427a0a5ca19089e144c0a541518156028c14141458ab6053c0a28413031217cc0a8418989ba139441e4151829e051403f81510712044c08883ab163625b41af4151970a054435a414f82f201fa0a2c28d00fd038e1ed80b88103156c2f9407f840608340c480e30166104410f81c3010205640a78167035a210c03f814502420e6c21991790a060c12040c5b7010209440fe824d0efd038e0e1802d049a070c01682510102038c34f41898386062401682510102038c108c24d0d3d06260c4909e841b0b74057837e8313080c059863b0311080e059821d04f60844106820300020bf40fd85910de2087e20786370c76087a1a1c4770171087e23b84a30171060e3048331061e1afc1a140b5816a18ec00086310c8e181c0d8818303ee087c1aa86c505510d5602580af053346f41bc421f8c0e087415883310a7e15a42d3821f00860a6423883af228e13dc3ab42998b4e14fc30383f70532173210fc3310a7e087410f82998eca1d6c3734183816a18ec32380010c620a6405c818304230874108827a8307191c31d800103060ed41aa80af05aa0da21aac2d506a90a6600081830a7e181c1d782d503ee15a42c187570eb2151c39d8163043f08741ad827b0d7a0cc20fbc231053202bc1c340b582f202ce05980b5052602c410f40b5816a02bc14140b3843a2bac059827a81ef06cc09780f7003a10dc26981f700f903de07b84a902b108be1af8541045d00d633580348b37119422c88f48b331e0c935459586c208b41d882a48b270a4c15483b106a9161e1988343076a0caa2c2c23106920ed41ba451187be144405c458191ce29ac082457f836247e40ac43038d220fec7d280d1060515be92d860501c20fea125d23d049612da1d0c3a10171159615982c48ac3406405c45578b8e00022a9cf27214a0d2a2a5c0e50f891526128824502b1151601682510d39143616d850c83033abc0d18de4806700cc0c04541806620a229ec033232d14e6019880a8a6f00cc4744535806620521afc03306bd14ce019896e8a6300cc4ec45258066265a291c03313c1145e019899889f300cc4f344d180662792262c03313dd123e01989dc890f00cc42744818066236222ac03312a5100e019899487c300cc4cd439780661fb2191c033111d0c86019887885cf00cc44942d98066267a16acb8503610ace3508b85064101d631a8074805712140158f84851b05e484f428187be02e20f4c0710171073e268844b072d072e1f481ab8f7e02e20bfc02d02b215742ed40b9859205fc0d5889b09f202e40bf81ab11364b5c0e581cf02020b6c3f28fdf1405073e0d5817f0676226a0d5c1ab02fe02e416489a714164b5c0e58ad9039e0404076926904e623c20e7c2c902fe02e450592d7039606ac4d382db0f8d06ae16492d7039605fc264889b039e101416581aa839f095c0bf89f71416427c24741ab82fe132444d81150cfe4b5c0e5825714161cbc27789f70fb20a320bfd047035605fc43d80b9113a180c0f4417f850205fc28b81ca82ff02e40bf8317263e02e430381cf246205fc26384c513ad073e05c817f062e073a140c0b902fe0c5c0d592d70396073c44e417f82fe06ac823886c835706ac96b81ca835702e4191817f12ee05fc96b81cb017209e42778ad905ce25520bfc0b902fe06ac19d81e905aa0a040d592d7067602e40bf81e90396249444a83e709ca496a140c1ab25ae) (ReplayFast.packedGroup 6 0x1d1c39487451f961d0c27584bd01fe03f413a80610642118c22d81e9090202dc1ff821f0d0a249c292822f097502de05e80b704ee14940028181041509ce188827284eb1f940a982738a2e3c843a28589025e0cb416c4265858a001212cc321043a21aa12ad2d701ca087412a92d7043a3fd44ad4255a0ca3fd44b04231820212ea117c39d20420e8210fc4d309be04da10ec21f0fca087202cc1c30166016421980a0843b0394115888505b60872115c31b0592001498f84c71655087e16d80e5043e08ac4e084bd215a2212115c21f1382039425e83390d46001210fc0e5043b13bc109c373041f0b24002420d82a6409c18a8fdf1fba029409940e587c208344ae82db138a03944de84f3041e084a072c3e1138a08344ae82db0fca1edc440865f063603942a9420d841a494210cc179000908361068213a08e2202106c3e104e608344ae82df24f2131c107c9c507c21f742a5420d87c209cc0768b91085a0c0c954420b83920e840ef420787421102101c4ed249d0806242802e83ff0e8421e4005a5ae00120fec2c50a89009e11a80268313135c0c4417d89fe05f2039c3af00e507ee1d7847e83df0ebc1c941eb875e0e620f1c3af072902e61ee80b883bf0f5c05c41db87b202e20ecc38d0171073623780b8839311d405c41c7879e02e20e2c3d1017106ee1c280b8836b0e2405c41af879602e20c7c3c7017106361e280b883070f0c05c41818b3a02e20b2c38b0171058e1c780b882a3163c05c414f8b2e02e20a5c3d3017105161ea80b880d701ac05c406f80de02e2080c3a50171036e1d180b88127024c06d4005800a000a077c0ff0759027e04f8b4a806712d4911400f8b4202e2002c00f01de00cc002800d05b6040407682e101b649a419e890511fe0b5c25e8663049641bc471403381de00140a58033001a03bc0a28405077204e41178069003d052e04980ef000a052c3e383191fbe036c517414b81da052c4e3833304960b5a0a5c09301de08ac0a280db080a01744df82eb24b500ce00281010066039418f89c709de3f7c3e291c7137d051600680ef028a052c50f81330f8e1edc8b889b08297051400680ef09da107c261907d0e9e1c6c1a5831b0202036c161822d137e10c423e414581de13ac790907d0e9e1c6c8dd8145083e03bc25e9309020203b414b82c309760dec1be822d01720f241e5906a828b095c4d84127824e2ab40538ac0824f02ac0588b5e81eb311460280a3167d033e07a82cc818306046da403187be02e406080cf00622c3a067c3b1076e2c32060c3df0172395c58883b31ca902fe207929c813f3c1c1da8efe8117022c6ad81af1b31022e0dd81a51ba9020623980b880ff07d40ac40718b3e05e407686710932063c41981db22da0a4401d80712602061c7ab83f5234901963e9920f0f75015e3fa836b0bf214ec1d38d370eda1384129873d0c6e1052026c4cd11c1012618b831d090d00c672983b51cad00be7af87d08047078c0ec80af03a9007e011801f0b6e053c017807f06be08cc41681de803f0124018801f005e028c282401f8092008c018801f005e01fc11b823d0a92090427d845306be02340cf804d040e08041ac914f0dd21c8427382ad16e20be414f848d0f5a0f32026c19f0116354c30082ff06120e041b885ad009615ac8a786e91f1a1acc0f780bf05c60b94186804d0a3a194c14d404d8a9a1d4414e4049805e0c1c024820f0a92076415682ab053e0dbc17d82f1030e48f48584049803e0da401783070046053c018807f0122054402480b9076a0de406081d90aa20dfc15682ab053e00341b782fb05e2061c32c90b1065e013413285b10ada14ea026c12722ed012603f835f075e168403f835f033e00c400f8369005e0c1c2a7837900921c7c39285470eba058c1c3823f1f1e0c92024c02300fe00c400f802f029e0da4183837900920dbc2ac81510122109c1fb921725560ff42da814a80930ab40ec4023806200bc03f80250046125c11b8080804700bc018807f0046009405182370961008e024801f005e0004026814f006201fc96b8057075e0c1c012800106be067c0e68239046e0e1c01184b1009607f40c6914e80af053c96b802f004a007c03f8d6b047208dc02b4049805e009403f80650406007c0178031000200940a7804900fd01960178031003e0004026802500ca01fa024c2330091019611981b4809b0da410982fe805f01fc0178031013e0e1c00f836906be067c0e9837902c60ed42b485431e3100be03f8031013e00bc02686b9003e01fc0b28585003e01fc032808b028a033c10c82a503fe091412085870b5a453c3748f8d03de0b8c25f85d106ae096415782a6828b007c03f808b076a058c0a2836706c21ba41ac824504823e342c3835d0b5a07bc17182e506a217441ab82f3055e0db20b2c35f033e02340b2834904aa0dd42a18245084e0c3c39285671a0105961af819f0096059410c82450656453c37686c11706174412c416580960d7c0cf808d02c6307c37686c117061744179404d814600c2017c031013e007c026807f000200bc288814f030601260b2835f047208dc0da8325041e0de41c38609009207f20dac237019e028c35f82548307007c026802f013e00c403f82370406033c051808d06ce307c12a416586d20516051823706cd033e05182370431)) (q (ReplayFast.packedGroup 6 0x65c0c981bf009204d20a3c31502d6015c04e8224817f15cc0ae409d8ab6155405b408f8ab605ea02bd2d700ad017e2d883ee80af015c0e38183038a00ac04781f503e6027402f847b02c609240b2855b017e05ec0d08007035e051c25d41af814207242ed41658056017c0d841638056017c23d809d00ae058c05f81b082c707140b181b1156618ec2bf405f813a023c02b818302f208dc11c805f02c606d40e081ae80bf023c11c8237046605e40f9816d00ae060c0e280ad02ca11f402f919f0ae9017e1f383f501f2017c3d941658886095426a815b026d027602b81bb02ca11f4015808f03e6076404e816d09fa0954146416580ae06ec0b2808f038e060c0e2802b02f202740b681b10c76096420a409d847209cc31481b0811f00ac0ee808f04ea0562047c02b04ae0274015826f04f609040ee808f00ae071485b81ed07f6002c0ae824120160a541a9409d80560774137817908fa09ec04e842f00ae076427e800d0aea079213dc057030600ac0ee826f02f211f422184e309aa09ec0e0828d8f6e1f0409b427b8056095e2ad80248383138c26a90b7026d023e01581dd011e01fc204855b1f52000a047c08f062a070401581dd00ae060c13e817908fa1a7c26e825712fa00440249179037d070601581dd038209d60bc82738c0a11f20e0c1dd03821022137c02b02b107062ad81c0811f015c0e2808f038e00ac063423187f61a7a0d7c44308f9023e0478057030608cc11f823d02f206bc118847d0126110a12cc3650601023e0158057038a071c0474231805607762078024835f015c0e381c50056031c02b81c7038a00ac04780410466009406c80be8343077407b417b890a42dc10f405782f606bc1188057005607bc0d081b080af015c3db425589c604440db405789fa08c496b81af0d3605ec2af802909220074176863b00ad08c60bc817a835f05ec015817908f505ee96b802b03f61b7c1f4840f081a11ec012816d046e08e4953903503ca15d4020803d1ff9053601581b0802f06bc00b861b0c260caa0a4c64b01ab32e40024013802603541d640438292409a015c563008625140bd802b20fe03640b4814c8057158c021894502f605a401581eb01b20532015c17b04fa00aa0f0d05d075900ae0b4817b0ac6010c4a2802b029b417c1d6402b837605a40bd80690056053433881e125fe19ec28c817d0f6508be0a8853a843b19c40c684ba84170ef425383c083e30ccc00841558ab605520d9c169075600920d7c017056e184419a40db88b211b44c140cd89ba19ec06681fb01b612ea066c4dd113e1954020855b0fee07ac7ff80cc81b7060c06d826e813f027c140416f82de05b41f98435002106066258c470c1231220adc0f50f65047e154811f14d610e209fc337002104d612b8010824f07c4008410b81da4aa2084c48b09b6137c451802081eb03ac11840e5824e03d2066c0db0171027e235809e8197001423e8a0f08b2058205bc6150c9a0012049c4d502b501b601e81e28023004496b80e4809b11e40024011809a01b42838011043a25842838011043a024c12c800d016e256c27e879506260faa05bc5070022087479087710e8619dc49382c912b200143028865062a1a7a049c507002208743f2815312c204bc06680b680db0cec026806d00a62ef43c2406d809a3efc084806d08c63efc0768073843e10ac36380cf07e21d440058073035e12ea036cfbf00da03b443e809307d604cc7908743019603bc25d89b3074226ac4938770821303fc0d940ef89a6087c07f81348197004403688db01260fac58980730e66035c04a83fb24b626aa049c0ed001a018426f81110f1615d425d806f00760e74260931708d21d1c39483bf0af60fc43a8867080db03b400680610a0e13fc09c80ff075a087c1fd844d00de00f422284bb09824c5c03b839d0e8e1ca41df857b0ce618ec92d81fa80d301b403484ff00e303bc09c404d8126130c3a7871b0196402c06680ed131600442838109000a01c40bc84490099042692c8fbf0099032e2838011043a25842838011043a130c3a28fcb0196256c3db865f0179032e26187451f96198c05ec2c9236a0012049c5070022087404980bd10d6025c4ab40bd81da3fd4805898b02a60334878887e8127141c008821d012602f4805895700ba042205ec011019a036412a805d026641944d940938a0e004400f800d043a024c06680d9017a25844d983e90add02f62838011043a02dc5c8830324b502de832895a8127141c00882c9000a11b410e900b12c2255c96083e907ea1d0c0858605020a3d6409f401185b2024c008898b020a4c4c28b409384ea09cc19080ed01f211541fd8093080613b426187430e8a3d647e582c90fb20b6400285250c0a171434f83152056133c970409384e603e407688c907e2004400f839701d609d419084ff00ba0b241d683e905b200140bb84230086105c27784810b86073413b918e802309d4190839704e603fc05b8aef09fa1e542c58011080628cc0148463019e07a4503401189fa1e543db848501fe03f400880931ec21e1406540b784ea09cc190851709d60b6433180b7009e0154035806908b61204201805d206a0b242f38d9f000902de28b82d90cc621a41bd827301fe0e5c05b840309fe10ac03b83ad0f5a00ec1f840b790d20dec790874f0da2) (ReplayFast.packedGroup 6 0x38a038c4ff00d601bc006807080cb003403983e70272001c18984ff01620034039813907ce137c250800700ca07ea039c4ff013a015c05881fb07d21074113807301f2003404d83a9097612243e480e08137003404c87b280e7027400684450bae087c04d80fd00d21e14039409b816207ec7fe8605013502be0bb80448137027427f800d0bae0fd408883fb000a40d434f8241049a402c0f08159052a094c0bb802304ee026a011c1bf004607dc15f82cf057602bc17840b1813a015c1628077084a05e407f81fd0385027627f809d07ce04dc07f801e813b02c404e81b1005a13fc2718113022a108c2e7409d816202cc27f801d013a06b400f803b0625027605980b102ce027433840b38162007431d85d30256007c0348846816302c467c801e816302cc0bc83ab016102ce012816d01630d7c034801e815b0b1404540ab905a055414040a7825a1bc426540a389a6136c20b409d8aa201d42f981588117053420c408985aa1062041c6350c820acc0a6407b89120544091403781f212ea01ac0130052090401a809d006e1a7c272800d044a05441f581ea806f004c0148241013a1a7c272867b07d64b72014c057006e00a4015805382c203fc067403780524b5c01b8035002605e4002805708d6119422c846d040e052c0c78a0f106201ac09c81090af22bea01ec57d018100a6015803d004a00a42aa8037006a004c0b681f3046a02b402982250d3e3ffc07c83fa80a7040c34f403da5ae00dc0098179000a09f402b802b007a11ac22c846d040e23e4029807b01622d4c0d28b5480f72adc55c81a31579014e05380ab06ee075201ec0370026085c02b802b15d628dc417803d011601ea014d2d7006e004c0bc827d00ae00ac014821700a62bac5a18a37105e00f403dcd5d00f601e45b04053800a11ac22c846d040e031c47c4029a5ae00dc0098179000a09f402b802b026200a4029845908da23e2029c01300ae05e40028aeb0302028c0414029806a015c2208207259e02641d481e30052149c2af87de807b30a40518bb6806f004c0bc800504fa015c11e823b006e11ac103803d0022014c059915b25ae0222059c013047a015c0bc8005006e11ac103823302d600d40ca809d25ae066c09d87b302b90276009805702f200142ad855508350226002807f88da116429180db062e0392029c03d0022004c11e805702f2001401b846b040e08ec0b5803504fa099c0cc819700a603a408c4053800a11b422c92d70a46229c06d9131237100f6009823d046608ec0b580350776014c28f85290332047415e84e10079014e009823b0466015c0bc8005006e11ac0b5803504fa014c03f80b90aaa02fa03fc46b02d600ac08087c3023a095c147405382d6014c0c7915b023a03b45e082bc806f004c11e8057006e018c028c0ff02c100f60b58109023a1f54044850101ce3e4201bc013047a015c03180350056004c11980250ab605ac029815c806b004c0bc800500ae00f401b823d00c611ac0da8207006900de96b80370082004c0bc800500ae024c028846b08ca1164236818d036a10ec50740518082024c01e8009000e015c03f8cf3013900de02b803d002605e40028037036a11ac02083fb00a100de020801300ae05e400283fb007a00dc0ec846b00a31a7c1208062806f0104009802b07f600dc0f7855b004e009201bc041002609f4015805702f2001401b803d0012001c02883a10b3601fc04ec0a100c501fe1a0823080a3015c01e80b8806f010401e8b4308d606d401a83a1012610ea01ac46d08b2119496b8a0e8027015c0158013005e00d401e81630e9900d6015802f002606a402b8051013a004c015807f0a56065c0ac819f006a014c910816b006d01fe02b809d0026067c028802b00fe05ac05980530a76067424484bb067e1e0a059c4b9096a06e2028c057005e004c01581470e9900de24e80c302b900d6015848b093a0562017c03500ae0274015807f003a00bc242848903d608ba017c02b0026015c04e8035006e01440598af10cd600740ac81f3016a07ac7b9802f044502d602b809d006a00dc00e805102a206ec0a482248167015c04e8013006a00dc015807f003a05640f9819f0296449424280b30a761e140b88ffe816714ac22f80f080a300ac03f801d02b207cc02b8571049214ec1118053224a00840698665093d00de01a8057013a004c015807f03da00a42428151006e05ac29d866502d6067c015821d067e166201bc03500ae02740f69119002600ac578866b001a3dcc19f8201044500d60098057005600f40208163006a2bc2009c0570166004c32780d4802700ac03f8057013a03dc0288fe104ba02cc05b80c904c60594162817b0082474c4a28013006e02d20bdcf5f02ba00f405a4165802e00120aec945075902ce0ae8057029602ca0aec05100ae02740ae81eb008208c20aec05101b208c2028c0f700a20526015807f02ba00ac0ac816d00ae027401e912503da032405b803d02920c4c34886b480a3057401e84fd00560cfc00e8013004201540288f5082bb015c0158159049a088a07bc02b00ae058c0ae80f682c700f40a3c1590492088a07bc14702d6015c04e802b128a056412480f7075a014c11140f780560cfc0b580f703221eca07bc02b02b2092402b80f701fe03920aec24702b1051e18a9027028e))) (q (q (ReplayFast.packedGroup 6 0x30e98f820e8183292c10740bf841e000c06a40b7869e083a05acb2b041d02be1cf820e8157000c83f40a98006033410740a7a4da083a052c20f00060302051c0bf041d02861078003016d027e00180b5041d027681b820e812f4344107408b841e000c8a04089800642da043d0af041d021613b820e810709e4107407f8b92083a03bc5c5041d01d60018ac3041d01ce0018a1c80e3000c4374069800604ca032c0031141018e001897a80bb000c298405b8006209202ac44b041d013e22e820e809b1184107404988ca083a023c46d041d010e001848e807b000c42840398c46083a018c00312fd00be00188a48043000c10781150aad007e04981ab0a9207fa009c02b019d001e07682f50ce1001600184cb025a44dc0c54003a5ae007c0028013000e000c01580350a92008411c8223181e01c40178c348043007c001802102de004c0158025044e1fd2010c013006a00ac121824f02b1000e00f84ff000a000c0038047013d007e009801f0d2600d400380a3001a143c82787b30f0a3d7c032401f803e004c0038035113e1a7a00fc0130006001c09a801f00562bfc28780430a21007e2a480050c0a1a3c003801f0446042c03f8062803f0034038802100d2007a010c23f04fd007e002846b012e001c00f921f037e0124169401f800a11ac00180070079001600980070432001200cc2450069004e00c801306be07a400f401980260d7c00c81d1003d0066009821908d6001c1f28013000e00641bd821908d6000c11c841b0b2a016c0af40198026086423580af002608e410c8003000e0d1c20d85b702a9004e00981490006001c00c8593000e004c0a48003003201c4018401980260134003826d004205a40b680190a6a04ac214807708d2115c0e585388043004c0a48003000e1444038803904da09ac00380130292413c010804f00d211a40038cfb090e01740b0404f802609b4135804d00d214da010c04f0042028201cc0070026052427f88c48043054c67d804f0271004e00180070042004c0ac811d002d004e0038021014e11ac27f8003028e16dc2ad80ab01ae413c28780870072004c02a81de8043001c0444013803a008406281008007000c00984ff000e19ac3db9125008f0274287804381fe0f9a009c0470026001c0218065810a018a021c00709fe09140218035209e028c04e889f1fe60e6a021c0430149011e009835f03ae007a017c00716b1004e017807300ca154400980c301ca040c003815904be069c83a402f80e6019400980c3056a019403985510026059408184ff000e034c0be810f005e072c23580a6805f0284027801e802713fc003801302b200ac57f904f0146227c28783e71fe603fc03a80468027004c00384ff0106105c01782510445004e00384ff0106105c1bd80650b8601cc2bd8061029611ac10587290eee18742f380128107136c1f683e90926024c07f8007044601d6021839a80cb001c0458065000e00b40438f0a80e7019410c80830432032410c800702ce01d4132904f01520492032c0f100ca001c00280f100ca031c039811a818f011409580c7020d03c603282188193001c083800480eb01d413240c78ba20fd2032c0650261027600384e3082d01960938065013a030c2358007083206ec892801e813b05c404e855101ea03dc06382b501e5031e235800f06bd027601286b900590196003806504e2027414940c38aa2051a04ec0c3000e0d7c0e9809d01ca125a061c35f03a602be00383e480cb05ec0bf821709fe031c02280af00ca042478b817b09fe01140bf80c90186085c06380670482001c13e80a30276154429580f102b5030e2a883290816045c29580c2822f1fdc2b68034815f001c44f80af001a045c01a417f82f605fc27f80c7008a001c0b4821b044200ac01f80a3113e413c03288e7018a011c7af802082ff049c0ac417b800e10640158127004902b611c8034800b02b400240ab8c0e02aa053c607014d020e041800482f3181c86a40f18c0e03c20b9c6070dbd05c630381b282d7181c23e40cb8c0e032a0aac60702a9059e2b280048023092c00841658c0e06220b1c4c9002103ce079801082bb181c2bf414d8c0e05fa0a4c2b30009046e08d800480eb01d4002405b8c0e016a0a3c6070be504c625b801082474c1c00840a985c602a208ec607117104660b98010822b181c84f410985120042081c6070ed1040624a801081fb180c00840f98906004207bc60710a903d6303884281d3181c29e40e78c0e44fa072c6071059036e1718a5881af181c41540d58c0e3e7a069c607103d033630393408193101c00840c78baa0042061c7d50021030630390ca817f181c8ff40b78c0e47ca05ac6071e5102ce1718f7a81630b8c0c3408785c6021a057c681002102760fc801080f719fc00840778c4e0012039c6350009019e15e801080cb08240084045822a0042004c0670361001e96b800d00ca001c03983e70272137c07a400780ca01c404e8097039a0d0c02b80070012035c02280af014201dc2eb82210de22acc805876f00f6038c3e1932d04b501ee0a8866b04c101ce032809d00ae01cc08080eb00f62ca404dc4db097501ee032807100e6027402b810101c605443fb848901e901ce0328071013a015c57781cd068613fc1d6857501f21ecc48b82270652033411484b500f6) (ReplayFast.packedGroup 6 0x42003c00711f9003e0038a26801b001c511400b800e22ba004c00711650006008800901ae01fc00040098012000c04083a100c60034035806f0aea03bc25d8d5f01f604ba004c97d000605140078151029e00343d8800901d229ac00580910385002e00280030102053c00681510f62051422280090386040c34f83150af6020c08280df001600e42e1801a8017004400387730efa3d643dc8143098622ca004c3a10c0a1a7c12084430066024c01b84928007004400583a1009200240ed805100220014003800300160e8400481db03be01bc035897d001a15d42bd8aef25ae01240418093026e06ac27485e7116622bc25e80d28013004400a80ab0092002c1d08017017201cc01281b10012058411c8020802f02ac00585550112007a00ac00b01b2005c015801e801700440248003002a0044003800525ae00640058347003a0df404f88af145a4bbc0af820c80330364067400b81e6010403680f1001644ac8058b40802b0014008804901060a4c14180a1011a00ac00e4003800a0044041804900060054066802b003200440028003002a012401180cd005600fc10a8027005a0c6408c80f9013209f427080c506c63eb2013c241007e05a412180d12039008e0088005002a000c0248023002e00ac10a8093004e0c640168241048610fa016c0111df23bec1ff8c04804f004404983fb023209041fc8693087d008e00280110092020c72c807f0056006602e8bd2802b001400880030092020c06b82210525000e008804902c2005401380030ab602d400a80270ab6024c00c808b087d0066011801700320052013c0250046005c0568014804700540d8855b01d1005600a8011000a01240418292804310fc07f8092802b00440028049002e00540108217068e09a41a2820500460c64169823b05161d4c0d1822c804700440028049040a0d1c00b81e70dea1b840ba82e1045900860088049003b008c000401781ae00c200ac011000a0124120834704d20b4c18d801515d608f414581a5009606140ba4015802201240294007a5ae00140418011000e01dc0008021002e01241168293056e085c1108131040a0a0c134809700f206f400a878f0dba1de47bf91490139005e008857b000e012414980c1004d001e002801100ee000422280070116020c00b857b0182048a00bc005002201dc000800700ea16d4045802f01ee110c0488083088a0084031867100c2197c05d885d0179001e0088077000215448224005800a055c96b801d000e005c19140078022007496b800701ee0114086802d01ca148a016c017003b001c96b84c505ce1344008809507c601140868049098624ac3a14017802200740224007801a4b5c30280070202005c04c802d006a00ec1d487b280774b5c00381010c0a00141fd80930d3e090421f4035813610ea016c00d097203ac21d87b30125001e00b83a10c0a001401683fb0126001a016c3a11e72003407084db02b5001e200869e800b00440228007003a004400380450cf213d403b800525ae0004345809f0f221ce402b84f925de198c33882a309e2003c0428536803b19e40324007a08e4b5c262804505ce010c299801d01da3efc2c08006803b004496b84c5008a0b9c0218533067a013400b801d067e3e9490f80ed01b6146401e87b3019d008e008828307fe0d1a00bc0d701920002002c4e509c64b5c0118005005e03dc302821108850016011800504a2119a002c0110046012400281f509ca007434f824d04460c4c28d80a9002d008e088810f0226138c26f801d01ce056401685210a5214bc2ff805b027a008c01a839b02b2097c1428222806b00742c690b300760162011c02d01ae4b5c07385ff006a007429785290a4204f40ac805b008a02cc088811309c600bc07b805f036e028c12981770076018c2bd8023010a047a032c4c3002201dc6ab405b8aba0292022c045026a4b5c01084c4808b011406b813480af13f406340458022011402b80cd00b5015e283805680bb00448d88e58805f0404017405b80f6049c09f806680af03f407b404380220c7484584c2807b04042b080f680630334008c03100860044018c031004204d2018c03100ba015c0a992d700ca13bc10980c3062e01c47df803c8063017433c8319021a020c047834d1fda1c44143803080af015c96b8021025e016c16580cb013201f201ec2e10079015e010804702c2015c577806909de021c3a28589065a04ba013c07b004e04c202ed2d700ba011c05f84ef25821d147e580a71a7e04d205fc65f0cc61edc0344041808203ca05bc0d7000102d60908129017d028e2ac8075013e4bbc285800d095613f406e80bf02260484189820112a1018e080806280e7156c051808b0355018e07b805700c500be1d080f6802301cc00880b500d21f94115802e816b01cc25e807300220b6c28680b702c600ba039d2d700e5018e1d080e280634b5c0314011806202d40f88011243d02d696b8073011e0cec017408f821a0c6405a4017802e083a001c003011d040e0018179041d04060018173041d03de107800302d503d6101820e8197083c00180ca81e7000c0f1406d800601b2078c00303dd03a6107800302b9039e001814d041d03960e7820e81af000c08a820e81ab129410740d38c42083a066c52d041d0326107800301d1031e107800301cd)) (q (ReplayFast.packedGroup 3 0x6c0808003001600bc008800d00460354003827d05250046000801515de0364009400b800200540808161003e1d2c3a2872d0e861cc40108025005a412c01380110122179c0a9800b00522bba000d2d7003200c4019802b000203dc00b80a1003900ce00080f7002e00cc0678035016209a4116829f05dd00d600c81348067000407b801702be000407b8017045900c60008017003603dc1494019803202da00bc047002e003a017c0d701ee00c2008c0f5002100b60578010800b05040024027888e0042012d0070021008e1be801080430f8c008401f89da004200dc0830009006603f8010802f01540084015809e) (ReplayFast.packedGroup 1 0x96b8001000e411c0048101000600bc0078025012a1cd436d80050269001e00f80010e961d1c39484c1002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28096 : (runProg 6 (evenMask 217) (s28096,get4 s28096 0) p28096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h64 h70 h76 h78 h87 h90 h92 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4538,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,Z5802,Z1096,Z1096⟩,⟨Z1964,(R (R Z7007 u30 30) u70 70),Z1964,Z1964⟩,⟨(R u127 Z2830 127),(R (R Z7588 u30 30) u92 92),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u65 Z232 65),Z5263,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1231 87),Z6518,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z2101 u72 72),Z7220,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u109 Z3150 109),(R Z7698 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z5408,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1513,Z6807,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7322 u16 16) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3566,(R Z7829 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z933 u90 90),Z5687,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1755,(R (R Z6917 u16 16) u70 70),Z1755,Z1755⟩,⟨(R Z2650 u60 60),Z7430,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4626,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,Z5839,Z1134,Z1134⟩,⟨Z1996,(R (R Z7059 u16 16) u30 30),Z1996,Z1996⟩,⟨(R Z2865 u64 64),(R Z7634 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z348 u72 72),Z5287,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1310 26),(R (R Z6715 u16 16) u70 70),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2205 u108 108),Z7240,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7735 u30 30) u92 92),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u78 Z698 78),(R Z5462 u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1600 87),Z6836,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2507 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩,⟨⟨Z990,Z5718,Z990,Z990⟩,⟨(R u107 Z1815 107),(R (R Z6936 u70 70) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2674 124),(R (R Z7452 u64 64) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1182 87),(R Z6058 u70 70),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2047 u111 111),(R Z7141 u30 30),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2883,(R (R Z7651 u64 64) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),Z5320,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1365,Z6740,Z1365,Z1365⟩,⟨(R u43 Z2247 43),(R Z7259 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3357,(R (R Z7765 u64 64) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z748 u16 16),Z5488,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z6863,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u49 Z2524 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩,⟨⟨Z1007,(R Z5741 u126 126),Z1007,Z1007⟩,⟨Z1863,(R Z6963 u70 70),Z1863,Z1863⟩,⟨Z2731,Z7484,Z2731,Z2731⟩,Z4337⟩⟩,⟨⟨⟨Z141,Z5214,Z141,Z141⟩,⟨(R u87 Z1198 87),(R Z6314 u30 30),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2063,Z7189,Z2063,Z2063⟩,⟨(R u26 Z2956 26),Z7678,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u43 Z525 43),Z5368,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1424 26),Z6779,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2325 109),(R Z7292 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,(R Z7784 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5661 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1667,(R Z6895 u70 70),Z1667,Z1667⟩,⟨(R u113 Z2557 113),(R Z7410 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3810⟩,⟨⟨(R Z1040 u92 92),Z5769,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1890,(R Z6986 u70 70),Z1890,Z1890⟩,⟨(R Z2784 u126 126),(R Z7536 u30 30),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4554,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,(R Z5809 u126 126),Z1102,Z1102⟩,⟨Z1972,(R Z7022 u70 70),Z1972,Z1972⟩,⟨Z2841,(R Z7597 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R Z244 u70 70),Z5269,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1253 u72 72),(R Z6562 u92 92),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7227,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7703 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z5444,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1517,(R Z6819 u92 92),Z1517,Z1517⟩,⟨(R Z2456 u64 64),(R Z7328 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3591,Z7837,Z3591,Z3591⟩⟩,⟨⟨(R Z959 u23 23),Z5693,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1770,(R (R (R Z6922 u16 16) u70 70) u92 92),Z1770,Z1770⟩,⟨(R Z2654 u60 60),(R Z7435 u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4636,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,(R Z5848 u126 126),Z1143,Z1143⟩,⟨Z2020,Z7089,Z2020,Z2020⟩,⟨Z2869,Z7639,Z2869,Z2869⟩⟩,⟨⟨(R u8 Z359 8),Z5294,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1317 26),(R Z6720 u70 70),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2213 43),Z7244,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3307 124),(R (R Z7739 u30 30) u92 92),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u78 Z710 78),Z5467,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u87 Z1606 87),(R Z6843 u92 92),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2511 113),(R Z7351 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3654⟩,⟨⟨Z994,(R Z5723 u126 126),Z994,Z994⟩,⟨(R u107 Z1828 107),(R Z6940 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2687 49),(R Z7456 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5193,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1186 87),(R (R Z6098 u64 64) u70 70),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2051,Z7159,Z2051,Z2051⟩,⟨Z2887,(R Z7655 u30 30),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z449 65),(R Z5325 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1383,Z6752,Z1383,Z1383⟩,⟨(R u45 Z2307 45),(R (R Z7264 u30 30) u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3378,(R Z7771 u30 30),Z3378,Z3378⟩⟩,⟨⟨Z758,Z5494,Z758,Z758⟩,⟨(R (R Z1647 u30 30) u64 64),Z6872,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3761⟩,⟨⟨Z1018,Z5753,Z1018,Z1018⟩,⟨Z1869,(R (R Z6970 u64 64) u70 70),Z1869,Z1869⟩,⟨Z2750,Z7501,Z2750,Z2750⟩,Z4350⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5220 u126 126),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1212,Z6406,Z1212,Z1212⟩,⟨(R u8 Z2067 8),(R Z7193 u30 30),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7683,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z5377,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R Z1488 u30 30),Z6786,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨Z2329,(R Z7296 u16 16),Z2329,Z2329⟩,⟨Z3500,(R Z7788 u30 30),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5666,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1674 u92 92),(R Z6902 u70 70),(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨(R u49 Z2579 49),(R Z7414 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3817⟩,⟨⟨(R Z1064 u23 23),Z5775,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 Z1918 109),(R (R Z6991 u64 64) u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2809 u23 23) u63 63),Z7558,(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩,(R Z4506 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,Z5819,Z1111,Z1111⟩,⟨Z1983,(R Z7032 u70 70),Z1983,Z1983⟩,⟨Z2847,(R Z7601 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z300,Z5273,Z300,Z300⟩,⟨Z1296,(R (R Z6598 u30 30) u64 64),Z1296,Z1296⟩,⟨Z2176,Z7232,Z2176,Z2176⟩,⟨(R u127 Z3241 127),Z7723,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5449,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1559 78),Z6824,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7333 u16 16) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3614,Z7843,Z3614,Z3614⟩⟩,⟨⟨(R u87 Z968 87),(R Z5703 u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1775,(R (R Z6927 u16 16) u70 70),Z1775,Z1775⟩,⟨(R u124 Z2663 124),Z7442,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4654,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u70 70),(R Z5864 u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2028,(R Z7109 u30 30),Z2028,Z2028⟩,⟨Z2874,(R (R Z7643 u30 30) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z366 8),Z5303,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1327 26),(R Z6725 u70 70),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2223 43),(R Z7249 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3318,(R Z7755 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z5474,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1610,(R Z6849 u30 30),Z1610,Z1610⟩,⟨(R u113 Z2516 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3680⟩,⟨⟨Z998,Z5728,Z998,Z998⟩,⟨Z1849,(R (R Z6945 u64 64) u70 70),Z1849,Z1849⟩,⟨(R u113 Z2708 113),(R (R Z7460 u30 30) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5200,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1190 87),Z6218,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2055,(R Z7175 u16 16),Z2055,Z2055⟩,⟨Z2892,(R (R Z7659 u30 30) u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z5357,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R (R Z1408 u92 92) u123 123),Z6758,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u45 Z2312 45),Z7279,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3399,(R Z7776 u30 30),Z3399,Z3399⟩⟩,⟨⟨(R Z776 u111 111),(R Z5501 u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6885 u16 16) u70 70),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3765⟩,⟨⟨Z1027,Z5757,Z1027,Z1027⟩,⟨Z1876,(R Z6974 u70 70),Z1876,Z1876⟩,⟨Z2770,(R Z7511 u64 64),Z2770,Z2770⟩,Z4470⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5252,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u8 Z1217 8),Z6430,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2078,Z7198,Z2078,Z2078⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R (R Z7688 u30 30) u92 92),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u107 Z554 107),Z5386,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1494,(R Z6792 u64 64),Z1494,Z1494⟩,⟨(R u45 Z2334 45),(R Z7303 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3517,(R Z7792 u30 30),Z3517,Z3517⟩⟩,⟨⟨Z883,Z5673,Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6906 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),Z7421,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3825⟩,⟨⟨(R u87 Z1070 87),(R Z5784 u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1931 109),(R (R Z6999 u70 70) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u127 Z2815 127),Z7570,(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4582 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,(R Z5826 u126 126),Z1126,Z1126⟩,⟨(R Z1992 u70 70),(R Z7053 u16 16),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2856,Z7619,Z2856,Z2856⟩⟩,⟨⟨(R u87 Z342 87),Z5280,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1304 u90 90),(R Z6670 u64 64),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2201,Z7236,Z2201,Z2201⟩,⟨(R u127 (R (R Z3260 u111 111) u123 123) 127),(R Z7729 u64 64),(R u127 (R (R Z3260 u111 111) u123 123) 127),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩⟩,⟨⟨(R u109 Z659 109),Z5455,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,Z6832,Z1575,Z1575⟩,⟨(R u49 Z2490 49),(R Z7338 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨(R u87 Z981 87),Z5711,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1781,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1781,Z1781⟩,⟨(R u124 Z2669 124),(R Z7447 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1178 87),(R Z6034 u70 70),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2041,(R Z7131 u92 92),Z2041,Z2041⟩,⟨Z2879,(R Z7647 u92 92),Z2879,Z2879⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5316,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R u26 Z1333 26) u30 30),Z6734,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2239 107),(R Z7255 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3326,(R Z7759 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z5482,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R u127 Z1614 127),(R Z6853 u30 30),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2520 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3713⟩,⟨⟨Z1002,Z5734,Z1002,Z1002⟩,⟨Z1858,(R Z6959 u70 70),Z1858,Z1858⟩,⟨(R u113 Z2718 113),Z7477,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5210,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1194 87),Z6298,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2059 8),(R (R Z7179 u16 16) u30 30),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u113 Z2928 113),Z7674,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z5363,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R Z1412 u123 123),(R Z6767 u16 16),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2317 109),Z7284,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R Z7780 u30 30),Z3465,Z3465⟩⟩,⟨⟨(R u76 Z809 76),Z5656,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1660,(R Z6889 u70 70),Z1660,Z1660⟩,⟨(R u113 Z2553 113),(R Z7402 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3794⟩,⟨⟨(R Z1036 u92 92),Z5763,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1885 u108 108),(R (R Z6981 u64 64) u70 70),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2779,(R Z7532 u30 30),Z2779,Z2779⟩,Z4486⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5258,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1221 8),Z6486,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2089,Z7215,Z2089,Z2089⟩,⟨(R u45 Z3115 45),(R Z7693 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u76 Z592 76),Z5398,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1500,Z6800,Z1500,Z1500⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7307 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3525,Z7797,Z3525,Z3525⟩⟩,⟨⟨Z925,Z5681,Z925,Z925⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6912 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2626 u123 123),(R Z7425 u30 30),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3829⟩,⟨⟨(R u87 Z1083 87),Z5796,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1955,(R (R Z7003 u30 30) u70 70),Z1955,Z1955⟩,⟨(R u127 (R u87 Z2822 87) 127),(R Z7578 u92 92),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4540,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1098,Z5803,Z1098,Z1098⟩,⟨Z1967,(R (R (R Z7008 u30 30) u64 64) u70 70),Z1967,Z1967⟩,⟨(R u127 (R u87 Z2831 87) 127),(R Z7593 u92 92),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z5264,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1232 87),Z6526,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7222,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3151 109),(R Z7699 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z5410 u126 126),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1514,(R Z6809 u30 30),Z1514,Z1514⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7323 u16 16) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3569,Z7833,Z3569,Z3569⟩⟩,⟨⟨(R Z934 u90 90),Z5688,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1756,(R (R Z6918 u16 16) u70 70),Z1756,Z1756⟩,⟨Z2651,Z7432,Z2651,Z2651⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4628,Z35,Z35⟩,⟨Z1136,(R Z5841 u126 126),Z1136,Z1136⟩,⟨Z2006,(R Z7073 u30 30),Z2006,Z2006⟩,⟨(R Z2866 u64 64),Z7636,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u8 Z354 8),Z5288,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1311 26),(R Z6716 u70 70),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2206,Z7241,Z2206,Z2206⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7736 u30 30) u92 92),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u78 Z700 78),Z5464,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u127 Z1602 127),Z6837,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2508 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩,⟨⟨Z991,Z5719,Z991,Z991⟩,⟨(R u107 Z1818 107),(R (R Z6937 u30 30) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2677,(R Z7453 u30 30),Z2677,Z2677⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4702 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1183 87),(R (R Z6062 u70 70) u92 92),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2048 u111 111),(R (R Z7144 u30 30) u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2884,(R Z7652 u30 30),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z434 65),Z5321,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z6742,Z1371,Z1371⟩,⟨(R u45 Z2299 45),(R Z7260 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R (R Z7768 u64 64) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z749 u16 16),Z5489,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1625,Z6869,Z1625,Z1625⟩,⟨(R u49 Z2525 49),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩,⟨⟨Z1008,Z5743,Z1008,Z1008⟩,⟨Z1864,(R Z6965 u70 70),Z1864,Z1864⟩,⟨Z2734,(R Z7485 u64 64),Z2734,Z2734⟩,Z4338⟩⟩,⟨⟨⟨(R u8 Z154 8),Z5216,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u87 Z1199 87),Z6342,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u8 Z2064 8),Z7190,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u26 Z2965 26),Z7679,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u43 Z530 43),Z5369,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1466,Z6781,Z1466,Z1466⟩,⟨(R u109 Z2326 109),(R Z7293 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,(R Z7785 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5663,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1671,(R Z6898 u70 70),Z1671,Z1671⟩,⟨(R u113 Z2558 113),Z7411,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3811⟩,⟨⟨(R Z1041 u92 92),Z5770,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u45 Z1892 45),(R Z6987 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2785 u126 126),(R (R Z7538 u30 30) u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4562,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R Z5812 u126 126),Z1105,Z1105⟩,⟨Z1975,(R Z7023 u70 70),Z1975,Z1975⟩,⟨Z2843,(R Z7598 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z250 8),Z5270,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1254,(R Z6577 u30 30),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7228 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7704 u30 30) u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z618,Z5446,Z618,Z618⟩,⟨Z1518,(R Z6820 u30 30),Z1518,Z1518⟩,⟨(R Z2457 u16 16),(R Z7330 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3595,(R Z7839 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z960,Z5694,Z960,Z960⟩,⟨Z1771,(R (R (R Z6923 u16 16) u30 30) u70 70),Z1771,Z1771⟩,⟨(R u124 Z2659 124),Z7436,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4642 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u70 70),Z5853,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2021,(R Z7098 u30 30),Z2021,Z2021⟩,⟨Z2870,Z7640,Z2870,Z2870⟩⟩,⟨⟨(R u8 Z360 8),Z5298,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1321 26),(R (R Z6722 u30 30) u70 70),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2214 43),Z7246,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3308 124),(R (R (R Z7740 u30 30) u64 64) u92 92),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u78 Z713 78),Z5468,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z6846 u92 92),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u113 Z2512 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3670⟩,⟨⟨Z995,Z5725,Z995,Z995⟩,⟨(R u107 Z1830 107),(R Z6941 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2688 49),(R Z7457 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5196,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1187 87),Z6182,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2052,Z7160,Z2052,Z2052⟩,⟨Z2888,(R Z7656 u30 30),Z2888,Z2888⟩⟩,⟨⟨Z455,Z5352,Z455,Z455⟩,⟨Z1397,Z6753,Z1397,Z1397⟩,⟨(R u45 Z2309 45),Z7266,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3380,(R Z7772 u30 30),Z3380,Z3380⟩⟩,⟨⟨(R Z772 u111 111),Z5495,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6873 u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7388 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3762⟩,⟨⟨Z1019,Z5754,Z1019,Z1019⟩,⟨Z1870,(R Z6971 u70 70),Z1870,Z1870⟩,⟨Z2754,(R Z7502 u92 92),Z2754,Z2754⟩,Z4352⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5247,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u8 Z1213 8),(R Z6410 u92 92),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2068 8),Z7194,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u124 Z3089 124),(R Z7684 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5378,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1489 u30 30),Z6787,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2330 45),(R (R Z7297 u16 16) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3501,(R Z7789 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5667,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1675,(R Z6903 u70 70),Z1675,Z1675⟩,⟨(R u49 Z2588 49),Z7415,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3818⟩,⟨⟨(R Z1065 u23 23),(R Z5777 u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1924 109),(R (R (R Z6992 u30 30) u70 70) u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2810 u23 23),Z7567,(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R Z4508 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R Z5821 u126 126),Z1114,Z1114⟩,⟨Z1986,(R (R Z7033 u64 64) u70 70),Z1986,Z1986⟩,⟨Z2850,(R Z7602 u30 30),Z2850,Z2850⟩⟩,⟨⟨(R u8 Z302 8),(R Z5275 u126 126),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1299,Z6646,Z1299,Z1299⟩,⟨Z2177,Z7233,Z2177,Z2177⟩,⟨(R u127 Z3246 127),Z7724,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5450,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6828 u64 64),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨Z2481,(R (R Z7334 u16 16) u30 30),Z2481,Z2481⟩,⟨Z3615,(R Z7847 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u87 Z969 87),Z5708,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1778,(R (R Z6928 u16 16) u70 70),Z1778,Z1778⟩,⟨Z2664,(R Z7443 u64 64),Z2664,Z2664⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1175 87),Z5978,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2029,Z7112,Z2029,Z2029⟩,⟨Z2876,(R Z7644 u92 92),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z369 8),(R Z5305 u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z6730 u64 64) u70 70),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u43 Z2224 43),(R Z7250 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3319,(R Z7756 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z720 78),Z5476,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u127 Z1611 127),(R Z6850 u30 30),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2517 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3684⟩,⟨⟨Z999,(R Z5730 u126 126),Z999,Z999⟩,⟨Z1850,(R Z6948 u70 70),Z1850,Z1850⟩,⟨(R u113 Z2712 113),Z7462,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5203,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1191 87),(R Z6242 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2056 8),(R Z7176 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2893,Z7667,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z489 76),Z5358,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1409 u92 92) u123 123),Z6760,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u109 Z2314 109),Z7281,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,(R Z7777 u30 30),Z3460,Z3460⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z5653,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1653,(R Z6886 u70 70),Z1653,Z1653⟩,⟨(R u113 Z2550 113),Z7398,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3767⟩,⟨⟨Z1028,(R Z5759 u126 126),Z1028,Z1028⟩,⟨Z1879,(R Z6976 u70 70),Z1879,Z1879⟩,⟨Z2772,(R (R Z7522 u30 30) u92 92),Z2772,Z2772⟩,Z4472⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5253,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1218 8),Z6442,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2080,Z7200,Z2080,Z2080⟩,⟨(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R Z7689 u92 92),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z5388 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1497,Z6794,Z1497,Z1497⟩,⟨(R u45 Z2335 45),(R Z7304 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3519,(R (R Z7793 u30 30) u64 64),Z3519,Z3519⟩⟩,⟨⟨(R u26 Z894 26),Z5675,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6907 u70 70) u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2613 113),(R Z7422 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3826⟩,⟨⟨(R u87 Z1071 87),Z5789,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1936 109),(R (R (R Z7000 u64 64) u70 70) u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u87 Z2817 87),Z7574,(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4584 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z5828,Z1128,Z1128⟩,⟨(R Z1993 u70 70),(R Z7054 u16 16),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2859,Z7628,Z2859,Z2859⟩⟩,⟨⟨(R u87 Z343 87),Z5281,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1305 u90 90),Z6694,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2202 u108 108),(R Z7237 u64 64),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7732 u64 64),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R u109 Z660 109),Z5456,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1578,Z6833,Z1578,Z1578⟩,⟨(R u49 Z2495 49),(R Z7339 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3619⟩,⟨⟨Z982,Z5712,Z982,Z982⟩,⟨Z1782,(R Z6933 u70 70),Z1782,Z1782⟩,⟨Z2670,(R Z7448 u92 92),Z2670,Z2670⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4676,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1179 87),(R Z6042 u70 70),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2043 u111 111),(R Z7138 u30 30),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2880,(R Z7648 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5317,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1360,Z6736,Z1360,Z1360⟩,⟨(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R (R Z7256 u64 64) u92 92),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123)⟩,⟨Z3328,(R Z7760 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z724,Z5483,Z724,Z724⟩,⟨(R u87 Z1615 87),(R Z6854 u30 30),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2521 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3733⟩,⟨⟨Z1003,(R Z5736 u126 126),Z1003,Z1003⟩,⟨Z1859,(R Z6960 u70 70),Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z7478 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5211,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1195 87),Z6302,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2060,(R Z7184 u16 16),Z2060,Z2060⟩,⟨(R u113 Z2937 113),Z7675,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z500 76),Z5365,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u26 Z1414 26),(R (R Z6770 u16 16) u30 30),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2322 109),Z7287,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3467,(R (R Z7781 u30 30) u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z5657,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨Z1661,(R (R Z6891 u70 70) u92 92),Z1661,Z1661⟩,⟨(R u113 Z2554 113),Z7405,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3795⟩,⟨⟨(R Z1037 u92 92),Z5764,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1887 u108 108),(R (R Z6982 u70 70) u92 92),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R Z2781 u126 126),(R Z7533 u30 30),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4488⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5259,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1223 u23 23),(R Z6490 u64 64),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R Z2097 u72 72),Z7216,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7695 u92 92),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u76 Z593 76),Z5399,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1501,Z6801,Z1501,Z1501⟩,⟨(R u109 Z2360 109),(R Z7316 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3545,Z7804,Z3545,Z3545⟩⟩,⟨⟨(R Z930 u90 90),Z5682,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1731,(R Z6913 u70 70),Z1731,Z1731⟩,⟨Z2628,Z7426,Z2628,Z2628⟩,Z3830⟩,⟨⟨(R u87 Z1084 87),Z5797,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1956,(R (R Z7004 u30 30) u70 70),Z1956,Z1956⟩,⟨(R u87 Z2823 87),(R Z7579 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4546 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1099,(R Z5805 u126 126),Z1099,Z1099⟩,⟨Z1969,(R Z7010 u70 70),Z1969,Z1969⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z7595 u92 92),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z5266 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1234 87),(R (R Z6534 u30 30) u92 92),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7223,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3179 u64 64),(R Z7700 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5413 u126 126),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1515,Z6812,Z1515,Z1515⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7325 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3572,Z7834,Z3572,Z3572⟩⟩,⟨⟨(R Z957 u23 23),Z5689,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1768,(R (R Z6919 u16 16) u70 70),Z1768,Z1768⟩,⟨(R Z2652 u60 60),(R Z7433 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4630,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1139,Z5843,Z1139,Z1139⟩,⟨Z2017,Z7076,Z2017,Z2017⟩,⟨Z2867,Z7637,Z2867,Z2867⟩⟩,⟨⟨(R u8 Z356 8),(R Z5290 u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u26 Z1315 26),(R Z6717 u70 70),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2210 43),Z7242,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7737 u30 30) u92 92),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u78 Z703 78),Z5465,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 Z1603 87),(R (R Z6839 u30 30) u92 92),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2509 113),(R Z7347 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩,⟨⟨Z992,Z5720,Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z6938 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,(R Z7454 u30 30),Z2681,Z2681⟩,Z4224⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4704 u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u87 Z1184 87),(R (R Z6066 u30 30) u70 70),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2049,Z7146,Z2049,Z2049⟩,⟨Z2885,(R Z7653 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z440 65),Z5322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z6747 u64 64),Z1381,Z1381⟩,⟨(R u45 Z2300 45),(R Z7261 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3372,(R Z7769 u30 30),Z3372,Z3372⟩⟩,⟨⟨Z752,Z5490,Z752,Z752⟩,⟨Z1630,Z6870,Z1630,Z1630⟩,⟨(R u49 Z2526 49),(R Z7379 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩,⟨⟨Z1009,(R Z5745 u126 126),Z1009,Z1009⟩,⟨Z1866,(R Z6967 u70 70),Z1866,Z1866⟩,⟨Z2748,(R Z7488 u64 64),Z2748,Z2748⟩,Z4346⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5217,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1200 87),Z6350,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2065 8),Z7191,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u124 Z2975 124),(R Z7681 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z5371 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1477,(R Z6783 u92 92),Z1477,Z1477⟩,⟨(R u109 Z2327 109),(R Z7294 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3496,(R (R Z7786 u30 30) u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5664,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1672 u92 92),(R (R Z6900 u64 64) u70 70),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2575,Z7412,Z2575,Z2575⟩,Z3813⟩,⟨⟨Z1042,(R Z5772 u126 126),Z1042,Z1042⟩,⟨(R u45 Z1905 45),(R Z6988 u70 70),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2786 u126 126),Z7552,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,Z5817,Z1107,Z1107⟩,⟨Z1980,(R Z7024 u70 70),Z1980,Z1980⟩,⟨Z2844,(R Z7599 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z263 8),Z5271,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u26 Z1255 26),(R Z6578 u30 30),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2155,(R Z7229 u30 30),Z2155,Z2155⟩,⟨(R (R Z3184 u30 30) u64 64),Z7720,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z5447,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u78 Z1548 78),Z6822,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7331 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3596,(R Z7841 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R Z962 u23 23),Z5698,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1772,(R (R Z6925 u16 16) u70 70),Z1772,Z1772⟩,⟨Z2660,Z7438,Z2660,Z2660⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4644 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u70 70),(R Z5855 u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2025,Z7101,Z2025,Z2025⟩,⟨Z2872,Z7641,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z363 8),Z5299,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1322 26),(R Z6723 u70 70),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2216 43),(R Z7247 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3309 124),(R Z7752 u92 92),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u78 Z716 78),Z5469,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u127 Z1608 127),(R (R Z6847 u64 64) u92 92),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2513 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3672⟩,⟨⟨Z996,Z5726,Z996,Z996⟩,⟨Z1833,(R Z6942 u70 70),Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R Z7458 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5197,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1188 87),Z6186,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u8 Z2053 8),(R Z7162 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2889,(R Z7657 u30 30),Z2889,Z2889⟩⟩,⟨⟨Z459,Z5353,Z459,Z459⟩,⟨Z1398,(R Z6754 u92 92),Z1398,Z1398⟩,⟨(R u45 Z2310 45),Z7268,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3392,(R Z7774 u30 30),Z3392,Z3392⟩⟩,⟨⟨(R Z773 u111 111),(R Z5497 u126 126),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6874,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7393 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3763⟩,⟨⟨Z1022,Z5755,Z1022,Z1022⟩,⟨Z1873,(R (R Z6972 u70 70) u92 92),Z1873,Z1873⟩,⟨Z2757,(R Z7503 u30 30),Z2757,Z2757⟩,(R Z4362 u126 126)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5249,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u8 Z1215 8),(R Z6414 u30 30),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2069 8),Z7195,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u124 (R (R Z3099 u108 108) u123 123) 124),(R Z7686 u64 64),(R u124 (R (R Z3099 u108 108) u123 123) 124),(R u124 (R (R Z3099 u108 108) u123 123) 124)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5380 u126 126),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R Z1490 u30 30),Z6788,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2331 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3505,(R (R Z7790 u30 30) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5668,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1676 u92 92),(R Z6904 u70 70),(R Z1676 u92 92),(R Z1676 u92 92)⟩,⟨(R u113 Z2602 113),Z7417,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3820⟩,⟨⟨Z1067,Z5779,Z1067,Z1067⟩,⟨(R u109 Z1925 109),(R (R Z6995 u70 70) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z7568 u92 92),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,Z5823,Z1122,Z1122⟩,⟨Z1990,(R (R Z7036 u64 64) u70 70),Z1990,Z1990⟩,⟨Z2852,(R Z7603 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z309 8),Z5277,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1301 u90 90),Z6654,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2178,Z7234,Z2178,Z2178⟩,⟨(R u127 Z3252 127),Z7727,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5452 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,(R Z6829 u92 92),Z1572,Z1572⟩,⟨(R (R Z2482 u108 108) u111 111),(R Z7336 u16 16),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,⟨Z3616,(R Z7851 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u87 Z979 87),Z5709,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1779,(R (R Z6929 u16 16) u70 70),Z1779,Z1779⟩,⟨(R u124 Z2665 124),(R (R Z7444 u30 30) u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4666 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1176 87),(R Z5994 u30 30),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2032,(R Z7117 u64 64),Z2032,Z2032⟩,⟨Z2877,(R Z7645 u92 92),Z2877,Z2877⟩⟩,⟨⟨(R u8 Z372 8),(R Z5308 u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R u26 Z1329 26) u30 30),(R Z6732 u16 16),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u107 Z2232 107),(R Z7251 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3320,(R Z7757 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z5477,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R u87 Z1612 87),(R Z6851 u30 30),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2518 113),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3688⟩,⟨⟨Z1000,Z5732,Z1000,Z1000⟩,⟨Z1853,(R (R Z6950 u30 30) u70 70),Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z7474,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5204,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1192 87),(R Z6246 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2057,(R Z7177 u16 16),Z2057,Z2057⟩,⟨(R u49 Z2902 49),Z7668,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z492 78),Z5359,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1410 u92 92) u123 123),Z6762,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u109 Z2315 109),(R Z7282 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,(R Z7778 u30 30),Z3462,Z3462⟩⟩,⟨⟨(R u78 Z806 78),Z5654,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1654,(R Z6887 u70 70),Z1654,Z1654⟩,⟨(R u113 Z2551 113),Z7399,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3769⟩,⟨⟨Z1031,Z5761,Z1031,Z1031⟩,⟨Z1882,(R Z6978 u70 70),Z1882,Z1882⟩,⟨Z2773,(R Z7525 u92 92),Z2773,Z2773⟩,Z4474⟩⟩,⟨⟨⟨Z194,Z5254,Z194,Z194⟩,⟨Z1219,(R Z6454 u92 92),Z1219,Z1219⟩,⟨Z2081,(R Z7201 u64 64),Z2081,Z2081⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7690 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u107 Z557 107),Z5390,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1498,(R Z6796 u92 92),Z1498,Z1498⟩,⟨(R u45 Z2337 45),(R Z7305 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3521,(R (R Z7795 u30 30) u64 64),Z3521,Z3521⟩⟩,⟨⟨Z906,Z5676,Z906,Z906⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6908 u30 30) u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),Z7423,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3827⟩,⟨⟨(R u87 Z1072 87),Z5791,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1939,(R (R Z7001 u30 30) u70 70),Z1939,Z1939⟩,⟨(R u87 Z2820 87),Z7576,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4614 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1130,(R Z5830 u126 126),Z1130,Z1130⟩,⟨(R Z1994 u70 70),(R Z7056 u16 16),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2861 u64 64),(R Z7629 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u87 Z345 87),(R Z5283 u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1306,(R Z6713 u70 70),Z1306,Z1306⟩,⟨(R Z2203 u108 108),(R Z7238 u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u127 (R (R Z3262 u111 111) u123 123) 127),(R (R Z7733 u30 30) u92 92),(R u127 (R (R Z3262 u111 111) u123 123) 127),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩⟩,⟨⟨(R u109 Z663 109),Z5458,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1584,Z6834,Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R Z7341 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620⟩,⟨⟨Z986,Z5713,Z986,Z986⟩,⟨Z1784,(R Z6934 u70 70),Z1784,Z1784⟩,⟨(R u124 Z2671 124),(R Z7449 u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4688 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1180 87),(R Z6050 u70 70),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2044 u111 111),(R Z7139 u30 30),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2881,(R Z7649 u92 92),Z2881,Z2881⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5318,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1361,(R Z6738 u92 92),Z1361,Z1361⟩,⟨(R u43 Z2243 43),(R Z7257 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3351,(R Z7763 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z746 u16 16),Z5484,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R (R Z6855 u30 30) u64 64),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨Z2522,(R (R Z7366 u16 16) u30 30),Z2522,Z2522⟩,Z3735⟩,⟨⟨Z1004,Z5738,Z1004,Z1004⟩,⟨Z1860,(R (R Z6961 u70 70) u92 92),Z1860,Z1860⟩,⟨(R u113 Z2725 113),Z7479,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1196 87),Z6306,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2061,(R Z7186 u16 16),Z2061,Z2061⟩,⟨(R Z2942 u123 123),Z7676,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u78 Z503 78),Z5366,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1415 26),(R Z6773 u16 16),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2323 109),Z7288,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,(R Z7782 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z5658,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨Z1665,(R (R Z6892 u30 30) u70 70),Z1665,Z1665⟩,⟨(R u113 Z2555 113),Z7406,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3799⟩,⟨⟨Z1038,(R Z5766 u126 126),Z1038,Z1038⟩,⟨(R Z1888 u108 108),(R (R Z6983 u30 30) u70 70),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R Z2782 u126 126),(R Z7534 u30 30),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5260,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1228 87),(R Z6494 u92 92),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2099 u72 72),(R Z7217 u92 92),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7696 u64 64) u92 92),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5401 u126 126),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1509,Z6803,Z1509,Z1509⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7319 u16 16) u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3563,Z7819,Z3563,Z3563⟩⟩,⟨⟨(R Z931 u90 90),Z5683,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1742,(R Z6915 u70 70),Z1742,Z1742⟩,⟨Z2647,Z7428,Z2647,Z2647⟩,Z3831⟩,⟨⟨Z1093,Z5798,Z1093,Z1093⟩,⟨Z1959,(R (R Z7005 u30 30) u70 70),Z1959,Z1959⟩,⟨(R u127 Z2827 127),Z7584,(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z4534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4548 u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,Z5807,Z1101,Z1101⟩,⟨Z1970,(R (R Z7021 u64 64) u70 70),Z1970,Z1970⟩,⟨Z2840,(R (R Z7596 u64 64) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z239 65),Z5268,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1236 87),(R Z6554 u92 92),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7225,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7701 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z5443,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1516,Z6818,Z1516,Z1516⟩,⟨Z2435,(R Z7327 u16 16),Z2435,Z2435⟩,⟨Z3589,(R Z7836 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z958 u23 23),(R Z5691 u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1769,(R (R Z6920 u16 16) u70 70),Z1769,Z1769⟩,⟨(R Z2653 u60 60),(R Z7434 u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1142 u70 70),(R Z5845 u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2018,(R Z7086 u30 30),Z2018,Z2018⟩,⟨Z2868,Z7638,Z2868,Z2868⟩⟩,⟨⟨(R u8 Z357 8),Z5293,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u26 Z1316 26),(R Z6719 u70 70),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2212 43),Z7243,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u127 Z3299 127),(R (R Z7738 u30 30) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u78 Z709 78),Z5466,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u127 Z1605 127),(R Z6842 u92 92),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2510 113),(R Z7349 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩,⟨⟨Z993,Z5721,Z993,Z993⟩,⟨(R u107 Z1827 107),(R Z6939 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R Z7455 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4228⟩⟩,⟨⟨⟨Z88,(R Z4716 u126 126),Z88,Z88⟩,⟨(R u87 Z1185 87),(R Z6094 u70 70),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2050,Z7158,Z2050,Z2050⟩,⟨Z2886,(R Z7654 u30 30),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z446 65),Z5323,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z6751,Z1382,Z1382⟩,⟨(R u45 Z2301 45),(R Z7263 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3375,(R Z7770 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z755,(R Z5492 u126 126),Z755,Z755⟩,⟨(R (R Z1646 u16 16) u30 30),Z6871,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2527 49),(R Z7386 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3760⟩,⟨⟨Z1016,(R Z5748 u126 126),Z1016,Z1016⟩,⟨Z1867,(R Z6969 u70 70),Z1867,Z1867⟩,⟨Z2749,(R Z7492 u30 30),Z2749,Z2749⟩,Z4348⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5218,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1201,Z6402,Z1201,Z1201⟩,⟨Z2066,(R Z7192 u92 92),Z2066,Z2066⟩,⟨(R u124 Z2986 124),Z7682,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5376,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1487 u30 30),(R Z6784 u30 30),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7295 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3498,(R Z7787 u30 30),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5665,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1673 u92 92),(R (R Z6901 u16 16) u70 70),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u49 Z2576 49),(R Z7413 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3816⟩,⟨⟨(R Z1063 u23 23),Z5774,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1913,(R Z6990 u70 70),Z1913,Z1913⟩,⟨Z2787,Z7557,Z2787,Z2787⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4565,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,Z5818,Z1108,Z1108⟩,⟨Z1981,(R (R Z7026 u64 64) u70 70),Z1981,Z1981⟩,⟨Z2846,(R Z7600 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R Z272 u14 14),Z5272,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1293,(R Z6586 u30 30),Z1293,Z1293⟩,⟨Z2175,Z7231,Z2175,Z2175⟩,⟨(R u127 Z3239 127),Z7721,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5448,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1553 78),Z6823,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7332 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3613,(R Z7842 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u87 Z967 87),(R Z5700 u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1773,(R (R Z6926 u16 16) u70 70),Z1773,Z1773⟩,⟨(R u124 Z2662 124),Z7440,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4652,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1146 u70 70),(R Z5858 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2026,(R Z7108 u92 92),Z2026,Z2026⟩,⟨Z2873,(R Z7642 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z365 8),(R Z5301 u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1323 26),(R Z6724 u70 70),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2218 43),(R (R Z7248 u30 30) u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3317,(R Z7754 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R Z5471 u126 126),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R u87 Z1609 87),(R Z6848 u30 30),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2515 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3679⟩,⟨⟨Z997,Z5727,Z997,Z997⟩,⟨Z1837,(R Z6944 u70 70),Z1837,Z1837⟩,⟨(R u49 Z2700 49),(R Z7459 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5198,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1189 87),Z6206,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2054,(R Z7173 u16 16),Z2054,Z2054⟩,⟨Z2891,(R Z7658 u30 30),Z2891,Z2891⟩⟩,⟨⟨(R u26 Z469 26),Z5356,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1400,(R Z6755 u30 30),Z1400,Z1400⟩,⟨(R u45 Z2311 45),Z7274,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3395,(R (R Z7775 u30 30) u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z774 u111 111),Z5499,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6875,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3764⟩,⟨⟨Z1025,Z5756,Z1025,Z1025⟩,⟨Z1875,(R (R Z6973 u30 30) u70 70),Z1875,Z1875⟩,⟨Z2764,Z7507,Z2764,Z2764⟩,(R Z4364 u126 126)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5250,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1216,Z6422,Z1216,Z1216⟩,⟨Z2076,Z7196,Z2076,Z2076⟩,⟨(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R Z7687 u64 64),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u107 Z551 107),Z5382,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1493,Z6790,Z1493,Z1493⟩,⟨(R u45 Z2332 45),(R Z7301 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3506,(R Z7791 u30 30),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5670 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1677 u92 92),(R Z6905 u70 70),(R Z1677 u92 92),(R Z1677 u92 92)⟩,⟨(R u113 Z2604 113),Z7419,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3821⟩,⟨⟨(R Z1068 u23 23),(R Z5781 u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1930 109),(R (R Z6997 u70 70) u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z7569 u30 30),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,Z5824,Z1125,Z1125⟩,⟨(R Z1991 u70 70),Z7049,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2853,(R (R Z7604 u30 30) u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z340 87),Z5278,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1302 u90 90),Z6658,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2200,Z7235,Z2200,Z2200⟩,⟨(R u127 (R (R Z3258 u111 111) u123 123) 127),Z7728,(R u127 (R (R Z3258 u111 111) u123 123) 127),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩⟩,⟨⟨(R u109 Z657 109),Z5454,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,(R Z6830 u30 30),Z1573,Z1573⟩,⟨(R (R Z2484 u108 108) u111 111),(R Z7337 u16 16),(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3617⟩,⟨⟨(R u87 Z980 87),Z5710,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1780,(R (R Z6930 u16 16) u70 70),Z1780,Z1780⟩,⟨(R u124 Z2668 124),(R Z7445 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4668 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1177 87),Z6006,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2038,Z7124,Z2038,Z2038⟩,⟨Z2878,(R Z7646 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5315,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R u26 Z1330 26) u30 30),Z6733,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2234 107),(R Z7253 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3322,(R (R Z7758 u64 64) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z5479 u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u127 (R u87 Z1613 87) 127),(R Z6852 u30 30),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u113 Z2519 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3708⟩,⟨⟨Z1001,Z5733,Z1001,Z1001⟩,⟨Z1856,(R Z6953 u70 70),Z1856,Z1856⟩,⟨(R u113 Z2714 113),Z7475,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5206 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1193 87),(R (R Z6258 u16 16) u30 30),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2058 8),(R (R Z7178 u16 16) u92 92),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u113 Z2924 113),Z7673,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z5361 u126 126),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R (R Z1411 u92 92) u123 123),(R Z6766 u16 16),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u109 Z2316 109),Z7283,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,(R Z7779 u30 30),Z3464,Z3464⟩⟩,⟨⟨(R u78 Z807 78),Z5655,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1655,(R Z6888 u70 70),Z1655,Z1655⟩,⟨(R u113 Z2552 113),(R Z7401 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3793⟩,⟨⟨Z1034,Z5762,Z1034,Z1034⟩,⟨(R Z1884 u108 108),(R Z6980 u70 70),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2776,(R Z7526 u92 92),Z2776,Z2776⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5256 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1220 8),(R Z6458 u30 30),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2087,Z7203,Z2087,Z2087⟩,⟨Z3105,(R Z7691 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z558 107),Z5391,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1499,(R Z6797 u30 30),Z1499,Z1499⟩,⟨(R u109 Z2357 109),(R (R Z7306 u16 16) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3524,(R (R Z7796 u30 30) u64 64),Z3524,Z3524⟩⟩,⟨⟨Z921,(R Z5678 u126 126),Z921,Z921⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6910 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7424 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3828⟩,⟨⟨(R u87 Z1082 87),Z5792,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1943,(R (R Z7002 u30 30) u70 70),Z1943,Z1943⟩,⟨(R u127 Z2821 127),(R Z7577 u64 64),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4616 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,(R Z5833 u126 126),Z1132,Z1132⟩,⟨(R Z1995 u70 70),(R Z7057 u16 16),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2864 u64 64),(R Z7633 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u87 Z346 87),Z5286,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1309 26),(R Z6714 u70 70),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2204 u108 108),(R Z7239 u30 30),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),(R (R Z7734 u30 30) u92 92),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩,⟨⟨(R u109 Z664 109),Z5459,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1599,Z6835,Z1599,Z1599⟩,⟨(R u113 Z2506 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩,⟨⟨Z989,(R Z5715 u126 126),Z989,Z989⟩,⟨(R u43 Z1789 43),(R Z6935 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2672 124),(R Z7451 u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4694,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1181 87),(R Z6054 u70 70),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2046 u111 111),(R Z7140 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2882,(R Z7650 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z406,Z5319,Z406,Z406⟩,⟨Z1362,(R Z6739 u30 30),Z1362,Z1362⟩,⟨(R u43 Z2244 43),(R Z7258 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3352,(R Z7764 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z747 u16 16),(R Z5486 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 Z1617 127),Z6857,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2523 49),(R (R Z7367 u16 16) u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3739⟩,⟨⟨Z1005,Z5739,Z1005,Z1005⟩,⟨Z1862,(R (R Z6962 u30 30) u70 70),Z1862,Z1862⟩,⟨(R u113 Z2726 113),Z7480,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4332⟩⟩,⟨⟨⟨Z139,Z5213,Z139,Z139⟩,⟨(R u87 Z1197 87),(R Z6310 u92 92),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2062 8),(R (R Z7187 u16 16) u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2946,(R Z7677 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z512,Z5367,Z512,Z512⟩,⟨Z1418,(R Z6775 u16 16),Z1418,Z1418⟩,⟨(R u109 Z2324 109),(R Z7289 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R Z7783 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z819 78),Z5659,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1666,(R Z6893 u70 70),Z1666,Z1666⟩,⟨(R u113 Z2556 113),Z7408,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3800⟩,⟨⟨(R Z1039 u92 92),Z5768,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1889 u108 108),(R Z6985 u70 70),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2783,(R Z7535 u30 30),Z2783,Z2783⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5262,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1229 87),Z6506,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2100 u72 72),(R Z7218 u30 30),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7697 u30 30),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u76 Z602 76),Z5404,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1510,(R Z6805 u64 64),Z1510,Z1510⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7320 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3564,(R Z7822 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z932,(R Z5685 u126 126),Z932,Z932⟩,⟨Z1754,(R (R Z6916 u64 64) u70 70),Z1754,Z1754⟩,⟨(R Z2649 u60 60),Z7429,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3854⟩,⟨⟨Z1095,(R Z5800 u126 126),Z1095,Z1095⟩,⟨Z1962,(R (R Z7006 u30 30) u70 70),Z1962,Z1962⟩,⟨(R u127 (R u87 Z2828 87) 127),Z7586,(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩,Z4536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28096 ok28096)
