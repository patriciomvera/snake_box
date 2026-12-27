import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s40116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816703) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 86871619387416) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581247) (lf 8855337980866691924032) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 12751847438) (lf 794719) (lf 794719))) (node (node (lf 9740205152083657170948) (lf 3244337) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 129205167038635) (lf 1144001175226662940) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772262603) (lf 1004380791356112904) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 104464745103398) (lf 15638257863) (lf 15638257863))) (node (node (lf 1712265) (lf 3309923) (lf 1712265) (lf 1712265)) (node (lf 133602810945683) (lf 9297915704756752678942) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192777) (lf 950360687451242532) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127393965) (lf 15973466222) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12416393367) (lf 864790095440904244) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813353) (lf 98967589650476) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827015) (lf 130856850538606) (lf 1827015) (lf 1827015)) (lf 68727329300533))) (node (node (node (lf 1335443) (lf 139654890127552) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 98966247473176) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111478853765) (lf 138551351017536) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843409) (lf 9932505108) (lf 1843409) (lf 1843409))) (node (node (lf 7379454317793297612932) (lf 3522875) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 1080958476085461020) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 950337596096102412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 114360618450986) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46731190542357) (lf 3195253) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864357) (lf 8855274911780210950174) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 116011228774438) (lf 15101206733) (lf 15101206733)) (lf 140203907735783)) (node (node (lf 10671579275) (lf 1135014321366990912) (lf 10671579275) (lf 10671579275)) (node (lf 101717107875993) (lf 131952938975276) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 8707601867903835865096) (lf 14564368537) (lf 14564368537)) (lf 1135041811574325428))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 9371810764144247308312) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503843527) (lf 8855365009061525962828) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 747687701318516772) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 3424585) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485351) (lf 1135009369000722460) (lf 7449485351) (lf 7449485351)) (node (lf 8117504253868195217548) (lf 1071979316256817164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 13153894448) (lf 15906726091) (lf 15906726091))) (node (node (lf 810731505810817156) (lf 3506559) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319124) (lf 94569274638376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510599237829) (lf 116012436029488) (lf 121510599237829) (lf 121510599237829)) (lf 62129856913457)) (node (node (lf 1288081172555022350) (lf 15033983072) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 105015911211163) (lf 123157382692916) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810643) (lf 6789068428839538032652) (lf 1810643) (lf 1810643)) (lf 8523833451))) (node (node (node (lf 10134610055) (lf 3359007) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335497) (lf 123155503644696) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035271) (lf 139651802185806) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 8707691955289546227748) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671480971) (lf 3424599) (lf 10671480971) (lf 10671480971)) (node (lf 62125695672361) (lf 1080980466318344220) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405532684431) (lf 1071979316391034894) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016382146554406048989228) (lf 134152364916786) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671546515) (lf 548892) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091735) (lf 105564391079976) (lf 105015777091735) (lf 105015777091735)) (node (lf 729111) (lf 14966882372) (lf 729111) (lf 729111)) (lf 16175177961)) (node (node (lf 303139) (lf 819738698689249304) (lf 303139) (lf 303139)) (node (lf 140200551866527) (lf 138550679928886) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 107761535320076) (lf 6510321741) (lf 6510321741)) (lf 1711436586065756252)))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 9297915701458217795608) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 9298077853035035983936) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 130851414065166) (lf 1843423) (lf 1843423))) (node (node (lf 92919001325703) (lf 3326259) (lf 92919001325703) (lf 92919001325703)) (node (lf 1053936882281627786) (lf 900812289282998300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246155) (lf 1004396184519131144) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 8560118003799113007142) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 8855211861385427648542) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178595533) (lf 116011228758052) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007368015970476) (lf 129755526299716) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12416393353) (lf 12215148598) (lf 12416393353) (lf 12416393353)) (node (lf 31339772715033) (lf 100067101294636) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 1098994321514725456) (lf 1630359) (lf 1630359)) (lf 139104664576213))) (node (node (node (lf 872488965) (lf 3162371) (lf 872488965) (lf 872488965)) (node (lf 1035927981128999074) (lf 9297978751853001097240) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125908377182341) (lf 8855355999663247949896) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 1098959680723877908) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 864790088797028380) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 950350790235832332) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 134151828045866) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 29139004465157) (lf 3219847) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740197) (lf 112160789856286) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 1062965521677123622) (lf 16174948553) (lf 16174948553)) (lf 140203773452495)) (node (node (lf 837756402512576650) (lf 927853686511222860) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864792845495992488) (lf 100067638165556) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1008925627771322520) (lf 828737101985349640) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 8523800631))) (node (node (node (lf 11074183301) (lf 3227925) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 123158993305676) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 8560036937906308562980) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988683) (lf 3408207) (lf 11610988683) (lf 11610988683)) (node (lf 7449403407) (lf 918844280247222300) (lf 7449403407) (lf 7449403407)) (node (lf 8707854109071898083468) (lf 1004392886386851854) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 15972810800) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087049461892) (lf 10201096216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 7084369471799921393704) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 134154579509296) (lf 134704738771093) (lf 134704738771093)) (lf 62129722499121)) (node (node (lf 12819095695) (lf 16107724912) (lf 12819095695) (lf 12819095695)) (node (lf 1126004372998078634) (lf 139650057355316) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827019) (lf 90169349013516) (lf 1827019) (lf 1827019)) (lf 16980599019))) (node (node (node (lf 13356032135) (lf 3490079) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 9372026936926361485336) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 138552693194836) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 114360215797796) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892837519) (lf 3490139) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 15033171996) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 950360686377500692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 129754720993336) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282159239) (lf 10603749406) (lf 12282159239) (lf 12282159239)) (node (lf 105015642841255) (lf 7822338313941447966760) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 15570985064) (lf 974919) (lf 974919)) (lf 1085498367919587536)) (node (node (lf 1351843) (lf 954846689523630104) (lf 1351843) (lf 1351843)) (node (lf 9371810785588751548574) (lf 109963645616186) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8389369941) (lf 130851279847436) (lf 8389369941) (lf 8389369941)) (lf 16980599021)))) (node (node (node (node (lf 1597573) (lf 17114734817) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 8855211858086892765208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 9298086860234290741312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 747678905225494548) (lf 1843297) (lf 1843297))) (node (node (lf 11342520453) (lf 3424567) (lf 11342520453) (lf 11342520453)) (node (lf 26941055131685) (lf 11274616860) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1004403881100640264) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 11408900138) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 3244397) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 7527082316872943042590) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 1062965521542905892) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 129757942218856) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080612379) (lf 12482723875) (lf 2080612379) (lf 2080612379)) (node (lf 35737953443865) (lf 7600977387255553949740) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 1099005866588143720) (lf 6510288981) (lf 6510288981)) (lf 139104664461493))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 9371783742546483036184) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 113263120072776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 12751896596) (lf 1876131) (lf 1876131))) (node (node (lf 10403045515) (lf 3547567) (lf 10403045515) (lf 10403045515)) (node (lf 1062944631225090188) (lf 1135006070465789980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 14161117196) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110232232) (lf 1098976173398310960) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 9371900839435329765406) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728707) (lf 122608298573866) (lf 1728707) (lf 1728707)) (lf 1144046262788374734)) (node (node (lf 1279072873654468628) (lf 13826023502) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1531963) (lf 105565196386356) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 101164197019656) (lf 761883) (lf 761883)) (lf 17114783975))) (node (node (node (lf 1105927) (lf 3424537) (lf 1105927) (lf 1105927)) (node (lf 31339370061833) (lf 9298077831044803428376) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259970569) (lf 8855392031758801862734) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 11006246948) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758472325) (lf 3293521) (lf 13758472325) (lf 13758472325)) (node (lf 1360147563424301070) (lf 13422362652) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 100948774286038799349235726) (lf 1004403881503293454) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 130854635290672) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 92369915805724) (lf 3691192343) (lf 3691192343)) (node (lf 11437512781245968695318) (lf 8264961092519480180776) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9003002018649834406084) (lf 14966784056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13577312605488510795824)) (node (node (lf 15100797081) (lf 17046986878) (lf 15100797081) (lf 15100797081)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 828739301008605196) (lf 2056403) (lf 2056403)) (lf 17114816699))) (node (node (node (lf 40133852209159) (lf 3227941) (lf 40133852209159) (lf 40133852209159)) (node (lf 1044936279962468516) (lf 756691601501437980) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7969930299079227113608) (lf 139653010145376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 134151425392676) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171597) (lf 3408225) (lf 1171597) (lf 1171597)) (node (lf 92484965266054652776169490) (lf 1135039055815114780) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412365) (lf 116011228626964) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 8560226100085774745656) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330428896601853558792) (lf 864783498371137576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 8855364989270316662824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 15973638254) (lf 1777875) (lf 1777875)) (lf 16443662515)) (node (node (lf 1351717) (lf 1134990677302804504) (lf 1351717) (lf 1351717)) (node (lf 175926222979120) (lf 8855446063959214129210) (lf 175926222979120) (lf 175926222979120)) (node (lf 8389369885) (lf 90169483231246) (lf 8389369885) (lf 8389369885)) (lf 16980484317)))) (node (node (node (node (lf 1597575) (lf 16980517057) (lf 1597575) (lf 1597575)) (node (lf 3691323431) (lf 7379508360984463310872) (lf 3691323431) (lf 3691323431)) (node (lf 117111747322053) (lf 8855446067257749012544) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 93468420816916) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11342651529) (lf 3309881) (lf 11342651529) (lf 11342651529)) (node (lf 59926403964965) (lf 837764092583575580) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 122608298295304) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960348811304) (lf 101166478721066) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 29138736029715) (lf 3457393) (lf 29138736029715) (lf 29138736029715)) (node (lf 29140480991253) (lf 98966650126366) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 122606686961702) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 1062963874020294736) (lf 8523735143) (lf 8523735143))) (node (node (lf 2080595987) (lf 12885426211) (lf 2080595987) (lf 2080595987)) (node (lf 101717107974313) (lf 8855392013067104190508) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288921) (lf 6125057697579801018376) (lf 6510288921) (lf 6510288921)) (lf 1135041812513980596))) (node (node (node (lf 4630814725) (lf 3178761) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 7822284261949826400280) (lf 31339370061863) (lf 31339370061863)) (node (lf 98531217785703672605851654) (lf 131954818023496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 134150351650836) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 3288686631) (lf 1008906378532012060) (lf 3288686631) (lf 3288686631)) (node (lf 121509793800333) (lf 1004417075508805644) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742763) (lf 1044936275599491120) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 9298239963929923944478) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1728560) (lf 64327135043605) (lf 64327135043605)) (lf 62129856946281)) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 1414197357163397146) (lf 8265069185507607035956) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 614427) (lf 114358336749576) (lf 614427) (lf 614427)) (lf 2056315))) (node (node (node (lf 9597689991) (lf 3440925) (lf 9597689991) (lf 9597689991)) (node (lf 89462576903014139050622984) (lf 8855392002071987912728) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135754527527676485877768) (lf 9371954909019137376334) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 6789203550022498926628) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3473749) (lf 1171471) (lf 1171471)) (node (lf 4362477609) (lf 1144026463994478620) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967751) (lf 122608298344462) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 8707691962986127622194) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893331) (lf 107214463729692) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091763) (lf 7379562412976084877352) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 1728702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175194349)) (node (node (lf 1581209) (lf 711652306021744664) (lf 1581209) (lf 1581209)) (node (lf 106115691372703) (lf 116560447045686) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056347) (lf 9002812825677532119052) (lf 2056347) (lf 2056347)) (lf 2072701))) (node (node (node (lf 9740205143286557491204) (lf 3424553) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 837756396002066460) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 9372081028500401651824) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 8781713118765142343716) (lf 7449927719) (lf 7449927719))) (node (node (lf 1712271) (lf 3514795) (lf 1712271) (lf 1712271)) (node (lf 100617462112403) (lf 1144052852273938460) (lf 100617462112403) (lf 100617462112403)) (node (lf 62128917192783) (lf 1071972719723921428) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 8781713129760258621496) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330573028832560971784) (lf 1134999476013858856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651826838) (lf 131952670539816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 122609506697296) (lf 1777815) (lf 1777815)) (lf 2007157)) (node (node (lf 88255274378863047984037892) (lf 6715326495137909162008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926222979120) (lf 139650460008506) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 9529851918) (lf 14832804045) (lf 14832804045)) (lf 1720444884832075870))))) (node (node (node (node (node (lf 90117) (lf 17114783983) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 9297870665461944008728) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581241) (lf 109964048269376) (lf 1581241) (lf 1581241)) (node (lf 778319) (lf 114358739402766) (lf 778319) (lf 778319))) (node (node (lf 10268778631) (lf 3309873) (lf 10268778631) (lf 10268778631)) (node (lf 129205167022219) (lf 810740295393411100) (lf 129205167022219) (lf 129205167022219)) (node (lf 13758980235) (lf 950340894362599432) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 936839987327270950) (lf 15638257831) (lf 15638257831))) (node (node (lf 114358739894408) (lf 3342691) (lf 114358739894408) (lf 114358739894408)) (node (lf 102816619585683) (lf 6641602572536254922782) (lf 102816619585683) (lf 102816619585683)) (node (lf 12396716473473078771788) (lf 1004403882979688484) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9298240007368016167116) (lf 16376119412) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268876937) (lf 12080930868) (lf 10268876937) (lf 10268876937)) (node (lf 31339772813337) (lf 9371756731943835041836) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023647) (lf 1044951125986181200) (lf 2023647) (lf 2023647)) (lf 68727329169461))) (node (node (node (lf 1597587) (lf 139654889996480) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 9297969744653746339864) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377247941) (lf 139650862661696) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 936830091722620948) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3350935) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 11543085084) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 1004380791624548364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388489) (lf 127554758180906) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29138736029701) (lf 3252619) (lf 29138736029701) (lf 29138736029701)) (node (lf 64325255864341) (lf 102265185058846) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948557) (lf 122608298541094) (lf 16174948557) (lf 16174948557)) (lf 132507192058063)) (node (node (lf 12550660251) (lf 918844288233209928) (lf 12550660251) (lf 12550660251)) (node (lf 106115288703145) (lf 138550008840236) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272265) (lf 747672308155727880) (lf 15101272265) (lf 15101272265)) (lf 2023543))) (node (node (node (lf 10000375941) (lf 3195149) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 7600959361861928157208) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 113263388508236) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 6789149506826970382372) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121270128132100) (lf 3391821) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449485327) (lf 1144016568389681180) (lf 7449485327) (lf 7449485327)) (node (lf 8707800064226900869260) (lf 1098994316951322636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 13959299120) (lf 15906726059) (lf 15906726059))) (node (node (lf 954846693886673028) (lf 3539327) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002839869819446395028) (lf 8264952085320225423400) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007239381) (lf 127557509644336) (lf 134705007239381) (lf 134705007239381)) (lf 62129856716849)) (node (node (lf 10671579279) (lf 16107044899) (lf 10671579279) (lf 10671579279)) (node (lf 102816351084699) (lf 9298167918430513791028) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 81373255860236) (lf 1810635) (lf 1810635)) (lf 8523833403))) (node (node (node (lf 11208351879) (lf 3408159) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 9371954879332323426328) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 9372081009808703979598) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 9002839860469435924516) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892706443) (lf 3359067) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446957) (lf 14227767324) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125297862) (lf 950349691261059092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 12752191544) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12282159251) (lf 1597468) (lf 12282159251) (lf 12282159251)) (node (lf 135802505339063) (lf 7600959370658021179432) (lf 135802505339063) (lf 135802505339063)) (node (lf 680007) (lf 13959323728) (lf 680007) (lf 680007)) (lf 132507057856721)) (node (node (lf 319523) (lf 837753097467166744) (lf 319523) (lf 319523)) (node (lf 140200551833759) (lf 139650191573046) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389402717) (lf 114358605185036) (lf 8389402717) (lf 8389402717)) (lf 1711436586065690716)))) (node (node (node (node (lf 1138821) (lf 17114833137) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 6641602569237720039448) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 1062953975194419214) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370119) (lf 3424565) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633913990596238000266) (lf 927833887449874460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 116007603929096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 12752044070) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403094675) (lf 3342697) (lf 10403094675) (lf 10403094675)) (node (lf 8929043885775664726162) (lf 94568603549726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027448525) (lf 122608298524708) (lf 14027448525) (lf 14027448525)) (node (lf 9298226494919463764140) (lf 127557308317776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14563877001) (lf 12214362166) (lf 14563877001) (lf 14563877001)) (node (lf 35737953542185) (lf 102266124582956) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023575) (lf 1062977069569114216) (lf 2023575) (lf 2023575)) (lf 139104664576181))) (node (node (node (lf 1409359877) (lf 3195139) (lf 1409359877) (lf 1409359877)) (node (lf 1035920284480454790) (lf 7084387477402337886232) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172896167502018) (lf 112163608428616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 97866467393556) (lf 1925349) (lf 1925349))) (node (node (lf 10403029131) (lf 3473729) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 1008905279020367900) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1004393985764278284) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 828760191729549360) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46731190509573) (lf 3375485) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740181) (lf 113260301500446) (lf 101716973740181) (lf 101716973740181)) (node (lf 16175079633) (lf 1004403883382341674) (lf 16175079633) (lf 16175079633)) (lf 9372026984762366017742)) (node (node (lf 15944730714125) (lf 13690830883) (lf 15944730714125) (lf 15944730714125)) (node (lf 864792845495992472) (lf 7084387492795500675124) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761939) (lf 9127198728) (lf 761939) (lf 761939)) (lf 7986798647))) (node (node (node (lf 13221666949) (lf 3293461) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 7600977376260437671960) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 131955086458956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 93469494558756) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758472331) (lf 3457359) (lf 13758472331) (lf 13758472331)) (node (lf 1360147563826987046) (lf 927851479636181020) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 1695823) (lf 1004393985898496014) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 16375513136) (lf 16846250155) (lf 16846250155))) (node (node (lf 954862087250813060) (lf 13087473688) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772796967) (lf 7379517376979811090472) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 14161428530) (lf 121510330671253) (lf 121510330671253)) (lf 62129454063665)) (node (node (lf 8191210140077751713934) (lf 16912769148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004372998078618) (lf 102266795671606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056415) (lf 8707601870102859120652) (lf 2056415) (lf 2056415)) (lf 16980598971))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 138548666662936) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 139652204838996) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 127554355527716) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124955787) (lf 3539291) (lf 113810124955787) (lf 113810124955787)) (node (lf 32439284441139) (lf 1135030259721961500) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 1004403881905946644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 130854232637496) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6715326495144419672198) (lf 13087522846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 112161460944936) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 15571083368) (lf 581655) (lf 581655)) (lf 7852679219)) (node (node (lf 1368227) (lf 1008889885857382424) (lf 1368227) (lf 1368227)) (node (lf 1144019871287689374) (lf 112162668904506) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6241820701) (lf 134149814779916) (lf 6241820701) (lf 6241820701)) (lf 139105067245805)))) (node (node (node (node (lf 1138823) (lf 17114734785) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 94568200896536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 9371873836529263165504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 765693303735009300) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13490004101) (lf 3506487) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 1134999473395925020) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710733) (lf 14161084424) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129453998121) (lf 104465013538858) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 7600869293167915466782) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353743) (lf 1071972720797663268) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523751535) (lf 130857453863016) (lf 8523751535) (lf 8523751535))) (node (node (lf 1946378259) (lf 12483584058) (lf 1946378259) (lf 1946378259)) (node (lf 11511056563710617616408) (lf 112161729380396) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 5973385289) (lf 1071986467847127148) (lf 5973385289) (lf 5973385289)) (lf 139104664330421))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 7379562404179991855128) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 116561655005256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 114359142055956) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3178821) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303820) (lf 1144013269854748700) (lf 129753983303820) (lf 129753983303820)) (node (lf 130306960662733) (lf 14966423564) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080992018976014504) (lf 12348489776) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 99516071190675) (lf 3506557) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 123155906297886) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 1071979318270083114) (lf 1990867) (lf 1990867)) (lf 1144046262788341966)) (node (node (lf 1279072873654468620) (lf 14227767331) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1414162721943142426) (lf 109963242962996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1007699) (lf 8560117987306438590472) (lf 1007699) (lf 1007699)) (lf 17114783927))) (node (node (node (lf 1006706695) (lf 3522841) (lf 1006706695) (lf 1006706695)) (node (lf 57728186064937) (lf 7822347312344609701912) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 116562057658446) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 936838887815643172) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734477) (lf 3375445) (lf 13758734477) (lf 13758734477)) (node (lf 3288703017) (lf 1144024264971190300) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465358) (lf 14161133582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792478797) (lf 1044949469739221040) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080563219) (lf 107213658325020) (lf 2080563219) (lf 2080563219)) (node (lf 93696104703966975552176150) (lf 100066832859176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 1044957721445335096) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13577312605488242360368)) (node (node (lf 1581215) (lf 17046683715) (lf 1581215) (lf 1581215)) (node (lf 106115691405495) (lf 109963377180726) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 9395634188) (lf 1728667) (lf 1728667)) (lf 16846315707))) (node (node (node (lf 40133852209157) (lf 3309861) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044928033423917192) (lf 774706000279355420) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 9372081019704308629600) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 8707745998485074772004) (lf 1892455) (lf 1892455))) (node (node (lf 14026924173) (lf 3440993) (lf 14026924173) (lf 14026924173)) (node (lf 92487031301390908245950482) (lf 1144046255204073500) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843434573) (lf 950367283447365652) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 8707800052675719594040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330573011789929414664) (lf 878307491728326696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 113260972589096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 15973736558) (lf 1827033) (lf 1827033)) (lf 16577880243)) (node (node (lf 29140078370853) (lf 1143997876691763224) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926222979120) (lf 123157785346106) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305045) (lf 7674584203072756809742) (lf 15101305045) (lf 15101305045)) (lf 1139548161054703836)))) (node (node (node (node (lf 1204363) (lf 16980385985) (lf 1204363) (lf 1204363)) (node (lf 6912663591) (lf 7527082313574408159256) (lf 6912663591) (lf 6912663591)) (node (lf 125907840344261) (lf 123158187999296) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 9002776801278559600660) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13490135177) (lf 3359035) (lf 13490135177) (lf 13490135177)) (node (lf 59926403964941) (lf 900814488306286620) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 1004410478170505224) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960214593576) (lf 9002839863767970807850) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412517) (lf 9297969747952281223198) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 1004403883113906214) (lf 132505178579145) (lf 132505178579145)) (lf 8523735119)) (node (node (lf 2080595979) (lf 12886237248) (lf 2080595979) (lf 2080595979)) (node (lf 101717107974297) (lf 116559775957036) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973286937) (lf 738665108900970504) (lf 5973286937) (lf 5973286937)) (lf 1135041812513849524))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 8265006119719660945432) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893181639) (lf 138551887888456) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 936853186030469140) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288686607) (lf 12214255644) (lf 3288686607) (lf 3288686607)) (node (lf 130305886822541) (lf 1044951121422778380) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960523) (lf 1062950674377408560) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108257235077) (lf 3408255) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 9372026940224896368670) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1826864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856946257)) (node (node (lf 10551960965571011592206) (lf 15033172003) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11585104749883086422042) (lf 113261777895476) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 127552476479496) (lf 1007643) (lf 1007643)) (lf 8523849851))) (node (node (node (lf 10134560903) (lf 3473693) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335525) (lf 116558433779736) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 131955220676686) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 97867541135396) (lf 6778560549) (lf 6778560549))) (node (node (lf 2080497675) (lf 3490133) (lf 2080497675) (lf 2080497675)) (node (lf 7583703081) (lf 1008919572671741980) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 950367283044712462) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722466349) (lf 12752142386) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671562903) (lf 112163272884252) (lf 10671562903) (lf 10671562903)) (node (lf 101717107957927) (lf 7527136365566029725736) (lf 101717107957927) (lf 101717107957927)) (node (lf 729171) (lf 1827006) (lf 729171) (lf 729171)) (lf 132507192107217)) (node (node (lf 1843353) (lf 756688302966538264) (lf 1843353) (lf 1843353)) (node (lf 140200686117047) (lf 9371900852629469298742) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 101164465455116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 68727732084845))) (node (node (node (lf 9740205152082650513412) (lf 3359023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3959791659) (lf 1080950779503951900) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 139654889193596) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 93469628776486) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155209) (lf 3539297) (lf 1155209) (lf 1155209)) (node (lf 133602945179827) (lf 6641584558137745408030) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395977) (lf 1004393987374891044) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 13154893892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268893333) (lf 1135014319756378152) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 138549740404776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 127558315655272) (lf 1728711) (lf 1728711)) (lf 68727329415253)) (node (node (lf 88255274414891845003001860) (lf 6862900447727854010392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926222979120) (lf 7527172407557188288576) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980353237) (lf 104463134490638) (lf 16980353237) (lf 16980353237)) (lf 1720444884563640414))))) (node (node (node (node (node (lf 90119) (lf 17114783935) (lf 90119) (lf 90119)) (node (lf 99517145063557) (lf 6641584554839210524696) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 8855355995265201438784) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 127552879132686) (lf 1040479) (lf 1040479))) (node (node (lf 11342520455) (lf 3162419) (lf 11342520455) (lf 11342520455)) (node (lf 837764100167843978) (lf 819747494782369820) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772278987) (lf 1004392885984198664) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 1044926379994775590) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422724115) (lf 3211625) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 7527046288075924013086) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 14161313828) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167084) (lf 114362363281476) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12416393365) (lf 13087703092) (lf 12416393365) (lf 12416393365)) (node (lf 35737953558569) (lf 7527091331768779194412) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826967) (lf 1062965524495695952) (lf 1826967) (lf 1826967)) (lf 13724936101522781798452))) (node (node (node (lf 7158066364012550996100) (lf 139654084690112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 7527091320773662916632) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 7600977402648716738632) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 1044916484390125588) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3375425) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 1144008871808172060) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 950340894631034892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388457) (lf 129753781469226) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46730922074117) (lf 3449251) (lf 46730922074117) (lf 46730922074117)) (node (lf 64324987297813) (lf 105563719991326) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353737) (lf 1044951123167608870) (lf 132506252353737) (lf 132506252353737)) (lf 140203907735759)) (node (node (lf 12550627475) (lf 927851487487967304) (lf 12550627475) (lf 12550627475)) (node (lf 106115288703129) (lf 139649520484396) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272217) (lf 6789149491433807593480) (lf 15101272217) (lf 15101272217)) (lf 8523800691))) (node (node (node (lf 11074117765) (lf 3244301) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 7822320290746845429784) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503777927) (lf 116561923440716) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 91270471270436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121271134789642) (lf 3457357) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 2886000655) (lf 954868679756480540) (lf 2886000655) (lf 2886000655)) (node (lf 8707854109071898132620) (lf 950340894765252622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 15570108464) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087250813074) (lf 10200834072) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098977826827436180) (lf 98967321215016) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510599237781) (lf 127558314950704) (lf 121510599237781) (lf 121510599237781)) (lf 62129722695761)) (node (node (lf 12819095707) (lf 16107462768) (lf 12819095707) (lf 12819095707)) (node (lf 138001260109995) (lf 131953475846196) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 9002677717688710758412) (lf 2056413) (lf 2056413)) (lf 17114833147))) (node (node (node (lf 13355835527) (lf 3440927) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 131951596797976) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 123159530176596) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 12752027684) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480967) (lf 3391835) (lf 10671480967) (lf 10671480967)) (node (lf 62126769446953) (lf 1135023662652096540) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191291231262545068174) (lf 950350790772703252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 114361557975096) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671546503) (lf 10603487262) (lf 10671546503) (lf 10671546503)) (node (lf 101717107859607) (lf 109962437656616) (lf 101717107859607) (lf 101717107859607)) (node (lf 974931) (lf 14161674320) (lf 974931) (lf 974931)) (lf 16175177937)) (node (node (lf 352291) (lf 864774695634042904) (lf 352291) (lf 352291)) (node (lf 864796144299327646) (lf 8265006138411358617658) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321693) (lf 127552744914956) (lf 6510321693) (lf 6510321693)) (lf 1711436585663037532)))) (node (node (node (node (lf 1204357) (lf 17114833121) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 6715389545532692463640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 90169885884436) (lf 2089183) (lf 2089183))) (node (node (lf 110512261111943) (lf 3359031) (lf 110512261111943) (lf 110512261111943)) (node (lf 1053944578863022218) (lf 954855485616750620) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 122604673695752) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 129753513033766) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 3178861) (lf 12013707411) (lf 12013707411)) (node (lf 8929061900174174208146) (lf 9371720695450234617886) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573321) (lf 1044951123033391140) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007367613317292) (lf 129756331606096) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7969822186296669536392) (lf 13087719478) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542169) (lf 105564659515436) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002143725928598) (lf 1071984268823871592) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 134706483601589))) (node (node (node (lf 2483101701) (lf 3227907) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 8855274908481676066840) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 8265069196502723313736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 101165002326036) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3506497) (lf 11476770955) (lf 11476770955)) (node (lf 95119165653132) (lf 1080962874132037660) (lf 95119165653132) (lf 95119165653132)) (node (lf 130305886871693) (lf 116007872364556) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110461608) (lf 11945787440) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025331) (lf 8855392005370522796062) (lf 134702591025331) (lf 134702591025331)) (node (lf 696403) (lf 14161362986) (lf 696403) (lf 696403)) (lf 1144046262788374758)) (node (node (lf 1279038238836817932) (lf 13690830915) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864792845495894168) (lf 102266661453876) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761931) (lf 104462731837448) (lf 761931) (lf 761931)) (lf 17114783987))) (node (node (node (lf 13221798021) (lf 3375385) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 8855355973274968883224) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 138552156323916) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 7674611236765148987428) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3490127) (lf 112711552835723) (lf 112711552835723)) (node (lf 1360147563826987022) (lf 1008916274136809500) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 61028331806735) (lf 1004396184921784334) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 114361960628272) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 1143997876691820568) (lf 1237015) (lf 1237015)) (node (lf 11437233557518980268054) (lf 7527091329569755938856) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 134705007206549) (lf 1062965522482430002) (lf 134705007206549) (lf 134705007206549)) (lf 13577312605488510992464)) (node (node (lf 1302681) (lf 16913031292) (lf 1302681) (lf 1302681)) (node (lf 1126004372998013082) (lf 9297996782744185028662) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826971) (lf 747674507178983436) (lf 1826971) (lf 1826971)) (lf 17114816755))) (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 139648178307096) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668971721) (lf 131956428636256) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 129753378816036) (lf 16443547813) (lf 16443547813))) (node (node (lf 927828394254614662) (lf 3318163) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 32439284424723) (lf 1144037459110920220) (lf 32439284424723) (lf 32439284424723)) (node (lf 1712209) (lf 14161182740) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 134152767569976) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 135801968418983) (lf 9371864816135868874792) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 15839420524) (lf 974871) (lf 974871)) (lf 16577896691)) (node (node (lf 1400995) (lf 1080947480969052184) (lf 1400995) (lf 1400995)) (node (lf 1144019871287656606) (lf 113262180548666) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389369933) (lf 666610813397794830) (lf 8389369933) (lf 8389369933)) (lf 16980549869)))) (node (node (node (node (lf 1204359) (lf 17114603713) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 9371720692151699734552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 8265096213702441074752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 6567806583544469602324) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325701) (lf 3522871) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416811) (lf 1144006672784883740) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 14966390792) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040680) (lf 6789203553321033809962) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 8264952079822667284510) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206735) (lf 1071979317867429924) (lf 15101206735) (lf 15101206735)) (node (lf 7584211023) (lf 130857722298476) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946378251) (lf 12482797626) (lf 1946378251) (lf 1946378251)) (node (lf 11511025036863824265240) (lf 9371864818334892130348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973385241) (lf 1099008065611399276) (lf 5973385241) (lf 5973385241)) (lf 134705544077493))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 7527136356769936703512) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 8855446071655795523656) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 129752305074196) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3195205) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 864791188308672540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 122608298328076) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 104465953128496) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235091) (lf 3539325) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 9371954882630858309662) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 116010825220144) (lf 1728659) (lf 1728659)) (lf 1144045712696983758)) (node (node (lf 10478164980977407000588) (lf 14228414548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1414197357163462698) (lf 112162266251316) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 679963) (lf 12751798280) (lf 679963) (lf 679963)) (lf 16577781943))) (node (node (node (lf 2617319431) (lf 3375389) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 8855364980474223640600) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 8855446074954330406990) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 1044925280483147812) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3391829) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 954875276826345500) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929432590) (lf 14966439950) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 1062963868517138480) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080563207) (lf 107213926793244) (lf 2080563207) (lf 2080563207)) (node (lf 11437512781245968597014) (lf 9297978760649094119464) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9003002018649834406036) (lf 1062965522885083192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13577312604388730732592)) (node (node (lf 1843359) (lf 17047249022) (lf 1843359) (lf 1843359)) (node (lf 106115691405471) (lf 112162400469046) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 6789203536828359393292) (lf 2056395) (lf 2056395)) (lf 16846250171))) (node (node (node (lf 40134926082057) (lf 3326245) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044936279962468488) (lf 810734797835190300) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262138234951729288) (lf 138554572243056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 8560226089090658467876) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171593) (lf 3473761) (lf 1171593) (lf 1171593)) (node (lf 92487031319405306755432466) (lf 16912449564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412361) (lf 1044951121959649300) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091597) (lf 8707908139066776682552) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10330573028832560988180) (lf 11275624488) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 116559507521576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 16376291444) (lf 1777863) (lf 1777863)) (lf 16846315699)) (node (node (lf 88253503491431971867082756) (lf 6346391613663047041048) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 21475369016) (lf 131953878499386) (lf 21475369016) (lf 21475369016)) (node (lf 15101305037) (lf 91268994875406) (lf 15101305037) (lf 15101305037)) (lf 2089087)))) (node (node (node (node (lf 1335435) (lf 16175079617) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 8264952076524132401176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 131954281152576) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843421) (lf 801722100888240148) (lf 1843421) (lf 1843421))) (node (node (lf 13490266249) (lf 3391803) (lf 13490266249) (lf 13490266249)) (node (lf 26941055082509) (lf 927836086473162780) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1044957718224109576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 12752076842) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 15944596496389) (lf 3506545) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412501) (lf 7822239229252087496734) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432137) (lf 14161330214) (lf 14027432137) (lf 14027432137)) (lf 140203907735787)) (node (node (lf 3959676955) (lf 12885450816) (lf 3959676955) (lf 3959676955)) (node (lf 106115288719529) (lf 123156845821996) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 90169080578056) (lf 15101272277) (lf 15101272277)) (lf 1103514964915290292))) (node (node (node (lf 10000343173) (lf 3227913) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 105563317338136) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503794375) (lf 139651399532616) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 1098982772616101908) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 7449485355) (lf 1080966172666970140) (lf 7449485355) (lf 7449485355)) (node (lf 130306960629901) (lf 1044957718492545036) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 1098979471933243440) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (node (lf 828761849185206420) (lf 138549069316126) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 102762089264516544363790356) (lf 14966833200) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129856946225)) (node (node (lf 1288081172555055126) (lf 15033720928) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 105015911276715) (lf 8855392017465150701620) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 129751499767816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615675))) (node (node (node (lf 11208302727) (lf 3490077) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 9298113859841822457880) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 9298239990318203011150) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 101166076067876) (lf 15906709733) (lf 15906709733))) (node (node (lf 2080497671) (lf 3539285) (lf 2080497671) (lf 2080497671)) (node (lf 7583834161) (lf 13825064988) (lf 7583834161) (lf 7583834161)) (node (lf 113813078204559) (lf 1004417075643023374) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792429645) (lf 129754318340146) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268893319) (lf 286748) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669491) (lf 7600923341861002149928) (lf 135802102669491) (lf 135802102669491)) (node (lf 729159) (lf 13154017348) (lf 729159) (lf 729159)) (lf 16175194345)) (node (node (lf 1843393) (lf 774702701744455704) (lf 1843393) (lf 1843393)) (node (lf 105015911309471) (lf 123157516910646) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 9002839847275296391180) (lf 1810525) (lf 1810525)) (lf 14020088513050675347548))) (node (node (node (lf 79791760605869319544422404) (lf 3457327) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3959775243) (lf 10603446300) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 1004379691844468744) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 828753594659766310) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026907785) (lf 3162467) (lf 14026907785) (lf 14026907785)) (node (lf 102816485367955) (lf 7084306415907579953182) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843418185) (lf 1004396186398179364) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590573) (lf 13960200272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84122774184073) (lf 11544059948) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 139649252048936) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 129757338910828) (lf 2023635) (lf 2023635)) (lf 68727329415221)) (node (node (lf 88255274414894044026257412) (lf 7822131139562495524888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575609) (lf 7600959383852160712768) (lf 12953575609) (lf 12953575609)) (node (lf 16980353229) (lf 101164599672846) (lf 16980353229) (lf 16980353229)) (lf 14093884496544902529118))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17114718399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 112163071557696) (lf 581699) (lf 581699)) (node (lf 778271) (lf 129751902421006) (lf 778271) (lf 778271))) (node (node (lf 13490004103) (lf 3309875) (lf 13490004103) (lf 13490004103)) (node (lf 1053944578930204834) (lf 864783491727163420) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893197963) (lf 1004393985495842824) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 855785095410679846) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422773267) (lf 3228009) (lf 3422773267) (lf 3422773267)) (node (lf 133603213598867) (lf 7600833264370896437278) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085573325) (lf 14966620196) (lf 123709085573325) (lf 123709085573325)) (node (lf 8855504637150434525356) (lf 127556503011396) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101715094446217) (lf 12214255651) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 7600878308063751618604) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 1071972723750453328) (lf 2023623) (lf 2023623)) (lf 13724904574675183108148))) (node (node (node (lf 1089541) (lf 138554573062336) (lf 1089541) (lf 1089541)) (node (lf 819747502366670982) (lf 100065759117336) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125907840311429) (lf 8265060189303468556360) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 1062930883168043028) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033517067) (lf 3408193) (lf 5033517067) (lf 5033517067)) (node (lf 130303739125925) (lf 837768490630152220) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 1004392886252634124) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108474212521) (lf 130853293113386) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716797751741530132) (lf 109961766567966) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101206729) (lf 1044957720237375526) (lf 15101206729) (lf 15101206729)) (lf 140203773485263)) (node (node (lf 12550627467) (lf 13423370312) (lf 12550627467) (lf 12550627467)) (node (lf 101716973658265) (lf 7527091336166825705524) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564270233) (lf 8560036922513145774088) (lf 14564270233) (lf 14564270233)) (lf 8523800679))) (node (node (node (lf 13221601413) (lf 3293453) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 8855337958876459368472) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 8855446073854818779212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 7674593222366639472676) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121271134789636) (lf 3359055) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 7449436175) (lf 12885426204) (lf 7449436175) (lf 7449436175)) (node (lf 8707854107422429315212) (lf 950349690858405902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 15838576688) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230218758660702340) (lf 10939990040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296204436) (lf 9297969753449839362088) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704738771141) (lf 129756532932656) (lf 134704738771141) (lf 134704738771141)) (lf 62129722695729)) (node (node (lf 10671546511) (lf 16107044931) (lf 10671546511) (lf 10671546511)) (node (lf 855786745484361882) (lf 138550545711156) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810587) (lf 738667307924226060) (lf 1810587) (lf 1810587)) (lf 16980599027))) (node (node (node (lf 11208417415) (lf 3473695) (lf 11208417415) (lf 11208417415)) (node (lf 101716168319113) (lf 9298239960631389061144) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 131955623329876) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 107763145932836) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892706439) (lf 3440987) (lf 13892706439) (lf 13892706439)) (node (lf 11216124835161333661736) (lf 1144030862041055260) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8781650092566125297806) (lf 116008409235476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 127555697705016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282224791) (lf 10940039198) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 7600977385056530694184) (lf 135802102669479) (lf 135802102669479)) (node (lf 778263) (lf 14966980688) (lf 778263) (lf 778263)) (lf 16175145169)) (node (node (lf 417827) (lf 900803493189877784) (lf 417827) (lf 417827)) (node (lf 1144019871287689398) (lf 105565599039546) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6241820749) (lf 129751768203276) (lf 6241820749) (lf 6241820749)) (lf 16980599029)))) (node (node (node (node (lf 1335429) (lf 17114833089) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855906) (lf 7527046284777389129752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 113262583201856) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 8707601874500905631764) (lf 1826975) (lf 1826975))) (node (node (lf 10268778629) (lf 3408183) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 1008898681950502940) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 950360685572194312) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 8560226090190170095654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 3195245) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 7379508364282998194206) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595529) (lf 1044957720103157796) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 130855843250256) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 864793393975787578) (lf 1269787) (lf 1269787)) (node (lf 31339638497305) (lf 109962706092076) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777753) (lf 1071984269629177960) (lf 1777753) (lf 1777753)) (lf 139104664461525))) (node (node (node (lf 4630585349) (lf 3293443) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 102264782405656) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 8855365006862502707272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 855785094202720276) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3522881) (lf 13624254603) (lf 13624254603)) (node (lf 129753983303844) (lf 12080021532) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306155323589) (lf 950360685840629772) (lf 130306155323589) (lf 130306155323589)) (node (lf 1049465172316979368) (lf 936846584397054000) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801122309) (lf 3416479) (lf 46732801122309) (lf 46732801122309)) (node (lf 99517816152213) (lf 116558836432926) (lf 99517816152213) (lf 99517816152213)) (node (lf 1745107) (lf 14966669354) (lf 1745107) (lf 1745107)) (lf 1080995317913796814)) (node (node (lf 10478164980977407000588) (lf 13691805772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845361676440) (lf 8265006135112823734324) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007709) (lf 1044909887320358920) (lf 1007709) (lf 1007709)) (lf 16577880247))) (node (node (node (lf 7231862348606289805445) (lf 3408153) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 112160387203096) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 139651667968076) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 828752495148138532) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 3539279) (lf 11610988677) (lf 11610988677)) (node (lf 1360147563826954254) (lf 1080973869248479260) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 100949364644900102929465414) (lf 122605076348942) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 127556100358192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080579607) (lf 1143997876692082712) (lf 2080579607) (lf 2080579607)) (node (lf 11437512781245968695334) (lf 7600878305864728363048) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 134704470204565) (lf 14161477688) (lf 134704470204565) (lf 134704470204565)) (lf 13577312605488510992432)) (node (node (lf 12953313433) (lf 17046683683) (lf 12953313433) (lf 12953313433)) (node (lf 1126002723126591642) (lf 8265006136212335362102) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728715) (lf 93467883945996) (lf 1728715) (lf 1728715)) (lf 17114816747))) (node (node (node (lf 22541666164743) (lf 3195173) (lf 22541666164743) (lf 22541666164743)) (node (lf 828755251310133384) (lf 9372080980121890029592) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262142083443769540) (lf 138553498501216) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 130852890460196) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722761) (lf 3375457) (lf 9597722761) (lf 9597722761)) (node (lf 63225878470707) (lf 16107044892) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523156041) (lf 14966489108) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 7674728341350577111096) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 31337759285257) (lf 878301994170105896) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 8265069178910537269288) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 15839518828) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846332147)) (node (node (lf 1466531) (lf 10200776728) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 6789068429939049660430) (lf 6241755165) (lf 6241755165)) (lf 16980549853)))) (node (node (node (node (lf 1335431) (lf 16980517089) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 6715425574329711493144) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 116561118134336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 6789167512429386874900) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111941) (lf 3178809) (lf 110512261111941) (lf 110512261111941)) (node (lf 24741897609229) (lf 810742494416699420) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 116011228528648) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 9002812842170206535722) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 15944596496403) (lf 3375473) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864371) (lf 8855247890182446678046) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948559) (lf 1004396186532397094) (lf 16174948559) (lf 16174948559)) (node (lf 8523735147) (lf 134156257230956) (lf 8523735147) (lf 8523735147))) (node (node (lf 3959660571) (lf 13087752250) (lf 3959660571) (lf 3959660571)) (node (lf 106115288719541) (lf 113261241024556) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 76974940848136) (lf 6510288969) (lf 6510288969)) (lf 1135041812513980628))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 7600923333064909127704) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 123158724870216) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 130851816718356) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3227973) (lf 11476885643) (lf 11476885643)) (node (lf 129753983254668) (lf 918834384642424860) (lf 129753983254668) (lf 129753983254668)) (node (lf 130306960629957) (lf 950367282910494732) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742795) (lf 936849882931986480) (lf 7315742795) (lf 7315742795))) (node (node (lf 117110136283283) (lf 3359103) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 131951999451166) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 122607894986800) (lf 1744981) (lf 1744981)) (lf 1974385)) (node (node (lf 1279072873654419468) (lf 14227767363) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1414197357163462682) (lf 7822347327737772490804) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1007691) (lf 107761266884616) (lf 1007691) (lf 1007691)) (lf 1144050111280365750))) (node (node (node (lf 4764803079) (lf 3391773) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999369) (lf 113259898847256) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 123159127523406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 1062939679261065252) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703085) (lf 13690830876) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644899552838074382) (lf 116011228577806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930637) (lf 101167015591986) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3691241495) (lf 98966985670684) (lf 3691241495) (lf 3691241495)) (node (lf 11437512780695877238806) (lf 102265856147496) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9002984002601856041108) (lf 1071979319209607224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507192107241)) (node (node (lf 15101075615) (lf 1144052856904466556) (lf 15101075615) (lf 15101075615)) (node (lf 140200686117051) (lf 113261912113206) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 97865930522636) (lf 1663131) (lf 1663131)) (lf 9372081034555501134010))) (node (node (node (lf 9740061028098481635332) (lf 3162407) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044936279962452104) (lf 819741997224149020) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769480) (lf 139654083887216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 8707800041680603316260) (lf 7047274535) (lf 7047274535))) (node (node (lf 14026924169) (lf 3490145) (lf 14026924169) (lf 14026924169)) (node (lf 102816619602099) (lf 17046683676) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843434569) (lf 1062965520469164052) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 9003056044246666379320) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330573028832560988168) (lf 13087604776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076626847213796245654) (lf 123156577386536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 16376389748) (lf 2023641) (lf 2023641)) (lf 9224480056519836713138)) (node (node (lf 88255274414894044227608610) (lf 6641539518842936737816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 21475369008) (lf 138550948364346) (lf 21475369008) (lf 21475369008)) (node (lf 16980386013) (lf 93468018163726) (lf 16980386013) (lf 16980386013)) (lf 1720444884832141406)))) (node (node (node (node (lf 1597579) (lf 139654890127584) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 8855247886883911794712) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 9298239982621621616704) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843417) (lf 828743699055116308) (lf 1843417) (lf 1843417))) (node (node (lf 110512261243017) (lf 3506491) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 1008900880973791260) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 1071979315988381704) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404841) (lf 107763548586026) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29139004497941) (lf 3178869) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 100066161770526) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 14966636582) (lf 132506252353741) (lf 132506252353741)) (lf 132507192090831)) (node (node (lf 10671579283) (lf 13087801408) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719513) (lf 9371954890327439704108) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368585) (lf 8560027915313891016712) (lf 14564368585) (lf 14564368585)) (lf 9298262528114529304756))) (node (node (node (lf 11074084997) (lf 3293449) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 9298023787849274884120) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512007) (lf 8265069198701746569292) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 7674728321559367811092) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932939) (lf 3408201) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288653839) (lf 12482723868) (lf 3288653839) (lf 3288653839)) (node (lf 8707854109071898132676) (lf 1062965519932293132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 1556528) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283269) (lf 3473791) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319140) (lf 139648580960286) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762974726248130400632852) (lf 116011630624816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856913489)) (node (node (lf 1288081172555055118) (lf 15033172035) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 105015911276699) (lf 116560312827956) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827037) (lf 6567707499954620760076) (lf 1827037) (lf 1827037)) (lf 8523833459))) (node (node (node (lf 13355786375) (lf 3522845) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402149) (lf 9371900836136794882072) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 138552290541646) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 8560118002699601379364) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301854223) (lf 3359063) (lf 5301854223) (lf 5301854223)) (node (lf 35737416605737) (lf 1144027563506122780) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532717199) (lf 1044957718626762766) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 130853829984306) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282175639) (lf 1335324) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091751) (lf 8265006128515753967656) (lf 105015777091751) (lf 105015777091751)) (node (lf 974937) (lf 14161576004) (lf 974937) (lf 974937)) (lf 16175194321)) (node (node (lf 123158188507288) (lf 810731499300290584) (lf 123158188507288) (lf 123158188507288)) (node (lf 140200551866551) (lf 131953610063926) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 12751831052) (lf 6510321749) (lf 6510321749)) (lf 1711436586065756268))) (node (node (node (lf 9740205152083657170950) (lf 3211569) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 102815948431499) (lf 1134993975837704220) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893214411) (lf 950337595827666952) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 11140464678) (lf 16577798375) (lf 16577798375))) (node (node (lf 1712269) (lf 3195235) (lf 1712269) (lf 1712269)) (node (lf 133603213615283) (lf 92369580261406) (lf 133603213615283) (lf 133603213615283)) (node (lf 62128917192781) (lf 122606552743972) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 15839248492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268893321) (lf 13087637548) (lf 10268893321) (lf 10268893321)) (node (lf 35737953558581) (lf 8855247897879028072492) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728663) (lf 130856045232238) (lf 1728663) (lf 1728663)) (lf 68727329300565)) (node (node (lf 99517413531813) (lf 8855148807692109463576) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575609) (lf 8265042170506912530496) (lf 12953575609) (lf 12953575609)) (node (lf 1135030266232471756) (lf 855785093800067086) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17114816751))))))
set_option maxRecDepth 524288 in
private def p40116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24e447c886111ee06f42d88616a08b411482550a7a01a24da840c6050bca4202852c72509c5428e300819d0c2a41864778939029e4182831d06310c142863e787cd0c89427e0218141213b006c06b509b8a661f343bb486990d2415e82b83f6a1330b1c76450978c1a1f441f08808a12b03a427250938a5e17e42aa50918a5e1552847c4190aa1423623f84c0a117178c30088a511de24ac1fb86190e921f8a844c65d0e09421e0368176a10b14bc2a8508391f223da184c10d061142062cc905b0c2d41fe0cb81b0a0fb06c483dd015109d40160c8814f200a06f27a1cf4302e941e60a79032a0ef10fc2c65075870e0fe2839c5610c2d41c645888faa0df0b741fc506d8242406e296901aa0d70bdc1e350698f7a1f82833c2f70795419638e87210c89417e302905ea0c724e4477501d8c0a4072830c8610379417e30b88ef127240764308937203941063029040a03f17c480f50238b2a14b481148959162225282ecf2920b70fd482cc8f720af23e4456505591de414e49c8936a0a30bdc1ba504f825a40aa826c8ef1e51412e30287a90fed41262cc8616a08f1fdc822c937127222941fa50438e261fe2820c5e320124094496855f125e23c430b503f833a1ef4303815705d60edc44e892f10c606f281ec7a9204940ee16e83f6a07310ec23b50379eaa1f8281ac92f125940ce303819d037940c649888d70a7d40be4788f2891ab236c47c89330fc122fe46a892f117d40b67aa8f2891af249446b502b8bd640a629685910a7e409e34d8f28a04b18143dd90090fee24b4497893aa04714fc0ba902191aa24bc427501f8c0a1eec804892d125e218c49d901d837a15b43fb501b8a7e235c492885903613d567aa892ca0331de43f0501791f221a280ac92f10ad404e79a901187ea403e430900d92722292805c15f0f660dd2804c7bb0fc1401e0c88f35200b06c4801c861200324e442a41f9807207e27f3c5f90832154a43bc0ad0e191a3603d8877124e20e2345c68d0d1616321d4c6c90e590d9e0f583a906ce16343468fe69fff18ec31f811106193ff631f863300ba08aa7fdc04301ad3fe632e86ac9fef197c3564ff58d8602b4154828a922b24544374fcb8d063f2a7f9c0b70bb53e5634486c91f2a08b27f8c6c3050d3fae0f78fea9fdf19ac3cc4fed8d7a0ad27f5c10d06663e2a7f4c5f30aa93f9e034822a9fcb02cc1444417880a126c20b4fe38bb63c7c25580d6917323b445c4fe181ae3f7e25684bd0bb53f760868fdb808605027ecc43f00493f5e202853908293f560f786330c7608b400a830e9fa707bc009801b045a18d41874fd18b3e1632483c923120d3f3e35e87049f9b069c0d280249f97018c11648439252210a414c829000d3f2603182890c6608b27e3c1a507953eb633e875d1f5920ae41580069f8b19a43824fc3900e07241f64433881212ec21948499092248c4224fc18b3e15527dfc4b70952176a442c9271109214e0bb8837906e214a7dec5d509893eee34186ac9f7310242194fb780d216327dac06304552456494887e906720cc48a4fb383d2013433782129f6319f4356490d921a1b82481c6271066240a7d7c40b00ca138434384469f5b201c3964fab8e063ea635f86c10bb53e9e3228025044a191401287b51f4b05a41bc4fa383d219b43b88215001a0c2a7d0c009001608ac31982889f3f1b0c14442f1820a0bc27cec885124e225a7cdc409009a19bc2174f99900e2092425c409009a19bc2184831826220c44254f978d861c1a7cac013051113262bc8378898713242e184c29f27120c2624f91802a10fc0a38f8f8b4e11da423c8ed108d3e3642288b7924622da7c5c77106193e260f4804d0cde08427c3c91110e3248c4384f858d9a02e41454f8381661c3636482888e131c24315870c9f0324e44304f7f8cc21aaa7bec77106621e727bdcb410d262e3a7bcc27504de198c3554f778172176a7bac7710cbe1e5a7b9c0b50bb53dc605986c305193dbe34486bd0e693db65938aff0d262cda359c7670d631acc31486b09ed71824297859d0b19367e11e82311b3d3da6304850708fe13927a6c60b1e99119e233845d0b193d9e364872e9ecb1b2c1444ef59eca1d2c3a48ef49ecb3ae43a28eba9ec71f543e986449ec33cec0e581a1004911e621e843f045911ce23c857508e53d7e36386c50bb53d762d3818c8d3723c434cc92f11a9188e34d86230d313d6e46b892510b13d662f281af0c2a3d5e42b8f55925e23c2466c48709d520d641a88cc9e97168c286843b1e963d3c23b84850cfa1aa43964f53874e04f40c645678ada159c3fb4f518c1610ec23f850509c93d3e304850d1e9b10ec2744f4b8876182428684e49e931f2c3f94f4788fe12fa7a2cda31b5209046d747338d920a32398c7330c661cc27a1c861127221327a0c607033a1f0c0df8f3f8fee3cf643488f912810f260cb83b6878f0f242ec83c69e7705840cf81ca9e73197c3554f378dd21bec3224f358c0e06447924f338dd61bf43224f3186fe0bac1a8432785d60c9a797c98513061912796c73f0e763c42795c3a703193ca630085910bbe185a793cf291e4e2f441c18bb09e5328f4513837f14413c9e1c6838717513c960ab81bc9e4718043018c569e4316643094f1f815602bc2ed4f1d821a0c2a78dc1e103f139e6329865b1cf1) (ReplayFast.packedGroup 6 0x22bc83890488b4b07a48634373971a0dcc8bb85550b4a1fde4068b9c8b4b2d0430085e50b4a0e2c5d08b8105ca451482b88f68b4b17943008b8b05b20fec45288ad127223e443088f70c2e15840e69033161515568bb8b8d06e62d042d285548bef429c1fc45558aaa42045c58b9d0b4646122aad18117162e745d285f722be1f0c5d08a1305ca0fc482388a90ada157c492916510a22e0486f8175173604542aa45a58fee24dc2d28b9c926f45dc5c68373168224dc8398ba517420b941fb88a5127240740e88b0a926f0dcc5c547f7a2ee2e341b98b41231616845c58ba50c021f0c85c855f0b221fdc5cc893705ca40328c7c8a507ed46363e487c70c89462e5c6861106e641cc5a04f5b8b8e17643f948c1924a230229ec52d024241fc7ad853ca31342bc0b846e38dde1b8a42bc92f022a215c83f517d90a2249445483f4a2ef2e341b98b4122fa202c8bb5183a2b60fc28bbc58f2306168c8bb518791f641fc42fc8b110bd460e8c1908117162e748c2c59d22be284c5c78b9b00ea17ac090817120f641fa8c1c58f0b4a45de5ce9177171545f65c6837322fa202c40b8b9d23032e2c5098ba522ff166485c5081a2be284c8408ba4a2fb2e341b9880b22f91b8e3718644a2fb2d0440b9073973a2e2c5d287c32172157c2c8904717360e2c8398b80a2f724e430289370fed45e61c29118a2ef2e9485cc1970bca18043e190b90c2d45d6300904911de24e449b91738f86410a8b8c7c3209545be2f287c322db065c82fd05f0ac2157c79f516b81fe12fa84ac60f0876144484a51698b4241ca8b3c7c322c318143fb515981a20092446c52d0a790dce8ac888d171a06445a0837322c115462a8908f083e1c1a8b2c11f22c744941fd5161a2be2e8417290f5029e284a1b9c81706e5457e1c88a12a2bb048481150f58c0e43d28add015114d45660ed837288b310dc22c5157870a455617283f8a2a707a419f501b825a406a8a8c41108a9453e0248142a29704b40d851498b8e1fca895c33f22560d02860c31d03610dce5ce888d171a2d041b98ba105ca45245c0914b21814536443882f800e23b4417514b8bca064430390bd228e0fe450983851712443e1ef910ea1832e848a48b810bca06443038ba5228e284c8a288ef1272218449b91352181452617285e50322181c1c590bd07f50dce1b9880b17490dce2f2888d171a06443038b41217a450c5c0914714264514477893910c224dc79a81bf037a2e240a6856d05ee0e6c3fd870f06e5451e2f2819120c3181c830437381b225f406f8b970c160dcc86651458c2e3ca42c78b9b20e71e4c839514387160fd28a0c3c7227f069c386c1ed0e1944f632e8644a277053c0ba50e58a5e17ec87251358c0e44d289cc1a7226f120c2ed51358ada06f2899c0bd020544c608a81b0a25f0bdc19f512d8a5a045429f512b80920842792c6071e49429621d90a4911b22340ea8b0a91b723e446d48c79272231a7cfc7cb20cd05e60f68f9e82e305e42b08170a25343ac45251278b7616bc0d8512582ea42b445451238ac2157c1aa508f8a5e423a7f3c52f1fcd448647d90e307f5246648d8918a1b30544859488d911a4364585510f85ee443a88fc41f0aa143665c687cb07c2068c1e581ef1f0607341d68b4117120e1416c8eb49f8314bc2fd87931f813e0e3d98f83212d22365d28b8d16161f2c0d190d90796223417b8b4117020e2c0e683af05b23aca446c88d1739436686c8b9ca23b22941fc511b8b2a437a86cc3dd111b2d044468385171141ce29785fb21b122362f28b410c0a2e243d482d904320fe445288ad127223e444688f720e60d527a2ce8504ae3d1288cc2d907f5445e10c8354a22b143c7a6487d923621f2889c6f50bfa1fca888c121036140463039010a21f0e6c805510d8a5e4362885c14f07ea403c8195109a06a229a7c1c7d107be068c7c191029e7f181479f50478c0a411a883d10506821e343ca8644a20b04fc09b8024a207183c0b381a3039544060cb90c8a1ff16242c38374a1fb17ec3f950fb88fe176a86ec6010bc61eec86e43738b0e110c220822b06ed0dc61b8858b06e543e642e88f912653cfe79f81bca03b1f0c80e50f78b8a171c1e545558a5e1e4c2aa50f5837a403c1fc50f3a14e0fda878c3df20a143be04780830049223e0ce8351076e223c44ec92f113943b629684110a7543ae49c888c91bf24e446f856ea1d31eb43d88644a1cf16ec82550e58b421552871c8b1115d438649f88cb9236232a86fc12102e942ae30390aaa1bb1fdc82a86169f073e0c1e650db85d60f2286cc13d0aa9403680683f6a087181482150d785ee0d0286ac32302e540760ce901c8c27165c2808612a1a703a47a850d18a66176a867cf1f0049433628b84e8a1971eec82550c9823e06c2863c663041d40060d89001203943160d89001126d42ae3dd90ab1e49430e49c89372095430638987faa093179482450bf8f8642e285ec8a5115a24e447c886111ee41cc0de50bb8c0a1c4c16e83f7114a24e44308937037a15b43fd4fe98a5e3fa285cc60521714186830904890d722c443550b991de23dc49c88f9113624dc45683b90ff242de15e83f6a16b0d44448c925112142ce2f28599209242c60ba90af91e642b64928850a1573cf48255011a02206f2496c92f125a1f8a854c8a5115a)) (q (ReplayFast.packedGroup 6 0x405481a91b0a46b16dc2505233832206c2918c47d117948be2eb84c4a45b19ac218522b886e4642914c5df0b2213ec208891ca44f039c01248d991b214fa912c4310cce1312911c063045947f68fe87f29e8f14247a3490d8c4e2432910d0630c29487e1828776a43b15d42c4818c8f4310dc3d0521b8cde3ee27bac33d1eea0d1a90cc8cb11e9485e2789190a42b3cdc3f95213833a3c92908c6bd0e0d483e80a81aea41b42bc8c0520b8baa1fca904c047085d481e80e87dca40b428c13b52039182115a900c5e9024e1e0c29f51ff82ce1ecc1f18374a3fb175426351fb84421ed434751f9817a131a8fbc7b307c620228fac015028147ce49e81510add47c64658866a0ef018483b51efa31a176a896c779225947b679b8481097d47ae3d782fb0eed47a62db87fca3cf16ec8b04097812e47962108470a3c73e0482990e7a1ce3c928f0c645090a1c7c27151df83460bdc88183cb078e1f547f251dd8346072a8edc01b0281476631a8796a3af231c26a51d581661c328e1d1c32095474e38d87faa3a33d7c26f848aa39f10ec27251cd890613028e5c43709a1239634a88e5120947263328704a38f12042ed51c58152035a7e4c1691f91470e4a091c1a02e07028dfc14f032206ea34dc69b0a7546f62f28617032246ee4778f81037546e682a861691b31a644788616918b1044446849d118a23628dbc0d909a52476446869911e2185245fc5e7082222fc4464835906a24728dac161004946ce3dd9160a363449c3f051af92621f828d6c7930ab146ae335842e9c7f104471f51a988fe138a3d0c71509a91e6e3d0862d0f35245678d891505cd469e23e84d0a34b058408951a38d1208b28d0cf5f0e5d467e2ac8f9b068d467641788e6a33723dc80b89412191466639c84cea32f17c4834519581ea02444974fa5843e3e923a6c6d70e99464e026866f0429464623e84cea317405449051818bca46028c2c2f706e145968429117809610ba003c0070185433623f84e4a1931c4c3fd50bd814620a444b44a7894e176a859c711099d42a63dd9042908b081c1028fb8800f001c42250a5887611ba790c3891e41428e01e80410aa541b60b4805f0b1940a621d8470a03704542ab50058092155a7f8c7790da21f727e4c1630049154629785509f430e348b24f958bd6406a7c8c60121653d8630090a89eb3181c8024f538bd641b26cfc601217924e60048f90925f183c7b049298c023d62493c7a9222d24962cc90a29247177c81449218be24322193c37f064d246e28790a4921f182c86641f98cb607e2485c5f1201124060f68fc891ff07b47f844178ca6105a47ec1ed1f2923e611d8d9e85e3079c17848ed83da3e82458c5a11ea506fe30381be8c37180430d42f383ce0bca17ac1e705e9104e2028412882b101420a41f783c207da0fec1e103f9134630184d08a7f14b429f453b8a5a14ea30cc6010c3106ee30381ba8383181c0e047f98c0a1fe23fec6050ff9135e30184d689ab180c26a44cf8c06133a269c60309a507ee0f081fa83eb07840fa48a191622282470c8f911c1217647c885c800f248c003483d924620f2472c92911c920ae494882a91d724a449048b5925222d2437c92910dd23a6494890e918b246c462456f924a15ba43cc92510f1222e492888a905b24bc41648c3925e230a45ec9391179226e49c889a90f724e443d48a39146242a45dc8a31175234647688d0907f23b441f4627924e189a21cc927087120a649388288c4f23f431348e79202189a472c8ff0c4d16f647585bc91c7239c2de48e191d216f245ec8e30b7920b647285bc8adf23842b74439917a10e2003c82d000d08760f1821c8c27180430941bd8c0e06f28c0c5990c2b180430a517780360c32847c59f0bf2423a3fdc6050ff542e62fd90b8861307bc1844fcb83d63f2a7f2c1ed1fc93ed60f58fb490ef07b443b4f7183da3dc27bec66d1ef93e2e0f78f8a9f470cc47d1447983d611e28afc6891ecd3d960f68f64919b182c466473383da1cca10ac1e90429084e0f48212885710242154431881210c23bbc5330eed044e29a8112841f07a4107421183d20842106c1e9041908b60f5822c850b07b4142422b83d608aa114c1eb0451089e0f582268ab314bc2ac45538a5e154a2abc52f0aad122e206848a885b1024216442f881210ba272c60b09c9111e2058446851b07b4146428783da0a1a145c1ed05150a260f6828889cf182c27344e38c16138a274c60b09d113ae30584ea90131834404430d83de0c32187c1ef061d0c2e0f7830a9e3b07bc78e510387ba440a84dc7ad21353fd60f68ff49f0b07b47c24f3b8c1e3cea0e5c60f0395451621e858ca23f10ec28884769e4305442cc860102ee42bc79050df88fe1312429c85311f5436632f8797218f18d435650b98a5e1e3c88f50ab8cfe1aba853c60b08761632840c323064a397283ec89d10c541ce2078470a0e314e46a4500d8f06403282bc60107124362824c5f120fd24de3c18936a0630644855500d8a5a17c4806501d91b624ca806c7e1025a40c245fc8bf08a92e66300904890c324e44308f24926f17c480d46178c02185a3fbd07d02e11556308882286e715541b987f691ef181c0a781bc90a317ac090907e86e70dcc8bb8b8d10a22d02457ca1102422e62428cba122be180417283fb1426) (q (ReplayFast.packedGroup 6 0x3c6a9dacf9b085e010413b53b3917621029d8c11f071e3e429d7c71b0ff14eb621b84f509a14eae38a84f909a54ea62cb8c3898831dc41854c2f985e30a427a8c40984b13fc6124c2789e613dc6134c2589f214046124c2f89e213ec61753a78d7a1c0a9d2c7230882138a9d1c5f908fe14243788423097d47be2fe91eea74311ac330804108614e7e2cb84f50c294e7608580b100494d0e2cb9342a737165c30d53998a2e1da29cbc06326914e562ae856b0c2a418c0de5393a432133a49fc93f1282232c84184cf0aba18529c8c5e520b6185a9c7cdd31ca20a8c763538d850e0a3405682b69d6f3bcc75b87471de14e2e3618669054e1c1a9c4c2a5008a035a9c3c0fb020213029c2c2a726b54e0e9c183810706281a9c1ca2107122d129c0c12120ad48364c6894b137226bc4e48963241a27029b0c91911e9368e2fd85fd1f7136666d18249047a09546cc4da3a6c2093c11b8da2a6c34d846cd537f8cda0cdc3ce4ea39d4639ac1488ec49bcb39ac6f2829d1d893dee7bd8ba0a6fb00f4050537b82a24aaa9bcce69052e378a76cc347021a0c3a14cd3791db2373c14c8dc89db30a6c76c53799bce39b414b8ea4a41b13fc0a8920ca6ef002c00d8142a6eb002400a8142a6e71d5c7fc5371803e004406b4017802e006487452238cd2488c108536f9d7e399414f8efea6db00fc9b5c66904214da6336820ea6cf39a46f1829d1d853b661518e4a9cb301141064dd585220a541498e591db24b2c6ea53659eae06ca9b1c6c9050d02260448024a6c3090c720535fa52244029aec01b02914d6e334820ea447003c00890e8836f1a2491141ad835a16c40db535989a616b430a52b78d524ada9abc5e10c294d562f084ff0c294d4e3bc908ea6a307ac0f48272a69f01242ac534d809201342a9534b8c561cba9a4c22d0f621a24404534781be07029a2c41925dd4a26944861686a7078c0f38352a59b4b3447853438bc61852907d20f10c54d063b8933f8cca1e6299cd0852672424299ec7990cd6154a99dd091210a043499cc04b02814cde2e285c7079949e693c8f34a66b14a43548476a6673cec99881cb125e175c22184e4a66316240b284e5265f121c0124fe78b3e3f9a996c043008e154a995d2650d554ca6048808500494b2e02292caa41b483488d53278b32185a992c697114621d2991c19124f54c862ea84be87ab0f540d183caa4f749ec792531f8886039c272531d8cd611d298dc63b0f394bbe04e92eea63341f41db53178f06248a46cc5df11b146960cf91a4a62b053c95a53138d2e01ec484c83f12114c464788b98a61f067c2ed530d82a23e42985c4f1261311f42695023824e408a923c5a3248d4c1e3e583caa60b069418552c182a24b02981c12713dd46d63ba830aa33305948da50b389fa11f421b90b2918b13f423e919911894c065f0878317513d0e090859503223d0a97fc151029e29da8aec5eb02a2457297ec6d10fc54bee0c888f6a5f31b5c3de87e2a5ef18ec3834e3d8f0638f297ac8e11265408e2f490229e87055c7a18f2491ab235429f52f38f9e2022900c5950bd21e0c90088d7126241a2978c6df0fc53dc61568f71056d4bbe354852908e54bb637b82b6a5cf4b9c97792ed1d214bbe148829d1b9d4bb614b8dd2a5cf39449738e4aa5d70a4414f8ea4a5d30a6476352e785263722972c10902d54b8e31a879ca5c3012496fc66d04294b7637b82aea5b7053c7a188f6a5b31ea451352d78b5e185a96ac7fb20aa1852236c15702a22802230c46d08c21632969c5a925a31a0433f858ca59f296c2cc8c64a59b230c25052cb8cd20aac10a52c982a205d2963c4111119407680e9008a58b17a42f68c44a587002c14452c1829e2c7a95fc2a902f14af61408644a57722544a150b58f5242d449e52b9832e17c40d952b78876143c23b52b5823e3e42945c11f25154ace37a8f46a5630f4c17b90f6a55f42b488d52ad90ba227a817d015205d052e2fe86f5097d05160a5800d02894aae0908f90a553486426a52a78d0608b2952c52302054a6e5c681dd25354a7e94f8b8ca5473cd480b894125431ea4864529f902a2e9294dd29b17354a7608f83831f214a6e5098b8d03a62a8c5ce81210bd63ca4478901524662c2a94cc0b3004924060598900a52f1eec806486190c223ba89fc2f70fa2496c3d983c7227e20227e2c6c31f894a5609085eb03222e64478901503614a4e341816904554a467ab8b98a51f06447928f8111de2e62946c7710f394a2e1c18174a513478c47752878a12139a942c40d0bb54a0e3368796a503037c0dd527f8bbe185293ec72509c549ee8318f28a4f33cf43fd52778f52437293ac78320d149ce2088f04a4e3162c0e5526f8cfa197c322526d8d9a02e414450518af215dc1e99050a1cf06740df48939126224480b893d21cd3e7e0d18f9ea29f0bdc7cf8341067e042c8a7526b833a49a63e1905ea4cf011410a52658d421a9c322526382a22e22930c66524bf1af4322525d91ce22e4209525b85ee49663e883caa4af1ca43938644a4ab199c2175253832206f2928c4470b19493e3de88bca49b1e0c0968e38a497197c79c92498c6a1e62923c6a90a4a11da450c3b7114224d2922d23324873d5c30b5241a106185a91fc76f0f3148f63e88808a477161c23b52398876138a91bc8f12363) (ReplayFast.packedGroup 6 0x32ae1f78d5b0c1a18243078caa9a370a7469d497b8cbe1aba4bcc97b12f243ba67dc6090c1e33ea648c6631a450fa66ad80d907de0fa4648866907fe18243078d1b007e33ec1084d1b8c1a182408187651049340e30485850c1e15cc9e34c919aa2036465983ef07fe1834304860f1a0e34ec14e82451682077c04c8d1b10490fa665983ef1a06332c1ff8c9107d21d9c33181031a4709ac68c43e99996160c30686090b0a183c2b9916d06620cec1bb83e903be347c9f64c9199960ffc30485850c1e15cc9ed83691a4634ac3b48101192245b2695c60d0c1e347c1f54d238ece198c12f81031a3300fc1084d0387de18343078d0307de0ffc6658d191a360404306860f07d634641f78ccb07fe347c3b493eb279609945a04d1f8b9617341e793d52795346e0818c850ece09dc5a04d199a0e0a8c6b74d0398fa33fe17b83ec99f702640ef4cdf80f6327e41f8872993b18cc3834c9186764f1a646c373154532166488c8519fe092c6464c8584a209146424c919a6e340c1238c90992b1d746654c89a7a61fca640c36906be0d0a339c6731a6e33fc1198d188ce719cc67d82451a3519ce11c82311a050ffe339822f0c1a183c69d8c81192a322411482270d0601741ff93f2991332546408d3b0ce6183430783ff1a4608f416082b91af636049e88d3087ff0ffc1f64c819a7619cc66f8397193a320411782c30576327c9ea86891a5608ac128805d1911327e1178d571a3e094464f4c9d99be100464e4d1f9b1e094c6ab4cdf992a0e6c9f74c95992a19ca63cc5830b0a0de41bb93e51991317663c871b18b933463448228993f4f8464f4ccf86520f2a64ec5830b0a4f3a64acd3b192a347c6a84c81845e320466780631f6a089c34183971a8a34dc12b80f5191932061178c9d1aa6337c341822904560e5c02e8cd104a232026a9c22f04a609546688c81072e4f9a64ec22f00c63ed41138683072e03d46a993f119394fce64c82551af5354e12a82511aa5321e6438d19191a08d467f4c87990e08c411d8c84990f321c1238cfaa7e3094c12a8c90a7df182430781dea0cf17342e59066a7db1da4080818ca7d7398c9f793ed1a6e08cc12593eaa7df398c1178cff1a0608e41288cfb27c232129f6c22f046209141238d1b27c232429f5c22f1cc634649f08c8ca7d3017411553e780ba089a68fc2391a3d32561178d3b1aa209441298c951ad64f8602e8d278d0608aa687d3e11a1e33ec1248d269a1f08f41188d0ea7c333fc6a282371a3119ce6ad84010ce5345e0598d16a78716fc2b9832f0662424268bc60b0c1e4ef49e1826e8ce7345c33980bd27c14f96306860f077a0faa65ccd81197234f29f1c3a703bd4f863068609104a4bb441153df8bc649aa9eec39906e94f6e306860f07d9345e66e85cd0b96345c66483cca79717342e585830c1a16143078d3387960ddc1f64d178b9616fc68b82a71a654c9611580190c8945b62e585bf1a671fcc9e54d1799ba17342e585830c1a1614307833706620f3c1e583ed06ee4ef49ea8d731a760b0c66a4cfd8f76417a670c22506ed337663e8d5a99b304cc0ef4ccd87d60dd2660c197217e3ca265ec5f10f7a45b265cc2c3058233649de8d22994f0174651c689045531f6306860f07d519ce6538cdd051e0c44305860d1a764c9463e802d03ea21d44518ca3199a0adc66086c30eae32f432787310e6a1cdc3ad867319fa32e2666c28f1a764c9463e8311194e00b40fa886f10fe3374651806d0c16183466693d50e624f4439b827305ce0fbc364860b0c1a1cd433987310e6e4f44056873327aa0c44147802d03ea21d44518ce099fb114c34b4ce18552160c30686090b0a183c67083ed077a0ddc1cd8aff16ee281c8a38a9099c335f49ee8d7a999b4c946b94ccb8c1a18244124cab99fa0fb2651c2af055a03c46514c7da64a34ec66e860b0c1e31f415782ad194602a407780ed1912018c15c8c869947182c3068ca31ede32ac66682b9199532ae15d8d16994734cc15d8ce098fb4c9469d93db0552330463e860b0c1a183c7b78cab057e328c05993c2a7b74c9469d8cdd056e02b49ed53dd8caa1a529edc60b0c1e35cc64a93d51a3e0afc66a93c380b203b2992cd3b27860b0c0788cd483ef193c3a08675264a07da9ecc7410cea1a5a9e1cd3b19ba0ab416082c319564ef46514cc98c1a183c66483ec9a2b01740124cfd8736077a3abc60b0c1a1d5c3984cc9a7860faa653ccdd1a2a329c67e80f119fe0aec66453d78dda19129e9c6f71049345666e8ca719fe4f4c9de8cc927aa0b0c68a53d58c1618349e253d3a7a603c466453d399f60afc67f53c58d924f129e8c60b0c1a1b2433e8734a79f0e5c1bc53cd81661cca66eccdd054a32ca9e5c60d0c12208a9e4c1910bca06ba66eccdd19654f1e0c681de99bb34ec9e38cdd27954f0e2e685cb279133760ff93c301a603fc0788cdd09e22daa9e5c1ff0c122dda93fc59124fd4f2617b83cea78f0aec69753c58d121cd268bc2bf1a2d4f0e3058b72a7831a247da53bf806607d29dec60b0c1e4eee059806301d9398e7318d531a6e09246814ef7863e39c2731ce631a8a093467f4e63848a094c6874e3d9cc63bdc1248ebc869f04b471e434d869e15b41a6417d82fa4b929dcc33f0a9e0cf29dbc06900c613927c3c655276e3e1c37053b78066)))) (q (q (ReplayFast.packedGroup 6 0x4ef621f806a9dbf026c9de8ede810311dc23886611f7101fe29685e71059000603f80010101493e0ce924ea8130d1c19e8771061d473e28891cea80f1ecc3d6830a96131b5c36f8b08a80b13cc3a852c78bce4b1a992c1eb264907de12481f69f0f0a8c7c34ef58bca4a2275bcef51d6d408e3c19022a5f317b497c528b82a24a2a8e1c1572385500e1d18d06985f30946174c2789f2309a974c65f1f613bde1918ef6a4b70a4497440978b3e025a919c3df24b510e62f29232880f101c21c501f8322407a1dac66b07694dce33e937282fb016c0be5389815a4e22828c0b305093e7e1cb905092370f747cf41f98c1a246a0f0c1e103f1105e01a8416a8031dcc31d86350e5e1dd4404491d8b22177c48e47e58b3a1f92970c33b25c142e62cf90b8a7ff0bfc84d53fd85d20eec13c82b2a79f04b49e753fb876e227c44e90171276363a9fcc869037d4cbe27484e708864cba9fbc6130a0223d448c8754992b0bdc103820519293f462978fd0a7eb13d421b84cea3a3176c05a91d0a1e31ecc87853f38b1215e4354875f08ed4fc602f845f088d33ee67d8346a7df24dc2dd900ca7c7068c30787cb0bfa176a9e7c5df0b2249129e5c47d2759481e204840b0c6e18bc2cf9206a78f3ba478b83211cd94ef631b862f0d5e23e435653798a46130246ac78311a94b362ce85f321093d4e206863d081618dc28a8f52a57f102420685f50a4212fa939c409081618dc31785a30a4e481e2378471013a1ab28b6c51d1ae53bc67788ed304723a3a852c4090c8218bc2d08553210a04f43cc50558b2626e27a9c72d09c5366639684ea91f314a46b942359b3208d447c8e49048e369a76fc4090816169c23a4e6fa6f23a826c7c19d1afb44d48b0414b8a46052a6bdc7b70b1935e69c682ae9a631834298840b13531ecc69849a58a12052a4d1c9a309e213ec4d249a3935213d44d1414b881210340a54d778bc213c423e92cd24fd35ce204840b1ad7026c2d384709acf145c6ab4d6189de49ca6abc40d081649f211acd991b5e395411a8e849a7b177c9b2927e9a63057c2c64d1fa3023d5c8804d0b82ce0de2683c1ff04ed33be09685eb200d32d676f8eeb062639ba64ac371043e08847e68f6307952e7e0ff833e918b038c24384e4917f10dc2f7859b0822048444688bf11a6231c462487f8bd2481c29f486f8a1e42923f2c5f30aa50ed62a7843087670ed42dd83b28fbf16547a945bf8fbe16bc3f245838db21d422a8cb9920aa45c21ffc3ff19b218343078551161a160c5528a150c12451c5cf45518aa2336464a85bf07d20c44305860d1a7a342c65a93bf10de21fc17387370e261cc46c0458383b2160a664c61920c606fa64cc86b1286474a3abc5af0b7641822a8c5510b7f10042c14551992a33642a880fb07d20c4469e8c991a1635f401681f510de21fc07f82e70e9235e22a8ccc90b060ffc64a8cd9168216fc2b98d0710321fb41a3833f008603ec086827704de19743ab86830d5607640a18cef0aa1341e66483ff192a33645a080fb04ee1d5c3b0865d0e0a33be3618cee9a070d1c3328cfb867a1dc43cb4cef9a7a360415e8d3099bb348c9f08cd499b3335469180ad257e398a66acd3b277a34ba664c4030b0532562c1840327d510ce02386670865160e69d85831a0e0ffc1f48b8d0b06348c1488e6327c234ba2c1c6090c1e32549f18c950b0633ec6814cab8c7a0a222c1c32f0b0617342e583cf19b9160e19d83ff0b0623fc8b645838b06172c197833b0eee325410381e90b9a183430783cb22da1b0c655801f0c8a4f2c11083ec99570ffc0bc4c958ae60ffc7c485bf192a0cd42a9833707d2305c64dccef1aee14e46b04c9587fe355c1088049007e340a642c009001603b25cbcb970e362e925b8c32f07952dbe611871b181d2d9e1428287001635421f4ccab192a35cc66483e907de0ffc30585810c1215cc07d80ff01e2359c66a84cd190a2dbc64d847708e233643b084bb16e213fc5b34cd987fe0fa466480fb01fe16042b98cab1ace03c466a8c951ae613341f78c85193611dc63e8e631681326e305860916de2d045b18c9b09f63e245b384bb1cc532166428c7d1af5326e30585c90c1216fc5b78b6309f6140464d8b6716e212fc3b08d6a992b332465593cf07d20fbc1ff8d1f192a363c6bd916d16820cc47314cc99992336431e93cf07fe17342e593c727db0a241e753c79ab64f3c1f7860d0c1e33fa664cd5b07d20fbc0568cc899b333646558d5b279e4fb41f483ef0c121614307857301f603c49f7802500864f1a9f7c5810c1a1614307806b043e0fb266cd3cf07de173430485850c1e0bf466c8112a7db17342e593e783de07b41e753e1815a4afa9edc6cf0c894f5617e8112a7a70a241e653d18b9a172c306860f1a8a0f2a64dc453089a326a9e7c3ef19b94ef61488d06a6d7003c06b4e639ade34ec14f8d069b1f18343048759104935ee73180450422355e334866d22d9354e022936a9aa318ac1084d17815a0a1263ec66318f3011410843e987d2335463e8cab07de356c2e685cb0c1a183c69180f518f2340a63eccab07d20fbc66a80f51a06356c2e685cb0c1a183c68b8c79865e31f41e793bd18f20fb268bc0f507fe32145a08d17199135161af83ec9a6f1dac17a4d2b87da0f2a691ccb31a37346c68343e987d2) (q (ReplayFast.packedGroup 6 0x56760af87b307be566c91e860d0f9614bc2fd85a11a6216347e68687088e136c2ed559b83de07ac1bd5599914e40548934753a6c21d4aacbc7931fd156563bc8fe8ab270e640db55918f12487aac7c0d91ea156360f781ed078d43f63c990fca33f17ec8cf558b832254b2ac4c6f9056d561e305847f27464e947b185db2b0b4c7c7e655838f660f7c91e837b22be0f420dac0bd036956063338665210955fe0218142a2830f7c91982f7228248f287cc5f121f155f62c385770d5252f2abdcfe70672423a87cc6df2ab243e43f155798c22209a866c50b219955de20f8472aaeb1ecc1ef9065247955ce94892b8aae318cc382556f8c7e1c12ab6c425098123562f488d4aad7147420c84c0908b0274354884525dd55a63c691eaa0c3178c83054318bc650c2ab3c9190e9d55961fb9563a2b606caa0ac1a5282955861f78822a44b4894260555f857a0ee2aaec27704de057495350f582ae43d2aadc627123d55662f780c10365354602280ad054a3544144555785d20eda424c84901854fee0ce93faaaab148c2614831820a20c2aa9c8e1113d4fd623d93f4aaa311fc28584c495c3193c0fe4a8d95c20b94546554f84fe0f3a418c831110d55364ee81ff13b5552e1cc90f0aa930fbc41045bf8db216faaa3c3990455551621090a3265a4d34027486990d206f2915c4ef2455550e06f82dd27f155062bd85daaa7f10642cf8fd9010e11c2a9ec41908e554ee6cf903aaa731ef4a1687e0a26f3f247e69136a8b716e4a2d55379f9a176aa9ac4232599480e90188f2aa6716c430b55318be206c2a97c5e30c2d4e4e2db843709ea4e4aa89d513104d54b616e90f4aa5723bc4789015206a06cc2f688bd2a53124c3f14fef8aa63fbc848552787de209a7a6c5ed0fc616dc24e40e38a521c947a6843b01c6039c23884210049549692494770e5d548e7d7858ca34f13c48d355218eb248f2a8fc7252a2154763548276aa370574a465519a9fe176aa8bc09f256d45163da9144a63b169c04f83a703fe487467d83471eea4c72839c4ed20e55456851818caa27208c3af95118f660f7c91e550f8cce10aaa86c15f07420632a85c43b0a220202a84c15f013e0e847ae55079fb211d2a82c5ed25e1540e3c8878b0c89540627e9150a9df3e6ca77842e87e70b541f954ff8fa23ddc1e694fd8d9a122aa7dcf630bb553e617b8b9ea9ef09e41dc54f58c521cba7f4c59d1fd153ce2b491908a1b168c21d850d08e153c60ff83ac9fb3102c7ec54ef8cce0abaa76c6d10b7d53ae08a87e4a9d316749969492a9cf210c41d54e591520fe2a71c6db0941538628a931ea9bf1aa43b448d5824e2352a6ec77906fa0d02a6dc09d29b3197435554d7873207fca4454d5a29a0bcaa69c47d00fd53460ff92eca99f0fd480894cd914e16ec49654c1a982009267fc3cf19fe0f32a65c7b1101153263c79090a98f111434754c58f1e1bf43f946ef8f1e1bbc3f954c38a223d32a17c4f301be50baa60cfc9043e0214073844300d552fe13c82aca97b027423b456388fa231c45e8563232152ee3929454a97318ac379828d056152de0229456a49318a492454b59cba3b5c18c8e2ca96718bc3208798a9631a2413a54af8c6218e435554ad8c5e18dc3554fcb84de3f2c13b54ab8c6e08aa6ccc637081618f42068d98a95318c431c86aca94f13ac3af84e4a94b414c3fd521b809a486aa51c33529430124109549f813a09d2a4ec04928bd526e08a949983fe0d1a76cced9067d525e086830ca92b18c431f8706844f089c11480670d15524e2ce8fe923561f92a48c22b00ce0dd2a47c0b90519523621f8fd0a5ef18b497b548b8d860a2aa44c085043e09baa43c1e903da0ab22d6c27724ca5212252c1ef06063e9a24fc49f0b5a12928cfc793233d521613b826f0d063ce277cc1ff056d3bce08683ca9d773aec77c87431de51b0633386c10e05520e3348212a9031b0c381547f8cba1aac3198702a8fb15dc2bc8374a8f71dbc3eb5479887e023423a54778c5618ec3cc5475a8ca4cfaa39c89b076d51c6315863b0f2d51be0ff929aa87b09c4a1e8276a8db15cc2ed546b8ee250faa34c6650cce1562a33c57710115196316863b0e05493e303924e927f11f4278871b127e1feaa31c43f08ed51862789356a8bf19a410a522781c6489aa2ec27f0799516e2b584d6a8b31b4415954578cda084aa2ac51709cd514e3328796a8a31de41748340a89f0abc3e4938ca89b182c21d8fd0a8973d5483454498ac61342a20c7af0c865102a23c6dd0fb951163738644899315dc26454438876231234dc4fb08221a6c30a54418876429c4628fc8a87f19b43cc52f3a74e4bcc3814f778c1a1f447bb83cca33f42442cf919ea87b0174116543ba47e1e6418283caa63718ac98d543983d20cf2a1bc27b077150d61038346a86719b43f95431a27642bc99348358e2a50bc41a8750a85f1c54984542da2120fda81cc5a30a1a40e2a15d1f109a150a608a8779068d3b563108ed4a46b16bc91a54278dae16faa12c6211e19508e0ce93f8a8431a7c35290a0a83f0e640ff826ea83b102c298858ca837183429785fb0f8a3c7aa0cc0c9019e0092422c84504ed505e1348463009d505617e9410a82718ac31986aea8230564089540f83de07ac1bb540d9d823b2c29c8e20a81738c477d85391e05) (ReplayFast.packedGroup 6 0x203c57b4ad58bbe17842f28ad4a37706448dd8618ada71e0cb4556d1993e07829e4c5e527925b3e80a88f10c315b367d982130cc611d2664c1911991406680c8fe8ad97193422880012766104ab64c2db1d015b1e7ab9048ad8b00fcb61c6630425528619d94a0ad8300a403d56bf81660a326e4d1051fd10a8e1518dc8aa330f840d187d10c1a5462b5ec1a30fa2425c8ea83ccad774d249cb8165039544362d0910caa8b167caa256b987a6325417b83c706e20cf419f8221043e44143ca878d0506191264ac3d319295ade365828aad6b3b8473883131dd95ace774834b1db9589e47788fb1136438c1db83f505d2589a8bdc7bb032221a41fb856d22f5134e463905309a55ac63dd87f91e7a23dab57c5e92cf9408e1c69022ad5b17c480a90352092565483456ab90aa24ac82491972b2b0454aca56a9a3aa1b24344870d0e6a0ea424394a6a67b16842fc933d21255a9e7948f55232d53ce82988c70e3653cc3fe56a58d861afc1e656a38e1a004c11556a1866e515ab4fce4f1cbe08f4721538f871e284a151c2a3271e0a746f342a385460a7c6e94dc99cda37249c7569d8d164942b4dc3ef1e4d5a663d48354ad2f1b2c1435695823e3d62918c6030bc248c28f4c10b028113563d9880889a71354269856923d15a4e181835b004a080413950b78ff242dc1dc50e1838206fc2b5856d0b7216ec26b90e10ff95a461de8732ad1f0da40db568d854e517ab45c1971f295a260ab9687832221a2812c55f20495a161c683f4ad071b0c7f25283a5060d02b40c5e50c2d52461b886350f5e5242b3fc16906e959f60908f58acf70dfc1f84567a0a63e042b355df838206fc2b095dea6b3219c9ac88cb0aba1352b3cc5e30c3159de47890352ce94b9603092e4aceb178cafc560b88060eaa885c38d221557f60d2960aaafb1644afe548f8a5255f290fc7af243d1b0625486c0a58f164c96352e98eba4ba27eac6cd291d3f4e1b483bd1fa63f541464c9583d23252b39c5e319f925e604c8978a663058499848bf89e622fab38c4810d9d59be2f1944b2a5d59b619887710f3d57fe2f195feacd706748298f810f8635f2b2dc7132cb559a63889134abcb1834af2450988fe1f2c9f38508accf1a241d445098dea1424aa08f470fe619acaf0563d82ae58f2b32d1e32cad598e08a89228acf06fc0e085bb0acd59863b387610985597e37c851b0989597621e846ea2f745ec452565b91de44d67c090530ff21fec2dd9134acb319b43cf4f61914a22b47b0905321064b5c2b353f78d264fda6e4c2a11b91595e4778618acab42bc0b95653a5c252743f956518806393ab27c30306e9129618284a4ac9b1eec3f150d5a1aa05dab25cc7b2c7e2f82b24c5350a660c2ab23c60d0fa24a1426284c10cce4342b22d55b0f09590e3dd93af238225042b090832a5d47069d7894101be4702ae1c7bb0ff1134690c84d098030e244934bfd97fa570c6004bfd8a022ff2a1ac3a328691d5e38987570ff22504b20d083202e4c9c2d888f6ac7f16640a787a925121d5c2d88f3eac7b1ea479f54318b3250c2b1dc0751e4158e6039812502e558de21a84eaac6b1dec3bf88e6ac671eec9d755418faa1c7caa05631829e0702b17c5992a5d5506305847f0a1255048d4562d8ef61dfc8ce54f389e253caaf9c3a72be5510e2889442ac4b1a8cb12562b83fe0cf2b14c39904ed1b4e3698b958dba46725b6cb9503fe2db2b13c37d06e9589634e8644ac4705740c656218f1e1fcab0fcbb709f22ef2b0ec4830175586e37c84c50902523c15956198df6495a942c5312509585e16a83f6ac2b1c9494356138df21312af8d5f1128154267c4866f2a1210c2941d28306795846a5288ee999b057c1d08cccac1f178c804560d8dea146c25f560b86065042a1cc1ef28715826285960788fe139ab02c7010fe5482e26184c50a9e482ab01c7bd2c03178ca9795ff9eaa1f8aafec5df0a7557ee29a8533061d57e63de95f78db21f8aafac47f0a121312af9c09f1eb957c6841861aabdf146c3b455ed8d5211ba943c47f250d53ee297860b08fe14249d294faa1f7182c87d55eb884a154a7a3c60b08fe14249d28f470de21b9486855e99fce3fac84755e789020a22282c47f0a0a48e2af2c47f0e524342af1c5e11249578630593a521a153ee9d194faa1a319147b190d0abbf16c430a535990ce3e0446588ef26b149f623f850924f907e623f81f8abbb1c9499755db8a2e49f2aecc441121d49162f29244abaf0c0c089520389ea480c9cf486190c21852ae1c5012b85490e2f2924327912ff627c8bfcabab15fc0ae90ceaba711042c64939927203b2ae8c04b08e124fe2f0893eab9f486430a55cda1364192ae5c1210a7d133e27b84ceab931c040698ef8ab8f003c0108140a3db3c7c06b407f892201fa2d9c5fd0a3a027484784190f1211cc35091ed24c915be2d9856eab8b42442ac859f1f35570e27a8c0cab83199c7dc55bfa08e56f6acc83f4ab770434adcc04902910ed602583b4ab6f087c03555b585c60fdaad9c44500d545063d99140ab63367c1fb55af8a02186aad3c5fd2b4d56b63088824a357154c8d59090ab57490445655a98bfa034c3809550ab4f1bd47a455a5914e0feaa0ac133282924a608a8928ab47055c0e055a18a2211c2acfc5a702765512898d1312121))) (q (ReplayFast.packedGroup 6 0x48da6e6c66d2cd9371ea97855f236508ce6e68dd10466371abeec59924ed44ae8a9912aa97352e421857dba1062e62953c26f254e09dabecc22d1ef14a760a8929cafaf4e7c21b92a8afab0e1c83757d385ba5ee2be8c7a9127d5f3e454906eaf9b0e1c50954e5a9ca05da20ec47708e610747ec57cb84663ae23e3c78b0f8d5f26be481db14255f265d197cb03aa5f245858aa3029e5a1ab22d5cb2ede195cb2257c985ba5f22be5cba310362e32be4c81717415f1e3e197b8af8b175c25f57c3875e4f041bc57c18f5e0c141ba51f98da247e2bdfc13d0aad413689a904ca27f0f5c89f56bdad7a4772bdec6170ac240cabddc15711265a6288ed1e3070e4472a12c6d728494bd697a92f8af7343cc3fc509d808642740a157b7871a049c89d57b5a69a4b7abd9c1eb03d209c2b4ec5eb22213ede7db969ca2bb0e1c8ae41bd832210e480181bca61f14d498757b1881e4ace2fe92b2adb71dc4b6d4c0182a23002798d0eb1e615ebe37a84c290c317940c88860af5b0e1c0a897ab90a241ec88d57a987b60de2bd3ce89049239f2496c47b12595e9673f8df9058a3a42bd1c35f19a15e862579254af3f166494554fb8bf253eabcec5f12d295e6e00f802303524a124faca0d02ae27d2447c7a902ae1f0c175888eaf33064496d50afa15e4b222d5c4370b555e5e2f79694af2b014c228807b1212188abc9c4e50e693f8e0238fe2af231984904578f82de00ac03e407980a600bc329844f00f212527ebc5a1210900de01b8fd6843b015433b824304395e362fc934e9a6f041469b578b8c761c2abc4d15b20755e1e1c692b4af0b06442f295b0af073e242ab57819236208abbfd0a30319363e49d88630f86363abbec1972c4d4d3e026934e9e870e1c7a1567d8bd659f2bbdd1990b195de61cf87b306f1463eb35918eaeef067443457758f861fe2bb9c5b72e15096610c82589b1b1cf43a38d8caee3064443483f70ada22944539053202a449c8b047c78f8e47aa978c5f125e15dbe090888cac2358445cc576d8be2065c45e96aaaed755642dd9504aed34a4421c55cb8bd6572a8d7c8d70b7646babb3c13f2a895d962f58121035d5d8e08683c6a9e71eeca7957618bf6176ab39c1912ce55d7e7c09252aebb215480a905311e25d6e8b0855f0c2d5d661f78824aeaf06440d988551f02414cbaad2530ada46caba9c09503195d463e1916712762274b8b574f8fb2209ab97c1ff2e5d5d36414889705b20e52ba5c09903195d26363848aa9cb42b4a72556b8ac254ba83ed07d2e2954feba385d70b8e14747f3956b2b3e042c8f480cb2a7e4412ba3c5d70b8e147420e80d1098147f62fe870123f95d1623f8f51087613040778470a94319b4a50574383de07ac1b8574183461f441f083cca99708a466894caae0f1c4cb83906eae7f1974381573d8bf2106425f4f9d862e3e72821d0431e7a494a167c2db0e2a0b3a8c4d1890c2d44be64a912eae773e143618ff305155ce682d8b98a1eb064487a573783de07b41e857358a660c3245dcb19167a1e0c59740799176210403c49a98c1a26a2ab8c6292ae15ccea3891c8abab308460b878317614bae0af815b07c9496e0ac95d49e5b06443dd90470ada4042789c59b259116ae0a8928b023e213442788df202a16d42d581b08e733c4c7968f0b0e723c32789cf0f1e261d1478a4eed9dda4bac92d8e909ddb394473682951c953b5e7768e2c86370c6c18b83211cb50c6e72e831b1dad5cc677b8eeda1023bb2b97d40304e201749a4572d804a3f34a2e572b8e3e48e2b94c37f2025020e0af818d06f2020c04d969ca29717ac8a557278bfa1c047a44f9d872a3e74b70436586ca089aafbc5f12bed5c9613f8024ae4713fc30c54bf832e4ae41dc80bd297d5c8644d9714ae3f1f0c9fd571dac8225048b9571b833a4182b8cc14903195c5e0cb9436ae2b1ef4a1b57138f7a0f22b88c37f07e95c3ead583f6a483157c920570d8f76178c2cc861721ba23bc47888fb0f4e1e94829903521c61fe43f187e107ea1c5c328838d2ab7556c3c3570b8ad2135ab84d197022a0ba43bc8342ae0f44d445257058f7641128e3d1c70c895bbeaa596eeae071ea4adf5701a2e65bfe4a196fda1c640eab7dc06904555be613c82b0adef178c2cc95ab2db922863de88a10fc13d864528f611b3e479e829855f23cd5bd63899134a08b0e1c8225271a4e22022b79d135231d3cae2bf85711e555bc63788644a407165c21b9202a147428c8d554938be6428ca4940d5819a0354012535789e24d5c91888eeaddf13543d993c106f55bb6ac687d10f660f347d28fcca4bb101492e56eba8d2156484884bb0b3e4822b74c8070e615b9e3418fb48913122436785d901754f6e29885330b9e17449ed56e58cc210c224ac495089e104ab71c46308550d9e147870686cb0d941b34ee18df2130a18cc3191c1a39c418e8e5a86330c64715831b1c710c6619283191dc11dce3b68773068904c60828130adc31dac17956d1805e5b4403d56df82ce13542ec81caadbb0e1c1fa52c9870e4b22859c5a71fb200940458470925b0364a5d48358dae0b7441a48c98dae17c43dd90b3125a2322a15c0df037e4e54a15559f8136169c2fc84191fce1474acf8471026a3f6406591ccadb70ccc78e47998cbe1e62b6cc48509d55b5e08581a8adab) (q (ReplayFast.packedGroup 6 0x23bc993488ba31623c2388c525064e265c4d881db22da27044d3859709ea258c2f2861511de3e0438889d52cd259cc4e4814b13991c4631e86410c6e18bc79a898d2fde443c4dc93cf1e5d1496292871103b62702388c9630a4a07344b58191136226bc29281cd12d617844d1847d285514964a589af136214944e084f112c646044778f810e22074c4b587f7829e06449404711929626bc4d88327132e14944e084f112c6460447788c7133e077c388872b13191c4688180d926121c3c388472b870e5ce2292c963129626bc292899f103a272493989a7117e26e46b18815139a23244ea4525935e17bc4a5840908161cac4e4852b11f226e42ca81210fee13bc4d385a30a4a11c44bb806d072205c442790150d3206b424b976e8fef252c47c89b9024214ac2f784090816222c4d381d50b461494238896b12ee01b40c883910fed23e620492cd0ef20754408896b13aa358c80f89cc9117252c2048011004626e40a181211c7d1cae4a589af0c7a18bc39b84f324e6269c45f89b91ac6273438194248e23544438d89d4864f0c9c38881d312d51c464b18711064e1cac4e0916f101e2752395d1ad0e230c9c4d889630e222724395881d13811cae4e685f1032e1ef420488f912961cac4ad97f1135e186447788f12462156c445495b939a23e44a5872b032e1ef44dc852d0b224d5c4d789cd0f7a17c44dc927f11e240d43f186d1032e102469e80bd2aa923e60cb897f173226e4478901522211cae27a88f9134d1c464e689630be2065c4d887110e565f8cbf889c1135e4be44ad89330ab6420c9aa472b8e22258c4e689b1129625fc39589c092ff065c3de84090b322e64478888b135e17e46ae472b88124a42388c963064e26c40088023137225fc4e0900d1296050c0908737064e26c431e8637102a275439587111c6d40364d889cd12c6065c2f889b90a5a256c4d7832712fe27042fa8609076218f432088150fae0744bcd497f939a065c2f889b90f7a164427c900d0c2a261447788f11136405481a91112bf21f8c4a5897f0da20e940cb87bd0c82412495c8115017a4ff494151118bca44426aecb991aba23c2948c7e5259a47e608a877912a946b640d83269ac3034c3824d5d8be210242069015206a06cc8fc87e29a3f102420685f926f1222e81a90150bca065c3de92b926ae1f8c24d8d5c8a7b169c4d443278a7a267c4d883271372222c4e085df12c6347c4e484f90c3223bc47888fb1f02414c80a90e32fce21444ea894b0b4e34c49a1898c9a3f0c9c4dc88f91296275e9488850911714f4445894b11f249ca445c53d0b4626c44cf83271372165444588171392258c42881212cfa215442c896b20a642b4964898d1ae61eccbf389d49117267c29e89b1064e26e44e689630bd21ef42968603081210340cb885110aa217c45e893508fa26bc2fa851925fa12fa193c409064e27043f292cd022a1de444589cd12c625562f8904910be24d4834488b83b6358a193c59f12aa0c9c4e697f1135e13c4b3c88f1206a23e497c89c8864f10244b185e50c7a190431b862f0bf645a42a990851e5e04543bc907f10aa216480a9053111623c4193898d2fde275430b87c30abe45824aac94b0b3e1024008802312aa04544eb85fb1ac242124ebc599139a178ca97918712c525562cf84090aa6155c4b185dd0bf61de45cc944b139914f64d884090a7a25544eb93cb0bf627244e089a709f2165cbb6894b2b5e23c480a89630bca347c83f91ad13095db62cb84090b42258c2a985e5022a461cad751ad822a46b29e5c99f12aa14f44d889c1139226e427c927f25eb5bf447d50558d2611524ebc9550a7a209a4aac53d133e25544e481db13ad358e20480110046358a4ebc80d13ad358e3f292cd1ac31e4c0a049d792c6252c4e689d7131a1ecc6b089b92f1221426b0c9d7131a1674b568d7310c641e44b549d7870e05441fa97ab114e5ab44dc495b8f7a180c23e92f492ab14f44e4899f13622754b7f97e68a7b26c44aa89a712c6204429e8641076218f440b87d70c1226bc2fa81d52f3514f6408881713ae14ac301847d09de256c0b689cd0a7a358cbb6495b902e14ac204894b2fc635844dc453d8bde41544a589b9082214f24aac9a7133e26c44e0859709ea255423e85e128c223bc47d88c721c64f2c91580d90e1e258c0cb97f51f0227549a1898d12b657b44b557f5a8c223bc82987c322c215949ab5343a4260fd44b58387039a252a4adc19d285525564d889c109ea25544d7863d0762007c14684090296148c77097f71745255631e83b1003e0a3420487bd0bc64d0c4789015206a1f8c36897f512b6148c77089552fef09ec75057f588124ae405e9555135d5fce44d94369dc3148c0698ee0afe317e485257ef8a62102c2d089a8afdb16842fd8552adbf1f9497092ccabdb0f8cb6f45258812102c2d185252bd91a6e2c8869aafd723bca3056b58b2e13d4430431b86365ad2910d22124a5275e3e187bd13ad5fa6278923111de59e2bf3c7c30e221fe28aac39122a94a163e5928491ab165446a57e58b42154a942c60f03464a12bf1c5f321495efe2d097bead8b09acb624d738c1e059ca0e49a389da35cc4d157e18ba2172c2c64c138e2a304abefc5fb210951163799444acdb199432252378f66209201bc64b08a200da6e8cb99023e) (ReplayFast.packedGroup 6 0x335e0528d2d191e349414785d30ba2335c19883cb26c5335e0528d2d1a4a0a3c8ea8cd721ad498629985310cfa198c32250d786fa0d0468e936305ee23f2692cc8f06fa029469686c903da14cc2988d250d121914103820b0cda334486b93629a4b323c0528d2d0d9207b4299853124c21914103820b0cc634945a052619a3a498433e8c8f014a34b49df91d524dd4efe69280a51a5a07b42988535054e082413f802524de016405e85cf0a5e17046b48d6d192653fcb658d5f01f2131490d5261814a4984696526f857e334a66bc2bf19ad349611c82531a49323e647837d067a029469683bd1ab1323e1be80a51a5a07b41a38c8f017a0adc688868924c34f348d1ccd319ef0afc68e4cdb99ee126c6794c8f86fa029469686c903da0cf41a3936305ee23f46478c7f053a3412647c5330a6249ba63fc271048a2d02570c6bd0cca1fb4382465995c207f432c8d90814b0294b8c82b90576356468e968f19a522be019803119c510b6297857b0ae25704a87804108ed02960528d4a83cb188441340a599da0af4bb78d5924c20414457803305260c446b88c8f277e0aec4398d4f107e211c14980a503ca14bc1af97a32b2609848d18c7f00120144417807b01861014224848d085a336a647c689045e091cbd193e9191d498645781f105d20df419e4d118a6614c493048af915e3412680c6d10d7a3442457cd01057a22bcbb74f2b84ba4fa2457c2e905260aec0f4837d0a6614c4297857b0ae20d046768d7119a619b434493c10c8a08bc12f81ff04ba1af46b48f2b192653fc6b696cb2a9a1d1c6af88af1c86212a680d76f1a020af415d8d4f04b635c49e08cd29a035dbc6808d0906be0af415d8d13036e331a686c23d1a195dbe15c8d1cab271a24ac98fb4aedb201c1f64d118a6614c40f586890456191410383430cca3442b95cd392e330af46b856cb89365102b4fc48d243559a60ec8142acaf14bc29a857f0ae25c62b1cc2692d855836297857b0ae211d423b84b1243556e629785352b711a5e224884a828f00fc2978535066a061c0a342378c9e08dc33b8696abd7114c311525f8cfa497aaf2c66108e1524e299852f2925572e1cc822ca4bf14cc298865d24bd56be35e872eab23014c03d54538fda514aac4c5cf0a5e1704912842cab0714bc29a81830285542629785352afd53fe676816f1925322e673816f191551b62b8946ca9fb17e4262429b9d8e374c14d8e90a9e70a741508d10a9d73e6ca509084a9d3082c19f50ed87222d127f6c59321d93bde0c893f89daf182c2bd84dd0bb538e676b8ef71c1a0c8471c43a98e5a0ea47f654938cbe1e7203ec02d03ea327c03e544b821a050aa24d5ff0c3549660d19258a88300bcb6551bb8bca46ea284c5fd0a1123662c888d8a85717c4b26488f86fe223aa12c15f2ef1505e2ca976ea7971674a4944958ca6125234dc5e10d353f161538fc49a6f0c7469b53358b2a572a93ac4852e551e663b687989c831f4c7204d999b320c9a7a9cf53064d354e1558d52a44302e4a7e4d579aae0c9a6b3cd67064d487e7da86331fc9482e39395e481c7359c0714fa7ae863e9a7bbc5c329fd3d162999440934b17ec9054509934a1422747c7d12b05158e301856284db09b4a0b4e89809a5422742c5952c713a0e0d38f769cfb034cac44e758bfa5832724c5e924e9391e2cb95ae9c87027499a4e418f5e56426e2c5f329d11bbe2fd86ee84cb09949f44db38bca48826d7c19d0bc656c26d4c1570379369e3e9921e9b4b09a4b50424d8bf257aa120c241049a394c11e8e74849b08dc1188ed284833a3c74182491c8d08fe11f82411e8a094c1288da6848308fc6d28e7d04aa3a2211fc23f048208ec11e8db2848308fc6d482431d7108fe11c8241047e36ba122c2451b8a5a7c11c82411ca9091672097a7048a09347424e419c8639041298e489b8b08c411b97ca9b83083c106862b00160a2a6dfcdc11b8a0c5c6df537983420a12863c62d218d33262f28cc8a6af13c423e944926ad4d0e06986f90a463b843b493a102054c260ff83a704dd4bf61d3974aa57f0e9431e8641003e18dc31783d3230a4ac417b90a5078e1e5c99292af85ee2e7c14452918f764702942c5e51ba1416611a9058a5071eec940c14f208523e631e862f11f149ce2f28191246311f4278942aa45713d48d6c5e501be33228c8c7e506724b328c5d0850676154a8c0c32f066215628b6c1410ab141661518b40a01b167c71fc4090022008c0a094b30aad236609088d89b3717ec9424d6185ee0e5c94148f9a57e358447c4d63832206fa6aed2af115134f62cc97d520b24d5268fc11520ad134e2699656936313c42f0855f0ad2185490c9190935f026c7ae49a784a609346cd49a38b2e48ac46397ea92ff53cc477495b81be06fa22cc69308b1232616a97848e230e1c955452582424b22193c3270812103429889970a4a1c444b593e3139a258c2f881d5039a27044a58b9911e2405481a895b0a4623242dd87e30da2555425f80bd0bf206b409089b892b71c444b581d5081a14c419389970a4a4f8c0e9882691f3102420685210bea1302464c5e5222206cc4dc80bd1a3d1c46388894b0a4a26c44b188c9138222fe2f288bf0fed23260c88409081a14842fa84c1017a232442a8f810fed23262049765137253ac0d648bf9f02))))) (q (q (q (ReplayFast.packedGroup 6 0x36361d397529b0f06746cf83f49ab317c48d84d37a59a445c7f44d25870e4b24690d0ad2f9d344e1f092589a230cc4a2b46538ca600d42094d0d940e2d841c38b529a130104ac44d018c9e093c78d4c9d8c52327267cc5fd098933de2fc90fa99eb17e486f4cf39f9a3f24aeb4cf18bfa1302674c5e52d9e06b2672c7952121338e2c78fef19b74b3c2c8859514c1335e1918e3499a3167499c4cc7abca1ac2662c8550ac25d7a64bc0bd2df1323e00491f4990729845248a571346293a5b4c6f9126f034c2624913abf25c8449549118b2224da482c22106f123a6817911091cf002c8ed48b982be3edc1bd48b7a28a1912459cb23279e2fba457d03f14f921d6280963a824f049c98b436586ca0dea41ec6610cbe4212419c8ef2d0120c62f29311202a44045fb48018bca4d7a370d42d0fc50416082803110625b820e8cc6503a22cba34ad049255a5c4a33cc1f304f6392a33ac7c5104d19561c5838d140d192605682a28857200475f87cf0fa21ffc4008f01057a0b0c21542c99cfe0b24764436587420d92298c38d2e71131e44d88a488573804b5f8e9c875314d4b9a42f18f8609861fa9047248222b2061c0a3108e030a0fbc7bd032e554c1dc41e387360632052c0a50e7a1d246c340a59b261d0c6c240378afa15fc9ee4005800a00dc0528d2d03da14cc298857b0afa078c36181f71ab20bc47e982610d1e59b41a342f18a6614bca298344846314cc297823083fb0d1c3f68d0283ef00dc0528d2d000a078c0fb87ed068e0d1413081fd0d0635fc1608d2084c314cc29a826083ef1d8432e85d10a6614d42be81f5068e0d140fb880904c30ef41ac830e83ef100c41041f58a6614bc3cb41e383c6131c01b81f51ada07dc17882610936357a178c52f04c2123424c86491ac909867c386b51ae107de39e8d7083eb35b40f18261000a02f415b8311115e131c0fa8875106600dc0528d2d05e20c446c686550a5e35c46b48cd30d6a0ea40fb8f871abe1124246842b0c563f92324c6612dc5131e0028d0484c30a7400280a51a5a53cc14780371a265a0c1304005806e029469684c703fe001420b86751ae1001626381ff000a078c01b80a51a5a35c43248675ad060b0c66944c7800a078c01b80a51a5a131c5a082a70c9314bc6b68d711ad2363435a86750c921a5448288e907521b84b4f8d5e898f15ec2be828f082e3e246768d711ad219a434b8d5f00621d04108868f007e487c649979519a5105e1508d6c84631fb43cb4005817a170411885cf10da131c0f180370a5e00141358c91051e35b46768d711abe194c1d48031093624445b488b70a72104c6ba844912f61a0c1608d1c800b02f4118886d03c600dc6b68c9319da35c46af82a10052194c24d83a91222244c45b883d108e105c06180c7000a048403b423d86962f7a118c0a51a5a1a5c341803703cf34741608d7083c70294696822f03ce08ec0f18231054e22ca118c1e7046234120f1c1e7046234140f3823d0472078c01b80bd19da353c6b68d711ad20ca419b86b50cf221b46a58d751abe1dac3288539080a239c45c841691674db464941e783ce34721d4c73d0d6a126c37042618586331a0fec1ed0a6614c413041e783ce07f43418d05049235a20fec1e7045e029469693e9045207f41af8fd3067907f66848247192d079e1d48f2b1926320c0528d2d07521a5c0fe822f04a2095401880bd1ada35d46a78d6906525b9c4368d4b19a6357c0f381050146014c2028539105222cc20b4c83866e324c1288d4e90db173c29785c12436212c23184c48d2f07b429985310d8619a432243a98d060ea412a8d688753324c0528d2d007e14c429a81ed00ba00940598cd3006e0bc61618d7083fb00dc0528d2d03da0c44298853519f207f41d4868319ea0954641803f00ba009405982f087530c440528d2d03fa00dc67c822f1e56320c12a8cf52dce0bc61618cc483fb08bc0f685330a6214bc4578ce3053a09241238cf519065b9c34193a1198a33cc051865b03fa21cc42380c319b60986361913c806f02946968697006e323c67482f1198a100c0f680bd0ba6173c29985310af615fc15f8ce50d12335c130827f056e5114688915f07520d1427292332d2233440e583a70c42077a178c037191e33a42018697006e029469691d5017a4f3415b8cf1077a0d143ac88070fda208201bc697115e323c0528d2d03da02f4188803723aa0a3c15b925f19ee34746a78d051a0207d4436888508060c446ac93cd07620ef40e48d4b05e20d24bb64d018462343267bc6892b2634441a34037a4de33dc34b88af191e029469680bd006d1966005828c84c31a2439980132b9608aa01bc28f0d9207b418885330a62353c6828d1d056e1a2492f86451a2235a432c8667068a35d44398d5f06b622e401b822904c2324a67bcc8f014a34b49378d4f1a3a335e344870d11fa004caa34697814a34b436481ed24c2335c194833719ee34046a58d7519da35a468e823d24de00c40f686c924c235a4298852f0a6a02cc8ea93cd04120ec40128d3700a201644438c93117220fc01b807b0d2e357a680c25b2f4533de66b8329014a34b42e985d107964f348d186c903da14cc29886890c8a082c9b14cd79a9e323e0528d2d0d920df464781f11a4a0a3c15091d519ae4d8c14483bd002635b46698d0119ed) (q (ReplayFast.packedGroup 6 0x209437a81b90bca2efc6358f6107ee450c1fa82d516ea0df42918b9b013239f477080d32b524a9442582b301661aa449c89ae94bf5ed460b8a5f17b206442f28d9f1e6a3e0447796810b2e5e14619900722f20b5408a8b75263a2e6a52fcc172f6a297c4058bd9032217946cf8c672b6a455c5cd95c916e9297e5ec85e518d61ea494492790b2e1c3c38d8a5eaf6b305c5df972917b15bbe16c9784ac3f3b847d98e7cab13076421354df98d659cc6344bb7a02a40d40d987e3017a5162596c51b29bd297e619850518a5109e5718bef2f6a296c52f8611188a2edc596860f02ce068c88183dd01d203e40788427177a208a628cc69136e5c325dec2f70fa25bba213c3270c221e6c6d38c172fc6209c3e887b32a225cdc3ac90652aaa106c21385a91f5e56242c64bb7af6a296c52f8c452faa440c48d80e901f25f9c60b8b9911de231c88180d912365f8ca88870f18a22edcb0f8bbd27560b7423d8d4127c531465cc88fb21c623c480a88ef118e179408f838d256a0fec62881b0afcf202c60b97e398d65f2e5df811f071a5f2cadf57d5965a296a628c5b90ad60b7426b8c50af9f0b7427c8e22af9b23c4b4057cb8ada4ad45df57b594b6074c59657a79f9a03442624b2da28e2cba52fca5f14b62cb45ec95ab15ca5bdc562515981964562ad5c72b182d434e8cc91dc999f09d46678272965b2f6457181d314b62e644778f811e6a2cba529c1ff1cf9291627c8a4521a6294a52fca5f15c6296c5ec8b9911f6438c5968c172faa319a598c57f23b92cb64058c6b2c22305a58ec59907ea56ac8224a5f83a6203c58e8a5f17b62b9c9478b30963b206452d8ae3165a451c58e4b2d973223bc829963f25422cb252fc80f14bd56ae2d795aaa55f0f5ca888813072e41ac91982f7230a1b2413f85d7034a39548af9329255e32548e79484a633067498c9078a97f1b44988d3fd068143063de94be9e630dfc9c883f50ac2157c79888a48f031c4c16e96f28efb026c98846b5890a139a082c1972e2617c48cb904925724304082402b829e1eecb42877d0f020e3445288a71152411c8088f81226a40d4856855f0f4e06640cd96312c9a435489d86b500a600ac8ce45f7a0960e1c2fb54ebaef253aaa40c2b7055a5604a4057a3854631fabcacd1705455de67cd918aa40b4d3490244598b3601d422c4c638e261c5463154eba69a53aca2b95c4aedf17d487d5611973223ec87188ef21d60e1c0a887a92d320fe41609610aed34b9c1568b40abb31c8caec5483848a08fc01f9482ad870114b61576183de07a418c575f846a3bb45a0539b89f64e6a32ac65521d92b5656a8616aeaf4c7c23f9312a31316648c450ed944243b45d857559d960a447544cdd99ba2d02851c5a1030e428aba9c5a12e6b14bc99691ec9d433a8473447b78eda1eda989c0090026035a33bc0550cee4c4ab90cea7058637da1e7c7cb079d373e2068dce9d433a841488ec2adc7102c20684e3064d5b3e1348c7cad973acc6ed82a11dd15a7e17e8fc6ad1f102c20683272cff145cb36403b815a00eab36c4e323aa49b4272563b94fa4d1c56e54d3a5860842a53c69f0c891dce3e582ff0f161dcc3bb536b8bce3fb274cce5d1d320a447594e7b9cf60a4473f4dcf8816529c1934d3b803a4daa301c60329a534be7658deb05263aa2659cd3b1a5e0a4c659429b8536373cb1d82931bcd58ee7528dcf85420a546e754558036003406b403b8076035a74dc2bf1cf53a5e29797609d2b003c01081489c9f07cc1708e4e9c53168470e4e1f81d2515270ec5fb23265ed4bef4e1b8bf6156270bc2931c3a38a418b8e1e9c2b385470b8e9b063a3a5270ace151c360c5474b4e1586460c5c70a5605823e5da2afcd7b52109579608881a89fc300340888fe0abaf2e6451755cb8d164b4412255c1829e4ec2ac9d5591eae5182aa9c5fb2a894d76005935caa9b060c01e8140a2ef45dc14555478cda499aa7ec57f0afa0dd2a79c03f041953762018276a3b318a48ec54c987ae1ab47d887b12479514e33186aca84b0f6ca125451829e16646d9544b832e1f7aa15c11528a13d063d18f409cab39541b851b5a30a544417b8e558d123952781c18f24653b6e3e6876d101123369df8b7a81d703ac4664eb9878e46d41e64e5f8bfa581272ac22904561eccb3f43219dc6399472a8321063e3c0c7f58e309cab3b8c73283131db524362fd8f488497243412582511ca9243675c82471cbd1ade8d987a50f4e15943dd86050be2064480f917b2eaa5d5c4319035105a50ac35b86510542124c48653bfa77e2bfa9eed0db098e5c429dfcb5716ee2d4c2f1819d02ae2a440de921324f604544318f8116ea405481a88ef0366178c3de91970c2e59e43f187790b1e12648498b6aa6db3cd47c088a520754d7e79a8863113a5c4c17490350be2401c08a901329ba41a2988c5a7223d4b3e37c8ee101a6148c73e82b310963f54a7e52ad82ae3cfa937c00908060814953474d89fe1d32930c7d107a106560d681b102e200a40ca819300de001a92cc3f7114a22b48fad0532106371a8edcbdd15762f648d8c5e52347461c794513d97ba3ca45ec50d797e63ca45f7502f828a512c19f4fe5851249b414381a70bb5392e7258d0c9fa75f345c44f879e3e3fea78dc2871d060a22725c391070a289a6c9c5fb2991) (ReplayFast.packedGroup 6 0x54ba662c191229633147ca558b8c6a562a522c15b0c1a29141bc5789a06a26da522ca4523ee57b42e8868b1f6929161f1815b0d124f0411581cb00d2174c4d442e5a02a227481a8a44800f0b9406d80dd02a604ac003577d82ae21a298bc12d262d5c268a5915b2cf52fc65ef8151070e5eac9558bf0948f13d4523558b8c761cbaaadc0e92c11349609085951a49433607490ccaaaf449c3f15473af1241fa8bec7bd2ef93da62f58b9911e21a64a0b840f206a405409083e302ce449c88881ad0fc6063c05e86d1039603e4261445989ee11627abc59125ea185a172c1910362255434a8855202a3e04453903307ea0fdc0a982e51f391c460a887108c07256c301886298a33d5c4284a5b870e45f496446e185ba1b5c3704a4583fe26da4d9cf9d28e51b8e3e395030dc63d22424c1311092296c59789b3228e204463249b7ae265c2482449b394b63da44248b2f25f621ac4a189b3136e04c439b8c6b2aae1adcac54849948a31447b48a5b03aa31945cc88ef118e21243958bd89093319442491032a220364074870f2616314a628cf69148a296c0ea8c65136631acb088c5117b2246cbe54fa19f42556ab09c51f2c2529167b481312506296c5f781d519b63194522880b18ca2fbc63496f72a5e1ef45ec816707c61eccbbe558b902e31a236ac6f90ed104c636a81db02614be6a1692f8826331949418c170daa0734098514983225592711c0e500d5319e0cb81b28dab319c52d8e230daa3da4bfb838720de229482992a1101a31aa711ca5b0daa2f640ea8f692fee1b547118bef101a31ac4dc89b50fb22cbc0c8814f24a6218c4328f81202a42b445295b52f92562c1be838d07222efc5ba87c705ee07fc5cf833d2116410c08a855f0b5e05cc0d7806d017a0ab414085ac9c472034b808c6a8f57188471146d598ce296c7b48c650d734bd45cc46278f8a03a4394872703963ccca819148843717c40cb87bd07ea4f7445288a721d6226c81a97130772465c3f182ef0d721b543c3891f0c4e1eac10d8354998f331c35649fd913a27f2bfbcf692506209c0ea8b2f18ce296cba3c14f23e30b74b43403787be0e64ba180369ed34a0c60b48c5a85e47c43fb403785ee14842fa951107be1f44aa58399006e16240b1816906e20884bd3847f118a3da487d94c1265203c4ba38205098a536413b57a7a2be1cbc93084810d7a5e9abfac4850d9d56ae308881ea5070764941500b873e402a7aac4ff2cf23d5497c528395c656ac40e9282afd73e0497d57e7832243e2941d5ab03ae56ac40d928314b55f5617e9328a50756ac40a8c6b18ce2cbc9418c68af7b18fc39757b58f864a02ad5cae303a6555e52d8b2f228e3192a71c5d50bae0f2aa2cd035202a5daa8cdc0c129c5455e17c9328a1b73edcbd450bf98d640c45ec508b8322466a744cee9053e39720dac341056604540da4c9787720af43fc4c8188023afa489c1970be2244a622c27928b124e63688ef890930f64571441b8da2325a018d08b11360edc01883b887b30f640e68c4508360f6486d8939182e04c68ab8b2e8063065c16e903b04fa5594453901520fe00c44248130927324e46404cfb8b8a1754260466b87363a241a3866b19f532060cb85e5182e2e6c5978d9f2c2d24e649c90bf0762555c64095aaa45b215480a8f8111e25ef2640cc17165e034c29186f9032e17941d88d9f07ee320404d810305664f34596962699033b8429186f901a6212c158839b07623f5426285c5245a589c04c826f020609dc9e696e509aa04e4640562785b22dd2916d4710cb248b2ad5c6f90a46034cb0f92cf0566026459693cd0205555e40590be927342fc5ec89391016305c597935f18d124e660b8939165d436e0ec83d8a17f31ac8b78b2e97b7226c86d4a5daaae0d021ecc3d914ba296c5cc88fb21c6319c81d8c1685970ecc16582e9042e0dea52ec41b14b62e644778f8120f2074c5974a5991de23c444d901513fb40d408243d993fa106c1ec8a5914ba2e644778f810f66065c83c8c17165e202c0b383e318d21ef4b134a5d869217943088cdb0c2e23bc478889b202a40d4405810514b9296652d8a459732065c60b90bf18d50f664098a5b173223bc829889b1f0229141cb9079165e059c1ec881918d6459c3d18c6906ea0ba4b894a4594b620045df49fd88363114bea8bdb17b256ac0cb85e51472296481d88ad1b3e420c4fe8e47148a18625edcbdb14b620044078bbf173223c481a901511de226c2f28c690f7a5c4c82487e105d204543bc840306812f6e52d8b9911de414cbda8bdf22e62f6abead7d517b256ac52d57e3ae2a131cb0b43f3870e0fcabeac41b0bca184466d861711de414c4098bd922e231aabdac55118d5106e571841b17dd5bc61f187b31f4a056c0e5892f0ba6025409c921d1351562613b84278d4a508483284d48837109c20d931ca9bf1b94b78531d839a2cba52fc7791ab1106eac484270836311249cd729177d106e52f815f182e24e420d910f29bd106e308879b1b4e537c3d9951107be544cacd88271aae55d439281910bca2efc62991ad09ea367c8a18c3316ea106c9774939982e184449c910f104a305c49c839b221e057c2fe86f51e9217946358f61263a585c5cd531dab9239f477094a1135e212a49cc15f1272202c8abc1910bca54ec63349398c22))) (q (ReplayFast.packedGroup 6 0xeacb5d81610cea1f3c2bb85870f4603a407c80f51e4611dc13a823f16ca2dcc5038b450b562d4a0b0c0b9010214dcba083e107de0eac0d187d12d760594b4d9737104e05849c283e103461f44b5d81652e6e0fbc6898f7d0fe617f490693892d960dcc13f83f3047e00fc07a90d287e7281c5bb8b7916a634f45b541618d920fbc1d581652d3609d401f808502c2431c13f8327233246520b0c03f218e53d410a40b983460f843e8808107de5aec05c83f302c21f3c07a8275047e392c5038b7726f62d4a1f9c3ad04ce333a0b0c3ef01025d0436480b903460f843e897370a6e209c68982fd05fe058472583f30c5218dca69820904fe00948cc80e523b90fce3648f6701d247742c490cd241a4e2c9c486452d96082c1b941619a260bfc364870f07c2068c3e896bb2e6e14dc66d8ccf040a081c0ff806d013a03ec08080f5086249b414491dd19e2007c0a69257190604840b990ad115223cc794913d07e62e7205cc3e103461f441f780812d7605941d68ccf017203d43e740b981020f840d187d107de5aec0b283ad199e0df4ba097370a6e021404890c7064e46540b088270a6e021404e8091218e0c9c7b393290c5209fc05680b902024654218814d19e23274c0150c781d247742c48101219a4834998416587de09141388d0d16f20b7475a4081810214dc0b290998fde40547fc8197145e2fd45d690d705ba0e348904ff98bd6452c0d88e13824228823f7c8a711e23ca481d8c6c82cb0fbc040842b07c2068cb9b8165198e19d43e783ab2d76209c2bb85870f5a1ec407880f90fde03d47bc826f08e25b8c932919305023ccc159416583460f84215867d02ca440c0748f670799059633e81a307c20fbc040842b2e6e14dcb4d83ab2d765d047b380e923ba15e42c490cd241a0594b6286632436568435541658cfa3d9c07491dd0d92384c9b981649c2703a4137809102024cc2692c0cf009d342e42897ab202a0544478913c97e33cc451047cd8f660f8c68540eb979628bc3888bf281030fbc04080eb0cc63ec466383ef1c963492075c0810d6203ac07494c326e642541f785c30cfa3fdc3e68fd51c211f367a4882681d702041f787cd01d6331c5f88ff90f624de2663c7b307c619d25f8cbf101021f3407587ef07de0eb47094bf181021f3407587ef17e2414470847efa12e15dc2c387b101ea03e466347cd8102431c1f785370f9a57b41d687cf0fde3b6470987ed21b1384e8638d791db218cc7fb47ef87de392c1d696c305aa3aca3e7ce13212d1f3604080eb8cfa4d2c7d840818fde49c404080e9298652b43e7927101021fbc07494c3295a57b43e694d9213218cc3d88681212e03ac14692628f9b49c404087ef01d2530ca5687cd1c2149c629b8cdb03d607a44de8947295e048404e8f2904de23cc1cc90ad25922622040c3270fde0fbc040865d24e2039407092d3040a009429a819f0c1a209c3f88fa921d24de60e48674a5a719743f78bf107de209c3e286eb23ee43a484b96bf24c52fc6070817907de209c5f887c523ed49c619387ef0f9e1fbcaf680810cba0c9c29b92710d8643a484b828d0016006c0a1940906fa349233ac675101149c6193808121321fbcaf6974124c70fbc2f588272b920ab493880bd25a5426632e87ef21321b0c8749097050d42663f795ed17e137b66fc90991d212fc6ba096c31bda4b9a040c32701022fc407280e124c607fc10290511eca466401283e103462dc49ea52638fde498c07882b6a4c70394828909707c254442c580f1232a4a9c1be82a3296e498c5094bf181020c9c3f787cd0f9f07fc12f820519222fc2164c2c91bf11f363f795ed07de17ac29b88270f8a1f34ae482b7019e02f405687cf07c249c4969d7fb18cd49c65e58a2f17ea2fcc69e8bea8f9f4664af688091e76477449785870f5a0c3cabf932900d6098c19e47cd87de209c3f795ed0f9a0f84bca96c28f9b1f1493881a326f1020619387ef0c1a14dc7088269040e07fc12f820519222fc407280e12332009429a80810f9e1f34850926525a5020629b81c9101215dc2c387b121d203e47bc967101012fc6af683ef104e1f14a8583e12d865ef447d90e32b6a2fc4532550b9012162c2c3806b125d37b605e97fc8fdf14dc3f780e92a1607ac007802103da251c4e2814302420b746f6550b8fde03a433e950b29b2197428890951ea2027420692110206033c4039332aa1719f43f780e93002542c7084d25a0ba3492c02d7ab17e5542e393880702cb03a479d8537271a440c8ee8579029a16240b290cd30060adc067941901f6542ca56580390ee0a8c7e994b6b003081c0ff820519221aacbffc5111ea2510c06b8102affb56bcbfdd01511e25ef629b8cdb0bd6185c69255af8bd656ba692cc6d14c234945ee4e1387c2162c8ee4e11ae825f2a3f7c67d2f7a1fba6f6cded1c260b1470857f987c2068c1e855af835a319c0908a2e8fdf19f4ad787ff1006201c1f78827064e19f43978f670c5618ecba086ab013a5f2c13481ff04be081468597410c1a14dcb61829b01e23cec0a1830f06821fbcbfb8025125e15fc78f57f782ca4ef2be5ceed055e2e745c589d714255b0e7e9905d173952de15182b7173a4aac5095251855e5b0c1595037802a05649284b4d855e52dc1594b4b90ee0a8a4d1cb4f1696268c5a64f95a06e) (q (ReplayFast.packedGroup 6 0x39245354007806e02046908037018628041a78a2f010216a44a2894906920bcc2f582dd12264be4bbb9149000e3bda061c0370102030c179c81114c9030e01b834f145e16a4040880d14d61ef40b383e30bd60c440cb87b306920b7448983f72aca54e437088a5114e02f43bd8a4f10f6226c80a90350c4217d4b89907f0fc60ba408d812b0da20dd41bd82f321be0e6410b888714ae281c06182ce869f00dc2d480810a6e0f7c4068a6b07e60514510879b069d0fce01b83f3140206442d4808110222994a8883df0f660bdcaa182dd2d0e295c0a685150e52552c1bd822b276e175c9194037806e1654040880d07e616ac9f7967d163116ae2ca8bc7167a06442c1d7b720f6452a01bc081102202041f98037101a16aa01bc3f3006e065442a90151f02229c97d8343a0762cda0cac1210bd621440d88191164500de1f981210b5217ac6f788551f0200dc97d8b36806f16a417b83f3032a0df41ef91b50bd602040908def10b2235c99a8779173e4614a8887d905ba00dc1a1820704be38943d587451f9e389a01bc3f30b52065416e837d21e2058c0a682f707be43fca3e91b52a221c3c0908595010217ac29b8143009600f400880372466063c3ef81b10ef2215442c885b173e3e0485688d7123205cca0b858309da113c23892fb164d160e2c187510dae2e4a0cac1210bd638440a6814f2a962cdc4b2896915fe0b741fd88a71152405434c9035215a449c0d694170fc657dc24d81949c2304842f5911b109e40546f7cf0303610cae0b383e30f661f34195837a9ae70f8c5de45a9810220442d48a65144e02040ea8a011a7b11b48f84d21901a29aa2d4c08110220fcc0408d21163e5abc40685a89a4304842ca8f43070e4b246908b369a1717d452dc50721bd0fce0ea8080817304842ca8a5a810302041f980b914c2288498b8d0a8d2b400c4ad40b9817204841f986950a6e05141f18e308d2b14dc1f9814507de17acb4d83ab0d2a2884513812d19de280471783e1039228bc6f7819720fe0bacb84885512ef0aec44d83b28d2b0fbc1f983ab2d3614dc0a281211c5916aeb3e8b3c8b532cf47a18be087e716ac33a40b98242020429b8cdb07de17ac4bb80b9101654442d495130eb259f4599861711e2405434c9035035a449ca0b80bd0fc6103c24d84c3165102e6090853719b60fcc96080b9216116ae040853719b60fbc2f5869507c20f8c2d58a61145e185c9c888ef11e223ec1be8e4b1136405481a90e318ce585c05e96c303fe26dc9768a6a8d2b020429b8cdb0bd61a5453086171a7a1ecc0b3880b14d62ef48be8a2e9a7b14dc66d85eb0d2a298430b88fb21c623c481a901511de226c04083ef1a7a28bc9c8961706fa392cb6181ff136e342a69ec695144e14dc66d85eb14c2185c47d90e3128e252c3e881a32d7645e482e83f7140e0df416a8fd32e8207fc13f8d132faa09ba685c80b14d51a56040853719b617ac0908d0b0f66059c4058bbd1a7a0df41ba82e90d2a185c47890150d3240d4428941717ee449c3f181ad09363da45f5469597e61a546374d3d824217ac69e861711e2405434c903510a2505c5fb840f224e1f8c0d686d1093602f4aaa8bea9a7b2fcc428915b07e92ef60b38bbd2205342e09080810a6e336c1f785eb0b561f440d196bb1a16185c47788f111e6231c80a8699206a42b4a0b840f1a7a05cc96492ab00da0df472582750d5209bc5e98b71089e1d9c71d4d3d829a15ac0a891dd01e203640748bd7234e2f54405955517c21b44aab4d0b94b62f72641c80b18dd16ae0908537190605441c385aa9907476c5e54c5185ba0644ad84977acfa17ac5998b2318a2185a040c0810ceb0fbc0ef45aba55660122d4cc6f14d64a5459e43f38a6e3ca489e8a611e862cca075c53719b603ac09092c101725e649558b3281d729845009323144d02e61c38bdd252a2c7a040c3ef01d6331c0b383e30f6614dc04080b907e616a49e0837b06521f322d4ccc702ce0f8c3d98f3b0396171c2ec81a1104e1f1c2d48329066e0dec3f986890d7a19a499245a98f8e059c1f187b30f9a0dd43448f7d04561fcc00480190d7a19a47d340b9817214dc84c43f382ce566c102839906ea3e9417c83f301c203a4193802487e7059cacd81cb125e175c0d5c3271ae642542d4408183560fbc0758cc7017202041f993cd278203d407882352ed10fce0d583ef01d6331c0b383e30f66566c05c80811e76072c0c781a10e66209c33a87c70b5638446418373055a03ec1f9823512ed0fce41383f32b663cca641c2d52f4916ae05c80eb0f660fbc66381a10e66175c2e981ab02ce14dc3068689045601a42c685a9212a1cbc35e97ca835703ac0b383e30f6602e404085370b5603840748327190605143f790152b5e3fe40cb81ab17ea2fcc5f680f92f9d320eacd839906ea455c13b45ab81d6059c1f187b32b36020429b8f3b0396063c0d085ab04ee0e6433acff9202a1fba2d5c09d265216a46b943f3a8320ab2075c0b901d60fccbde85ab11f65bf453245ab8a6e04841c391da87e714dc66d8d0b272229820b0c5eb22364084a0b40b983460f843e8973701020fbc05c816722062ef407080e901ca03d41938e8f02c205961d796931f0505860d183e10fa202e488180e92a221f348af83cc8173068c1f087d1010214dc66d83ef0172) (ReplayFast.packedGroup 6 0x35725f6c12d23452c76bb987f891c7065c3e188e320fd29763d49278936f1aec1bb49b381a647f233dd72724da4f8a083c67b020d238e08a8a5c910b0e1c58e42e586fa0b923fec12d0fb51f7e0ff8b9f0ed744b419e45078a0e46a235dc58d0d165bea17ac5eb0fbd041e3b585950c0a17ac29696450f0a1f0448f87fd110a1aec17a810711c52656a1492c6932322942dd90c28fbf1f7c8d7933492ef215480a892d9136414c45390b6923b07ac0f4826e916717ac3c19025252d22660b48fc91f9a553a3edc2dd010256641fb4583832216542c1453fa03a14fa3d5c12d0d6514962ca85248d670dfcb8146958586159a335c7130f765f4a040c7132fa5001e00381db01010e5621d8d6a810704b42f585371e52461c45940818cd6202c041839501024f3c79492f5166d020e1ca80810cd6020c2f58b1918a2202c5e2439581062f040408b330322452c80a88a70cd6202c81d83948cd7020c04081f70cd64f3c3598cc48cd719aca938083010207dc34a87252a2217ac2968bc1178e2eb4794892d11dd1a563d58191279e1a548a547ab8322020c5e08bbb1e52418c4ad466b810219aa359c78318dd19ae04181f7032219ac677927b178119ae9808ba9209e2f721cacc6d279e2f120fbcb1916664c5c59e4083800e076c04140bfa58e22343598c368107020c405808303ee19ac3ed8191000e1eac1a4831102da17ac05f85911e5248b49c88d9f2e1e23bc83f8c671f02046c095903321ce055405187ef045e0e5444c903b138e270c41747ef85ba0b645bc40bf810607dc33587db0322001c3d5839b02be05b42f589bf1376312463687ef202a40ec16e907f18ce22a49fc8869022a046c09580bf118203742b0856b135e20a461b8839082213f422ac45500ef115c34980768fb719ac00387ab221e14dc5f990d717d623bc47988fb1f022304871880b0b22001c3d5910f132a26440c8839b02be0d24188816d0bd62fd427f895b20de358c929939517da037406d81530fb6045409589af10522fa444b841120aa0e523edd229123a2fa4359c40f0b4e026c28890288cd7001c3d581cd0736443c0af85eb0a6e2ca45998b230b22185c0cb88f1202a41fcaac8115161626bc593869b09f610443bc9499068e486c782880b0d663db478341f781061f1400387ab221e18342fe81cd2f3614dc0af880b0f8e0e6c3d9940f0bd619ac0c887db03ee405463380bd13663ca46cf88ef1f02439c06c8977032240ec4ad8c5a936717f463682dd2a864fe462b80d912ef142c86f96192c0d1f6e0c8910f1016435c5fa88ef11f63e04871895b17da56d4ad48b8a8cd7001c0e6880b0bd62ccc7ab8b368c071c9488a449392b6315a0fbc86311e21fbc8738f2901b2256cb0a8c568107020400387ab221e0e6c0af83ef0bd614b441380830cd6181c0c887db03ee21549168c6f189224b4927847d18ad07de00387ab02be443c1cd860703221f6c1a4816d0bd606cc0d88115023626bc30181f718de313461d85910c2e361cb8782d90d3613ec4778f9d12ee33220fbc1910c0e17ac29687bd136624b4452892b07ee1f8c249882d03ee218c15d90e6925b3e04927892d21cd26ce3de8191000e05b42f58c490b22185c6c396a71b5e0b644d988ee8c0706442f588570c0631bc9398c5e8c0714b43de86030b22185c47788f1249e40d4a9446038c06315a42bcc49185648ac62147db8bd614dc2968bf321ae2fdc5f588f1202a230c81a81b3036204544d78be90d3613ec2088f4d09261f6c416466b8bd614b45998b3d16462ca430085910c2e1ef40cb952a810726dc1f78827000e1eac1cd910f0bd614dc713808324fa585406c80f521ce487442b8862810714dc00387ab221e0fbc41389b71c4e064429185eb1a0606cc0d88083017a04542d3818b0cd61be46848103069e0364a11466b8a465554425866b0562040c0598c85297134263de86d10fc6040c49580d91f02439a681d22d0d2b1a5462b40838736057c2f58537036606c405e811525fa063404780f5010619acaaa86f10422340a041c15f031a26bc29187b30c1a3b849a18d09100e020a713c19121ae23bc7c08d6312b60364b0a8bec936f0fbc41380070f56443c1cd815f0bd614dc5998b3d1646164430b81970f7a23bc478889b202a40d40d981b10fc602f408a86d1135e555442589b69c4b1ef437047ab8f56076c0034e11870a404a6f7c8631b1b405444e97888dff1bfc9eb4d2188222c9a49ac0ff056d221e1d381ff01324c2495382231e660adc15780bd050206bca81949a8f171e2c9ff47ab8622020444385eb0a6e2f7489e8b1f0b2223bc4788f81202a5c3c82e82d90f55221e4438081000e17ac29b89130b22185c47788fb1f02438c79a903b22f22cdc57f83a703fe39f45948845164e48a4a14869a922717ac29b8b3303223cd480390132efa218c08a837d070a0b7480a8b7718da06cc0ff80bd056e4bb468148878102217e2f5885b0b22185c4778f810b520b54b87485b97ba2ccc5ce819105aa5df23d5c00702da17ac0c884391e6a494c6b181b3023604ac4c58987072a055485e45ab96462cf43de8c6705421f8a2d4cb891e6a2c2a1f9c2d517150d3e16a8ba285e718a4352943c81871ef4b8b4081839a001a01bc1391b19001e01b800714420d3c517819701023fe442f8935101a)))) (q (q (ReplayFast.packedGroup 6 0xc60cb97e30f7a00c242ac8a707e920d6a1387790dae21543f144f389e620d2443c4e5064d21668c9900490ab3d34893840f20351ff607d82b685bf0b7ca2c95a48f57107c2ab477f8f7a51223bdcfe723f2423a34aca5f114d160e2f894728437001c1c381510435140e193860f03d646647db41f79f521c120cacb19071a2802051c1150359020e2fa9612800f020c0ed80a30a06001c04185eb032a3d6451088b30ffa29ac40b8a64832b001c0418195102e07da0cac1d50329140e0968e12832b2c6459e8a01017f1eec46a40a3817e001c2f580a3032259f40ca8a2f0f8659ac8c793fb114a215416c82d505d20fd40d88a0714260df408a962a832b001cb3e8191217629940418195032706443dd8f2d203e45ec0c9837d0ef20b6416a82f7140e2e7c5094195902e29aa0c9ca2725b24ab2051c0830146160a083c39929f1028e0fb8007020e028c5918773032a1f0c4bb41078106028c08388171679041e2f585950146001c1888107163e0bdc3bd87bb0d2a45840c9856d10b2405485688d7114e446c28183f68ef724ec4a1869921c60fdc1fa850386fa221a0c9c1210bd606c40c981ad0b2a001c29f877f0ef21dec3dd8311020e2c7c4b4896522c21fe42b687a70e2e58d448188d111125b842818aff07220b648b1450385ee020c29587370c220e64a7c8b0b05aa03042818eae8d2b0bdc38d93af2f7224ec16c869915fe0e6444341f7800e020c0fb858383aa28020fbc083024207543ed8b36820f5c1408340078106001c0518b3f2cfa076c53640bf83b6020a051c1d5010707dc05f80a3010607dc2c180a30d2a30ac48940a3817e160c05181f719822eb234ac7c3025a17ac83f885511360f2480a88a720a645841fa855f062e5a2a2c1c0a303ee001c2f58c7117922fb45fc41f7817e274c79488f1202a23bc82985830b22028c2f587ab2e1e0b6416e82d50d2a2c644b5896703ee2bfc59b8b0b025a1f2c37b902b035a449c3bc80bd275e369c3f982b3056e2cac2e182810406145c9d2864493a7160c05f80a3000e2f249e78b3e8b07073405f85831e5223c480a88ef20a6417405183ef1e4e3fe488185bb275e03a452b838d1775160e0e68007017e028c5e48cc514d902fe05180070bd62f04638812d116631bc4e98b330ffa06442c18c6d2296298442a88591f02235c4ad925318ae158405f888d2f6231224e9c0a31782001c6388c2b039a29823d5c59113a64f3c3d58b1e93a72ea477a8b18939f171c2ec8c888ed71dac19f499585ee41ac1b8947d29fa0a04345932490bf0a0413f8645004a1ed467047118f2253a205cd4d703fe506497640a381461c446608f2911de16442f5885f2e1e02e434a8b228173028c388885f20ba0df42f585912e1e3ca4478869911de02e417b8695110f0b6416a8aff0fbe2c2a42fc0a301721c446608f0312363ca447890150b2217acb8783f305b20b745ab8bf5039a07fcad780bd25d91a5634a904c90a32c8cb398bf68ee706440cb8b228d6b06444de89c11ac6256c06c8c570a2e5764322871f0d691c460518711166606443b98bf30f86363c8c7889d07720af43fc82bb1282405c87347738172028c3888b332cfa29841cd815f032217ac17b94150f0231b43b997712de60fdc9fc81150e1e1c6c45380d9135e0d0462b8699186e1de49438fed18911dce4de89c105b20b545bb8b9d03fe53e4a6b87792832407c9768c6e8e23028c00380b901d62fcc3e181970c0a17ac296808118da1c441fb97c7114a1c3c38d88bd19de315a388c0a317e61f0c0cb81cd14c2214442a889b20a6325a075c3ef2f0102e605c80a31e5223bc82985910e221dcc77a917101d62c8a3b9c7110172028c79488ef0b2217ac58f904d0ace0b0cb8740eb8e2202e40518f2911e2405447790530b2217ac77a927720964174075896b12ce2cf42dd9127070a045457f885f03fe1dcc4434913839a28ba388c0b91e5223c434c85910bd614dc388970f20ba0b7416c82d506fa2f7c5a98b8903fe39f44228bd517a622164ca869a8e2302e40518f2911f6438c478901511de414c2c885eb24ee2214825970f20ba16ec0d980bd0e2207341f78a6b1c960b54a688fd28e23073481d8a64820f5eb408340b997ba02e453081cd1226216a051c00716da2fe43888c71032e0d242c8800713a6273c18885eb1e5223bc4788f81202a44440d981b114da04ac08d81cd167e439c8198d8701460554ba6970e96db3c0c3888e3b000e31c4003891b167e064417b85910bd614dc794929511de23c45368f81202a057c1cd8439022a256c19e89af06823184b87884b187a1de416c82d525661a6c5b64f03800e558277bc2d916f939262d395168e23001c5f18c710e2229b4794800711de3e0479a81cd167d1c46003871118e138ee00397589c63045471341398272082419e4e2f89f64542713c0992a1935ae7088b409abb0b648bd4bb7832e2274a7b8bb6932345c481e893b0ef22274471484d84323a1a292d56513220fda202d0f323a50d4e3bc94ec82c3188c4848000820f18142ca852d22ba054429283870f520584426884f215a237c202865721d6414c34c969906a6041c1a84d09a30641fa681c391223133be28b80e908f6139a58ec71b163a474a662c38d20b9321602482b698b70b0c89a4c2b871a0484adf83f50ada) (q (ReplayFast.packedGroup 6 0x5d0413f8d131d160bf416093291e021d74667403187de00c44124129967e2f8cb948bc8806327240038131006216840948c6d17ea17940cb82cb166e20ac6c38d9f022a0df41fb96170fde2e8404c950d031a2f7c0ae8f31254e07fc5e242cb825227245fa8c6d000e04c401883ef10f62f7c7988627178904a64e48007026200c42d0816d0a5e0fbc165815f0f6634c44d4887b106a549c09485e518a21794003813106860b74456970f2106165c30c8b2709f25134595482b8bca1dcc0d88f69202a11564538342825317ec3b984350a5e26fc4dd89bd17e62f04599903b05ba550c45288a711524fe44348c571136405446080d901ba036c2b08153214e110461b8a45022a04a46c990910aa620ac3c4840f1076495c322848509ce13b422a4a458362449c2f79437189256a45ce487b8a5e16844d48d310f66057c3068cc707c61a1cacd887b104e17ec4c48bed0e5e13842218f3b125e3e2c09d90909313057c1b2c36506e921ee3d9815f07c6566c29785a1135234c409e839b031a291404f8faf2de10b2e0188007026221ec4c482cb17b52fc6b948f3116452f6e599936d17b9272643d8835000e04c401885a10a5e549c2fd8bdb18da271459b89c9178a17940c8972917be54444d48e410d0e06f46cf81152286364c2a98b7924ae4fc4a864bdb800e04c4a9385fb10f620d430680310b4214bc4c4815f0f660f7ca888d3113523904acd868717b6364c848855324ae19143f693f11ebe1b1c0c6950d031e0df43f783fb114a229c4568f81202a420c24985e50c3206cc27684f909fe02f42628c428927124c5994bdb800e04c4018883510f6549c4c495110a5e16844d4868707be057c3d9959b1a6217ec306813b17b61cbc7af8fcd00d206141bc4bdb8a5e16844d487b302be429c221959c931322ac2f28bdb13122fc46288b1e97e31794b94837f20de0b74456970f2106165c30c8b2709fe567c5944bdb8bca2c644c18ba91e6a3e0447786191c8e13fc5d9959f176926264b39729131122ae5e08b332e522f7243dc1cd006120d6003813100620fbc313d169104d0b2e00381310bca45a462882ca87e34bf40ff80992ab90b2e2f285a112ce2cf441a82dd16525c3cacf8597164d0ac63c9949880630fbc01881de82cb0b2c5e54031aeb200c415881650bca001c098858307e2059c3d9862714ca0b7481d970f115a165c8418a490c32513435cc4f914ad189e2f28b9911e2405435c8bc522022fd20b2c3ef0062001c098842b2a4e17ec6cd816507563c9c1f08ee282cb0f840d197370c1e14bc0b39103198e039407080e901ea3d7c747872f0d1219f40b287cc8b071cac5f88a2e80630fbc0188824859728bcb088bf88063001c0989527059600c415883ef0b06331c1f181670f8a001c09887930bf61794307852f0c4e21ec53282dd20765c3c453858f0b2e40544d897df1492072c20c91d090f7001c09887930bca16645cc88f111f64054871907f022a1ae41fb93912c2e1fbc1be94991741189e1f181670f66566c3e387c5000e04c44cb8bf5145e2e6416e88f111f64054871915507f62d5c1be87cd1f4a0884313867b9e6643f2313c5fb0c1e14bc5c5862701d21cbc0e18f5e8c4f265c3c981cb125e063c09f95591c3610945f545838bca0fc65ef8a2705ba30aa018c3110562001c09882cb0062001c09887930bf6179400381310e56299451782dd28e65c3c08a858f212100c62f280070e5629ac5328a2f1c4a00c2165c60f0a5e068c1f087d12e6e549c2fd8d9b0f261e2c2ed8f492e8219ec93695190dfa03a492b87ce85630fbc6368a611fda2fcc0cb82dd0c4e0b2c5e0838d023e0fc42c18bdb1a1222946378bdd0b5e17bc44d81670f660f8ca1b83b9076e31245ce827905d2034c380837506f60ebc12d82b08c4f31b4b808c7085973fb45f98fff17ba0fbc663870f07c61ecc0b38c6d05ba26f44e08007026240ec45288ab10f6226c48c82cb04f62e7441387ff0f261f1c31390fd1cbe315c368940518913ffe8018fed17e629847ff87c5000e04c42fd860f0a5e07240e285db1faa0fbc7cc8c6d05ba37b2801cc6d05ba3afa644c11f19113ffe63689bb137e086c6374fed98da5d6416e8fec9ff30eac7714fed87c23afa7e9c169043e0dda7ced22729853da62f2922d20fd3d5e19385172dc53d3636796710b8645948484c5b827606325b4c52316d1159e62d85669e87053c1c690109e4713bc8e548358bca20d2781cfcd004a09fc9304eaf878e4c141e64e3b9f9a3d7a2dec7bd032e179430085bd07e9371e6628bde837b10e40de90150ac25f32677c5f103223cb480f86b706464312670c11f087133161c39012925b5ab449696aa99830e3408f897697b70dfcb3d8d09114a16bc5ed4c89a7ba5664b884c2b8b325c3a5f6cfff1ebd2ee67b191c696db13c4459930a884310842ab4a5f8bca1f0cbae907e93a71eec2f28a592eba371c4fe893a9363171c0c79130927f1f0c49f491387ea244c452811f20a64ebc5dc4977ab7a244a49fc11f071a244e82383f50ada157c89249038e3623864d8893e8d67047c35948d58a5e56047d548d1a252448a2ded391114e438c2ad9015206a16f4a9492b89167486430c483589fe18644789015118640d441a4889891e23822b1c7bd09e25fa430c855b11de5c3c44d955f0ac5) (ReplayFast.packedGroup 6 0xc541e4889f113a420c49d975a822f179451787c32eba297c08a82f106fa001c42481170bf61e4c848858f0c2e23bc44d88e2822f179451787c32eba0bc41be800714d626444e940eb817229840f88a6d1296251c3078007109214bc01881a304b217ec3e585db022e284c07583dd2206538c1e680e501c203a418180252442109477040eb84b202e40188a6103e229b42f280eb14420fbc51392d91e4e0eacb888ee3114a07248298dfd0ff60b0c75941178bca252c4a3800710920b541fb970f114a229c2af9053202a10148b08a570b7653ecaac8a4e81d7001c42485fb0f26246c7a48a270dea1bdc5278a1301820b5429240b983e203ac05c83b307f65ce41c6917f175902e612c80eb03e2001c4248793022e09f48bf80eb04b2001c424811702ca00c44cb8993173223ec87185990bca5ce4b878d0306fa0fcc5ab82b1026e02e213ecb9911f6438c47890150b3217945fc907f2722340cb0b811506fa2df4a4c8ba4822f09640758165069207c40038849006231c45f987c3022e0e445bb811d173a1bdc0ff944f21f90476b0b84c72e2d045e0f88c710f86065c4dd89bf0622001c42483f512ee411c45288a9022a047408b856d0abe1e9444d90ad1f8205dc1dc83b7186e01c413e94d487f72fe44008bc8876707c46388bf3127e2f02075c1650c1e07c400388490a5e068c88180d901d203ac5cc88ef118e414c12c85fb12361f2c2ed847b07660fec2988bba87f71c6cb8591d2876714c45e4425983e25582075c16503e231c40758c6f123633045e040eb82ca07c4638910301d21eec0758bc1071a244a0b2c1f104b20ecc0b2872b22fe2f8a1d9c1f118e22f745f987c32089096612c803107de0ecc1fd8f272e710fee00388490bf61e4c7a486f70b321794395970f05aa2e221d9c007109217ec0f8803118e22f74359838717821e4c7a486f50dee31245ce85ef018241141fa85bb2ac509660f88259076631ecb088be08767001c3958be31316261cb8642e5a06a4054627976b174909666388bdd2e0a31ba0f8c67505ca00c40f882591016059c1f187b3069217943068007109214bc1d98a2f14d610a452c97130c2e0ba42c7859706ea0dec524837d0d764d142de8a4e8767202c0b383e30f6617945cc83b307f620c45e343fb973245f42988bac8767202c47d90e31a0623c480a88ef1136359c3d9816707c6566c1fd8b7b17ee0e641fb8c670f9a0dd41a780bd04420ba417d81ff288a5be41d943fb91f6438c68188f11ace1ecc0b383e32b3645f45ab83990f9a0dd421b8fa504420bec17c83fb084e46546838498884f1ecc0b383e32b36109a24ccb8b1b5651640b78beb1c42537c8ac832f054510de6b387b302ce0f8cacd83f316ae0e640ff94d706ea465417d958884b300c40f882e507de202c3d9816707c6566c2f2860d000e212429795111f06544c881870f0e4a1c846ab80d901ca096452b8b6d149e3b8421184192aea111c177cda70a8e163212cd10301e203644058d732a221c8438e87250e1e068c3d9816707c6566c2f28b9911de23c447d88c7202a438c681843704b25e1c08f8c5f0ad60bbc0d84259973223c480a88ef118e440c07a80f101c203646ab95110e421c74392870f1ae6068c3d9816707c6566c7c185e5086e5e1c6e889210ad61de42dc825909ae2dca21bcbbb168a2db45da85f9268a591c9fa8bb285df16e426b42e587de077c0f885e50c02001c42480310a060bbc172819707ee5c3cab288a7115a156c2cc8597202a420c5138a4920fe18642c181151f823f9c24c8a4f0f7a2222172c2e510161262172c2ef05aa0b6421b8a2716a62e244008b992e722ea417288f0886f10dc15c82d505b21794b7b8583140e284c0ff854106fa363447886170b2e292404e951c8a830fd446893908a0700c40f885e50fa20f840d196bb0a063a04b8787370b32165c5138a490432281c04e86a91b5a0584767450385aa0b643e883e103465aec1f785030e565ce45a98b8905963c9a281c7d107c2068cb5d8a0714260b2c7938ff885970f843e881a32e6e359cba08d1304fe0a0417e82ff26520b2a24cca6b0e562f8221bc1970f7a0ee4214c7bd0bca001c424889f1136420c42e892b1732185c30c8c67209241a43f1858f093204543bc841ba126293a1a1ca6b228e2cf2177ca2f0e562f2a176cb2b086e2c9a165d737199e1a94a5341f187de077c16581f107c63afa165c1f10062202c16a8b9d18de17c453082cb17e61ef41768bc1071a2edc42a42ed85aa2e7416c8b770062059c1f189bd13820e640ff94d7232a09dc3ae942123ed0b2e0f8803110160b545ce82d916ee31bc1f18a61137a27040038849177a440c5e080e101ea0e3408f82590d2a0fd212cd5110eba1d64392910303461f443d9860d0a5e369caba820304e619c4211841f085247442a0850283e32f74530838700620b2c5f98c8907ea2f0445288a71136405481a841b19060e1c1fa88a910f2229c81a9015114a226c6448bc1032e26ec4df80070be25f8c3de9713209241a45ce83b90fc60bb4177811d068609f4328878703e207fc48f8b77105201bc12c441b80620b6416a8b77173a07fc6418343832e17c43de92b90772106c3f142cb97ba29841c3803107de1f441f081a32d763fe41f08ebf03460f843e889bd13820b6416a8b77173a))) (q (ReplayFast.packedGroup 6 0xdf4ba58b7288530fcc2f2811703e2109c1308f612ce602e4113815f01d6168407180312fe20b7c62f89cb037a0fd4a7d9143022a0df40d381a512f20632130c0eb00620984405814b13a20fec63042618062148c07585f9044e02e42d0852f01c60fbcbf884991dc2034c37c8423098a437c2e485d50bae131c63041f1884e0fcc08b80b9044e057c07585a10a5e00c44b589671656547c59f8429165207c43e58e4104c22c2c37b86ef086e1914298c71f0a4b0a04bfa44378c161ed4ae942618bca0b54b0b84052e1e479c45241f1822e00c4113951f167e145c0718b1912ce25ac2f280b902be03ac2d08b3d03e21eec82083a101325d74130818d064604ec09a81ad244e44ca214c1170062089ca8f8b3f0a2e259c4b580b902be03ac2d094fb08fe0fec0d381a5263e07c48778fcd0742316a213c3f3084e06442f280b9044e057c07585a101c610a4b398f61086e14940de83f5079204541be838b0bf6140e0c6809916f510de2f285a10bf210dc0de83f5022a0df41c585531fce0634207806d0132480c5b244298322179401885030a62202c2144531a462313a214c4cb064e179405c822702be03ac2d0852f01c600c41f7860d07be54443d9951313521c3c3ae959b131210d418295750852215c04d95768a4b48c45da450389960c9c0188523093200c429180eb0bf2132c19382270172168429780e307de3b8406986f90846106426285c90baa175c263922b1879131e1ef95110f665cdc83283051311126611380eb01c602e401883ef093223245d244998bf21684297860d0fa20f7ca8887b31d062624ac6871d0e421d6418282890c8a0f3421197c4886f260c8d6959f09ea2eca213c3f30bca045c11380eb01c602e401883ef084e2cfc38d843711c22ca221bc71b12ce567c593859709ea5c3c26982d507e20364585809901a64a92213c96709960c9c2f285a10a5e18341ef951110161ecc4d4870f0eb2262421a83052aea109c594842989e222cc90b442792ce567c99e8423164e0454aaa84f5017a33a21f9c117044e02e407585a101c600c439b89bf137627044de8bc1166606441f98c572a3e31c46778c6f0f9639041fd8c490bde1bbc35a88631f02405445281b1228604547138b76880b17bc06082d52ac90fee2fd85170dea56a486f94fb01a25d5c7e643f3822e2ccc0c880b9044e057c07585a10062037c4ad93f910c6219c43582d9202a232c4a18b77163a0e8404c8c71031a202c08a953118dd0f262d081bd07ea04541be89af2efd0d4eacf8b2685bf2c64b398bc684fb19143c784231fad096638d8b6c844f089c08b80b901d6168407180311156179412c8b1f17523d840de83f5022a0df41c58b530132063490e814d1c86494c16f8bd284b3045c07188ab0bca089c05c80eb0b4200c412c8f6125122974b948597176645e438d809b168a4adc5dd425981d6038c1f98b18844f02e40718227039a04a407183fb06a609640c885e51b3e02e407585a1006206f41fa811506fa09f41e4923101322f5c0c6921d0e4a145c95b84e9029a2f4c06c84fb237509f60c885e51b3e0fd41be80311ace02e407585a101c65ca4708827d13062d142c4815902ba585c9188099254e2e045dd82010e4a145c91384e886a700c440580310a4603ac2fc83fb032217946cf8d670c1a02e42d0852f01c606f41fa811506fa4cf41268fe70c6a190c3d683530df2034c86f84c5206e120c01290ef2c450fee07580e316322c7c1f9c37f12ce179405c85a100625c4445288ad21d6420c30b86190b2e448c59382190136567c57f8b29256e13c4595427dae52404c708900706fa2d1408a974a84b32ed4b948bd4844f02e407181cd1155059623e8f2281d7001c63285e507b202e401880eb17b2057c0e68b2f032205946358f61037a0fdc1fa811506fa26bc61985972d02159c4774165aa221c949188c5281d7001c0718bbf06fe02e40e69013165d038e05c83ef01c61fd40b280ea83e32cf41f8925882732ccc6378d5d16ed03ae05c80070062045c0718c65165e0f642f280eb17b20e6c17b815f2ce631a40c883ef0fea417c3dc8f61136a26e4a0a923118a6585c5cd813905ee1c4428b87c710be489c67f932f2bb2171c38f86e281d73d848f181f081c709f405c8259027a168408b80e3167e5e1416a82d9174a2df404c950d0561038e13e80b904b2045ca0a910f01d602e409e85a10a5e0fa4158822701c60f2658f96ef16a5038e0718e7f2d12086457f40e38bca02e42d0803107923f9c04d83f1032238444ba8b6b01c648c45b943f185b22bfa1e4c2d915fe2d9416f8f34856304f42d083a707e103ae05c813d22d200c41a98fe707660ac416a80eb2f0a2c7a075d689167a2bfc0758b2885630ac45c443b3813604f42d083a7243a390a1a9c5e506a60b541fb970f114a165c7c08b271e6a2f4a1a9c5a9171e0b7e7c0859710650ac66b58b0a84fb096463881171666064405c916918de17c48878bdd1e6a218c80a81b3017a40d409e8e1120262ddc1be885b03fe0d1c1a982b684b3045c05c8031000e31945978c6b07b217948878bd91e6a3e0445281f191de123456a86190b1e165c2788c3318a6026c95b917916e905968b48822822f073405c40eb870a0b7a05cc3ef03be07c405c8a6114da17940758a2f05e21f0c52f81171442) (q (ReplayFast.packedGroup 6 0x24b4591412981d6052c018811702522cf463d819103e231d4130c2dd10d2053c0ed8a6a83e320440184129806207c40948c4b165247c40a781db149d04a60f88117006209840c88405044e2e8409481db14c904a60c885f1006217cc2ce8129029e4becb4388630fde40540ff81b3017a5202130c1f100622cdc113c2dd0be21b841fb85bb114e405481a81b12b2a509a0f8c14b0be200c40ed881114da2cfc0a792fb1eb25a540c896872022218c08a8bc905b20df417296ad0fca2df45fc81ff05ee4ee20a5c0eb022e052c11387bb03e202046254227967a1e0463a41f18bde00c43dd86e11386271c59b86b7032233bc796901f22f624ec2028bc506fa1de43f796ad174253e45fa414b81d6045c018873703b6052c62689ad13562ca452786b71e7a4bea0a5c03101d61cdc08b81db0bde07c43dd826105aa064c0ca814b206a5ab43f090190ef204547ac897707e22c2c591837d29f1052e07580310e6e045c0ed85ef03e2064c0ca826105aa1eec43188a7109e24ec97d83f523664ebc3fc83f116160df42b6855f16561c3c15e81ff0296045480c892b1136089c3b983b91645052e0ff896712d616740b9806d283e09dc95b82210ec21a9469b87790f1a2554322814b164506563dd8031056240d480c81151eb206544bb42b190c6229c97d819507e9064e0188949128a280435b8cef12762884b568193145d09863dd85ef000e0fdc8bd97b9114a229c4b2896914021c5c38c9053206a46cc3f0964d0ada157c3d286dd1f4107c62f78031167a29ac0c89695029e4bec7ac840520222f1c434886310d60454be4837d072222744a18b7b03fe07c45fb822785ee0cf20f8c7c3192d028e2f880a282971f5429240a3a02a40d40519018822f00c40038117102e04c208bc08f0062045c0758817006220345368b3f2e8e31da094cbc518965e5c59b4117811e045c0758031102e04a43c99597211e04543ed8b3714ca30e40c888f70b363e0496d88a507222de4ae49617174104a609c87db0f0204a45004139966e29945e281911e85045e04780eb0062045c3ed8781022a2804acb8129823e2c6208bc031102e312c59b8a650bde3d6408a959714ca047c5e240eb83aa00c2071cf33231a43f205cc80d167d023e0ed8031811e179407180b90062001c158811717de2f64075931d17de49ac4058c6a822f02e40e680b90b420ac409481170272052c0f84129817200c48b4880b0562038c11380e30ee60ac42f2812924d20982158c0b9000e0ac498e80e3000e0ac45f783490bca02e40b6803124d631ac4058c691ed25e1452c81152c4e54bc2c78e26856302e40e680b90b42038c1588b232f0a06f416c8352856302e42d082f105621ecc071877302be0d242f2816d000e0b7c4b38b3d14b254bc2cb8b27289a567c595856316510b7e07180b90b420bc43b9815f069217940b6800705be0e6c09e92fd135e367c1fb82d90bca2d945bd859714b2185a16fc0e3017214bc2d082f105621ecc306877302be17946cf8d871ed20fdc1be81151c4e26dc17482df05b22d1216fc323071622845bd42b181c61dcc05c815f069217940b682b105be49ac6cf8f6907f60fdc08a92fd1ded0bc605c85a10bca038c018916905e22eb4591880b17f23d840de914306a704547138b5685e300c440580b922d216840af85e505e249ac1fd42f18bca2c6459f8a5f05e204541be838b031a026457f42df800e2cf44e98b3e856321445fc4261963e3cc458c422797962fc45d641f181c617946c3837d03e223341c2838b175107c67b481150bca02e40188099031a48740a68e4320663e0447786170b2e2f4c7988bb2829704e408b80e30bca02e40b680071b0e48b40a588cd070a2f8452c86170ac240cc4fe88628297179408b8139017204f42d0803107664bf40a690331f0223bc30b859717a64d7c61d4139822e02e44b38b1f167a3cc458c813915fe0e149c885bd0b2e0d4c5944139967a038c2f280b900620ecc1d38b270b2e185cb8788f1202a40d46c685ab03fe2c2a08bc0e30bca02e40188bcb16462fdc79a8bf11c223e045d693bf11de0ecc30b859717d103ae0cb800707b212346348f310f7a16f45df90f906fa0e145cd8b7503fe21146c68c3311e24e6a047c0e3017200c45f9819701d60734047880b022d04762918f92822f2fcc63887c316660fbc9fd918f1b1e0ba416c889d16ee0ee466682bb1e81023e0718bf318de1ef42f8808f178200c405c81cd1666065c4dd89bf0e6e33bc08e8c71173a2edc43188a721ce124c1fb80d90e4a52ec15d8fd52e41023e01880b901c6001c6328bf301d607340af81970b4214bc4de89c107d245a409e839b25fa31bc09c818d18e2023c07a81010f6626dc17482f92e26227c80b95dd092503ae0718bf3032e001c63280b900622f7408b8b331e6a218c7c0889d114a45e45bb80eb18de45a44058bc1111e31c2075cbdd207e5c545e082b11739038e21383f30bca045c05c822702be03ac2d080e3006207c40a582612a3e0fec7b082df0bf60f2216fc5e51ec259cc16f81bd07ea450c08a837d0a050fee0c885e51792367c0de83f5228604541be974b16f909860c885e51b3e12620a5c1f1084e0fcc2f280b9044e057c07585a101c600c41308f610852052c24c83fb2b52585c4be4499977606f41fa9143022a) (ReplayFast.packedGroup 6 0x4f343648fd52f2503167e483768007031400180c692930a5477f4947800a32c24a2d37f2fda0eba49fcd751abe14e4676492d925a36ec1288ee6925b09541298db0857b5c8415e82bb1c11247e48f8d9d04aa39aa48fc249048e36ea1ecc45107b12476224844f2f223c22132c67d04c9242615288768eb7118c7cd449b8eb648421ecc02f0c9a564448493d8806b00d4150849b07b23e34063491384ba329a466c8cd05592436333920892172f3c10c8b5e805700ac80491092d09238638988e08d971b2cb5f4905984e30b427e8c3e91f31c4c38a8c5891c72ca46908b2e91c32bcc38a8ade91a32b642088ad2919b1b0c7ea8ff305192326316863b0e0922ce36587d69157001c60b48a1851e3d243f996b71dd9223e0a091e91de52226ac081f690f70e0c58f4879a6d22164106485da7d61aea36ec28f0db9216e316978a90af142c23f958521f5215664c895a908b211453386df1499211636c86db14a120ce0ed8a3c8dc739b41898edc8dbb0a8c97395811f2d1ad635a88450dc620cc36e8bc110aa206c5e348558be23d6408a812125063fa43bc890b2fd624aa422c8570dc620cc35a86dd108a31bc40c811f10aa31b242bc6e32f3a20ca422d79d1036047c42a881d18e91b7635a81dd18e11ad637188330d6a211436e4855829e410c2d78f58908b001c5d88845023e214440b80071eb24bec2d7886b12861fe43898c1c90a3001c6104845800e5e745d8483588062112419c83503b220ca427cfcd004a3d8ca2e484588023b8a419c83314c120d636e883383ba076c35948318922301a415d66b2d551fbe0ea8b248fc31c4c38d8c0c8fb7001c5e847d3800e2f9a236cf6308d91e1e05e8c448f030e3c16d8eb28e570e3c1c18b508dc71b8c390c1dd03a62cca38fc7bb0f7a2fe2371c0070dc6143e0ea8c1a81d7143c075944c8ddf001c5d846e3800e2c9236ec00718351ade60e86d7180d1ad60038c228d67001c51e46959d660a7472e46758f6a2412338c57f0afa5af2335cfc92899195639982b28ca7087c139462783fe09ca24cc7930932209209cc47f0a164c7c09c45c9adb25cfa2dec2f70fbd16b63878517084d16ae10182b68b535b5c2ed458384be1da22b1ce3b0e5d156e19380e91b9e36622a0c6f92bdd149692a82b68a0720f435644cfa1263e6a263c5230dea1da224cc6f71219118623086aa892b1d7c0814493adfe4322047c08f10cd11b695e83cc88ab0e64897442987323252113c5d7044d086e320821a884f5b8c997411d81960472212c3ef0ca910161f78e4a87f71eccbd443f387b6402a1f8c7d12ff10fa60168d0087b3126c32942318cca08c21e4c75915c107d632f81f487670cc4a35438b8bd6505a1aac02f09290d4e9418ac4869f143c93a42f18e421c7439283270c890bb69a8969285cb0e8cb9742df923a16b2158c3df2dd909861cc96b8849b161492d42278b9e3dda10dc5111e89078e288974483a33f6423b41298fa655a2075c5870f5e4782051c1a709064342047c8cb02c900c60af81e2800f023c0038031014621240988611102e204463490bf03a102e63ca9534811f03ac01881db014600c404780b9102e04a42368f3510ca2244406821b18ee29943d48a5d070e0d5416090f4843700c4051808f017204a44068f3510d6250c23681912a5a4a841c38a6c8253028c0c88031102e2f7c51382dd258221a205cc817163e2cdc500838720de229482992a10171023e047803104362044094421b844e2cf410d82f0844f0b7c69e80a3144e4b048f8421b814600c44b5896712ca25a458f8b37167a280410d85f1070e0fd45918227114a229c45487d11652231c81a90ad02960ac438a8261022a3f9c80c824d05da16dc26742619e2635649a982608253028c01882e502520bc60518b1f14025c1459f412982522f8c6628a6c85cb028c5f08b3d198a29aa16fc0a3166e371c53242b181462f5c5958cc514ad0986524824d81462f4c6628b26832b20f43554193827e093209cd159020504a62f88191203e1eec3bc8fe9022a400208bc1352bf9028e01880070146076c42440a38062075408b8129167a028c0c8811718ea09840184129822e00c409480a3032a55243d9819103b623e415883df0fa204e48f89543029a053c52b959b029504e60188117025223e40ed89c5032604e2158c03105620b748f883f7029e229cb568a2e856300c45328bf503e34bec7c096aa832b028c59b866b167e1154094803103b628044b3896b0be6167480a96ad16461f440a581931632047c4908d59031e1de4668933b02c63a3a0c9c7d102960f7c29085f30b3a14bc304819302d206548da9191084a44da0cac2f72a220f7c1cc918504425e9a0c9c2f707be1eccaa586bb06f5052e29085f30a5e11fcbb794e1034a4564ab68fcc814704a401885f3022e20440518c7b167a064401881db14d6053c97d886910ce21ac1a788cb12861be406995f518be037c58e40a3825200c440885f10146052c0ed8a6d029e5a54b438bc905b20b545be8a531749052e01880a30be21cdc80f877903b63fa40c981151eb1028e2f881290062204439b8b3f0296028c0ed81f1032a064a051c03110222cfc3dd85f10be60fdcbdc88a70e3640d40518b2b2c9a02f436895f483e30bdc16a83f116160e640ff93b91dc1052e3dd80310ee6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49b42ed8d732d7636dc5cc88f1171a227c2fc8849186a1f6a061c357093e202c0e98007171a36dc5cc88ef1136214400380c317cd227e003885128b2301a1abc89f0346127c00381d30c1e28ac6db8b9911de43ac2aa87cb146e212429787930bf643f4ad3876113a60f3c61182e9000e1f6c0a887a906ae0d4410b837d110e467c5b0832f04e128de5cc88f1202a23bc0038b8d11b21de4ad38a3301825d942dd8c2320a6412c5e84a2b87ba477a44fc89f000e074c5c68a2b17cd28d60e9855494572e64477889b000e3334611489f800e074c5c685e514562904666889f24825d4224fc1d314be36b46f087cb0346001c0e98b8d0c1e17946e3974124da3a5c0988f2911e24054461867127c6127c51984ff0db6030425085b92ec928ce0038c06893f001c51a84ff0db6030424f8d77082228dc84a8a328ce30f843384de183a6297c6d68dc70f8a074c6db8b9911e240543e98007171a0b5c61f827b026243f447f8e909ba31de43c988d90261371e0e995ac9b6f074c3594db18f26386c7c483469b5b074cabc4d8f910e34326c6c62b0416361e3798d789afb204c63d4d6b9f1246021ddc3bb232d06d680a889d206a06d21ddd42b077524e63ca813f068d1e1e95c87bd0fc602f449c43bb832e4ae43de87e30f0e0eea6aec65d2991355e36582b29a7b191485084d50d921af41574d3185b63202283c5f50a0d1f8639b87e0930f08bc4c34d218906579a2c9c5932a012f662059332910f0e445ec44ef910e13ba32cc5f30cb10f6612a83d882d305a4adb45318faa14c268ad1691c51243625d890c9a134f0c1ff485f83da217a051c62b1e99007600e80a29a0f02148ca4bed80363f8212cc5e104b119de29a90368487090c33b43a987522fb25b6c5e116d9340673d8e4499eb08bca414c1f800e307a631c7790f26318a3bfc7bd173223c480a88ef113616640cb957320921dfc05e8115297d33be37f82b6877313c452a41b58f76065cb8990092c9a0ee417487790da209e40da4c6391b24a0a62ecc6318b933a62c8859913d1112e29681210716237c225817299a311fc2859551263e4562666c7c32e2d33168dc917099831be40698523132132660038af6992f001c55f4c95ace62c8a644c09124dd320e49591f51265319e2c88c6698ef0fdc635c8a51ec23e0482985b10b5e35f2634d65b1e51319e09085e898cb59cc59245e9ad8e54ba0aacb0b22de2a8a053c1970f7a18040de96812cde23bc4788a591f02226c2f4812b0236494c1dc9713014e5b840aa914c98bf37bc90943f183de07b41f8898e98b707b494c892e98b340b4b3a4c558bc63e52629c3df2369314649780e10049311e6f79078988b4ca413b4c438322444261fc197222130f62cf809d1c861aa423c8626936317640d089b10e66519a61dc5b10b5e5fca2f4c52d0bd220b261cc6df018217c430a88f1118640d491a92f0986b2e6447990ad11e21a6480a81510b32001c090838b20ae05cc0d6840f16c201b405e9661199d108609f859f084130ce0ce907d20f130be35e84d48f57167c3d54c2dacee2e62615c7f71885309e31492e2984b27b483c8abc983f2aec1c28a90982f2124571485190a22bd2609cc1f000e2bc2572c84915c930368658bd0817f2ec405f8c16818b503c68a80c4979b01740504a5b8ff21fec3dd87c30f522f32283ca5b0eb2141a5f8ca5f102e30825f7c595024205ca0bfd3f102fd2fa630487e52796117c7e84bdba2b2130a5ecc38917a10e065e88bb107022d823f0c7e11825222629788888cd7510c33544a38b6e48d483984a297ab403cb184bcf8a3254f25dfd51122061c3c8db4bbd800e27ba5ddd06f201e4d1a5dbc6d905c656d443485b129991b860a782dd0bda1b842dd8868974300ac2d88f429737001c57a441f829e5dda075c41f01d52e3e8e08c0e96eb04546724b73913a557a5b2d50505aa50b2302c6050f5247cc865453f8bd214fa5b1d67d158d2d7e424835296af2bdc38d8adc96a32b4403a89ee965f001c5684b1d800e2a42579c45319be0fa2570c2a71f1124160a7859923790c7e18f890495a718a45694adf82d63f4256ccd231d2d2b5633482ab0e152b4e319870a958b427c2ab4a5f983a295e0038aee89df30bc61a8c4709de3152529cc1b000e2ba2528c27104de19f4a6d4a459d3e386429c8ea893fb51a438249059e1636e42288f04910f3094482440b8816103444349d38d86274c47f4953800e254a14ecd051a720a7465849d38f963f924a3c9471a7127466e18de10a7237aa4e4c57f03190a5e7328e9d052e377a4e3c25f0cc63eea4e2c76d287d270e1528d16937f019c95342bd857a37b2496c92d1d8a3acc12b8daa923f247c7288dab049e3b124ddc6892d452516b50804d066e52844a249b9851e0a224dac4191efd26be229816092ab2554bd249ad807e515a4d5c0552d81265e107820d0c564b0a4c9c5c51f7926462e3922e908b05bc422498b8696352a4c4d4ff1a9d0c7e18f8f0708a636da226c4f116c50c7e226844f1b750c4e1898e5b062a3832189c313063e38aa4c3c425071e28f232cc59d29d5062ea2b8659169905fe0c5817f0b1925f6009800b014125e67cd8cf5109525de2fc883c850f0a3c14349758cc63ec24b4c60f2ef525968cc81ca92ab25546fb82b91be9255615d8e9a818f) (ReplayFast.packedGroup 6 0x65c2c8927b22de451c537894d129e029a05fc1d9072a02fc0c8928311d228ba1cac655017f16cc40792830b6619c43658395017e3ca4477889b07e63ca44778f81242602fc5d443f387e60ba4b898bc6872b16cc33892830b2214fc1ca8b172da61aca1cac6cb0ce216cc40792830a7e22ec59e85910a7e1794b6991971266420c46d86150c2655f427684f9161e103c1ca8b128d9719c494180bf13ae2882338c5b30ce207649418f2911de3e04365907914c91b2e941853f13fe319c359c80f167119ee3498bd28ce307642d9880f0ce24a0c79488ef1f02484c4eb8a27072e4a0c79488ef11e240d480a889b14d6164462c82ef142519c62d9880f25060eee29f83bb167916ce33885b325063ca44778bf92dea2fd2338c5b30cab14fc59145e9a2de02fc5e445b383b216cc941929522de29b22d9c53f167e4a0c29f8f2911de414c8b98b36877714fc6338a0085df17941dd85e88113511429882ee806f168445880370111156e09692288aab18dc31e872d2dc515460f791528a7f073402744d385b6184c28086930ea5127e20695ac89331de429f440d839e013a1f8c5770f5a3fba1dccf3b06190bbe1018644835f09fc75c41ab8a5e33da05fc12d2361013e0d781d3009e001c05f8f271b6e047c9868bd0817f074c02780bf0856183c003816707c61ecc8fb959b0356068c88180e101f203a407883272f861acc5cc88ef118e0ee4177880b1d2e11ecba485b317fa2efc60742ef864e03643878611000e209c113875916da301c29787b309864d142118faf05de55d21dcc04f017e10ac0e991f70e1e06ac003910301b203a43598b9911e21a6447788c701e203e442488d907165754607840f10162db460e8c07275611ec67843b1820211ba195c201254d0b2e16584f9148d0b2e52a85011485096612c84ff0771096652684f9149502fe05f81d3000e36dc2cc8b9911e642b40d7928b17a102fe0e98dc7009e183c0038db70356068c88180d901f203a407886ef017e308c3e58b9911de231c003822704b2212474b847b275a1c6c26b84350ad64ec46018b610b3e390a12ccb9911e21a64003838b16de103c5b697af180d02fe0038c230bca089c12c871b09a613d44288007250a02fc60393531805089e0038c0e835736dc0e98007035606be02781d30ddd06ae4008be6818717f4866857b21f5013e02781ab035e030c6db81a30f960f844058dd12e4e089c42497410502246cb5d878b03a60cac16542278f160f840d187cb27ce183c6cd8226865705449f38b9911e642b42cc8007024228cc955922920ae05cc4cf8c031a1a01b49328cce859706ac027891b03a61f6a113ce970cf6089c3d88729212d06be02780c30356246c6db8b9911e642b42cc81d30c22001c6e384991092236409087792e4e28cc91487db02a2415c986817318062d841be806d03fe54720d5ca3503a6013c6d680c32e820a0468982ff0fa235cc0d183e12d760ec400383f11b6e2e6447990ad0b320b2c6b383ad17a22d840a8888702ee01b403a823f2c4a300a027c1d3000e013c5f340e3868a53c41a0404f81c606bc3e28db70b32065c02780c303a6183c003832b0a5e1e4c2fd880b21fa397c60e8c0709fe06ac20681ff119910360038bd1075a2d8468f919e8657001c5e88151173223cc85685991092236409092ab0ef2415c0b9837d16c201b4a4c81ff26ea4a9a0d7c1d3009e36dc0618851173223c481a88ef113616640cb85e50f7a55cc2f49197017a1f8c08a87790da23be41d69310835702f449496ea81c728d406181d3009e36dc07186f7173223c480a83e7032e1794308865510921e4c2fd90fd1362273c3e48d7903fe571408a81af017a0acc36581cb029a363c7c840e3800e1544611404f83a61f4c0718555101636dc5cc8dd111ea2464027855501861f1472f81d3000e156c87e404f9b6e2e644788699202a1554071880b1ba20f8c0b387b32b361f1440481970f8e030c2f2861110920484bb2838b017a103c0d5804f1e663d6c24f404f87c6059c3d9959b0d121a1c3e6832b06f60df419482f9231201b40278e2318a106ae20681aa8ab71b441f187b30f8a202438781672b36202c3e38c1d133e301c79984ff0d121d443e682db07322d82071c5551b8e36dc5cc88ef20a6030c37b87c702ce074c003855b1b1a195442487930bf643f44d887b90baa1f246bc81e92b8a038c19a832f0f6a0ddc3448e1f18462dbc3fc4655973223c434c901511de065c2f28601000e14b446c976507161de420789b318461f0c41888bc8aab074c0038be7032e36dc5cc88ef118e23c42cc80c303a6001c2aa8dad0caa19c44d087b302ce0f8cacd8d8d1362302444f878d05e247dcaf687b901b203a49ab8c10913f1ecc0b383e32b36363444f8a2b0ffe47ac1784a2ba3ee57b40788d56913f26c43d9816707c6566c3ac95ed01c203940789105113d26c67708419259d227e373875923ee57b42e296bf2b8a0ab2338d015187e212232acb9911e240d480a88ef1136166406185e50f7a55cc63385e9232e02f43f18849022a1de436887b307c6065c0b38d67056e0acc9fe8209136246941bd81cb00c6316a292cf9b0a4915465cc88ef20a615448b98bde893f072c40480e10ca90d5e0698cee8187030c0d183570fa2183c338974103a6127c00383e11016)) (q (ReplayFast.packedGroup 6 0x1f44a6582450c221c0c06780ff019246ac20580250b86171c98f846d09de1ec4222868f0e1e236643089a2917b3f9c38180cf01fe03247ec80fb08ed1c0e15682b705021c0a210c7d12996179421084cf068e045445e824500da281c466c599029e595499348bd847e281c2a5c19120c1133e19784cf0aad10863e8969f2b1a423c21088bd068e152c08080fb010e0ab413f92072209152e2a580ff019207422a5c2ad290209fc2a59506917b108484782ff0fa25a7ca65860d2b1a064429785e5065e082cae28557266e1024152827f050243a4012923d20ee52340439257029a08fc08184ed0c3246ec45dc8ef1f02227e06f8f25169d222e3e8969f2b1a1ac4a64859f041624e441e86610cba4cdc15b827f01fe03ec7ec847088bb14bc22e907715bd15566cc80f90aa921d621780d31f7e0ada360c2ad055e02f407f80d301e2199c9d386c12792490c273859904b120c63c693fe90033b0c0d982a11e191f6e50990571711184e197978288970e54309844a8fa72e443fb8a0e8f930f4c1cb958d0f0e09846e78f5701e21d6477c46139026015c1e9839705ee43fc1b8906b2b1a064432a86130f9209843c396a9243e243cb398a6d174a31842cc95928f9359cc4ea478785ee0dc43c3801929551e1e835828104fe0bdc0948751067a0cfc09f81370f2a3e9a3a8d06b04fe419cac6820904163f244ca4655872e0f4c17b94e320d65634958852316d25a3c32a82611f124ee232ac4bf27c21302309d673189d112e02b8395072e0f4c17b837120d656349588f9f0c22207c89f83bb2a2243c4130962b03fe08847b3814d129604542cc9243237a02f406c94810a16102a1cac2ef08960e548b7861305de35f2309c53f05de2cf40ec82ef072a31d43098c4d09fe17944928a6a872b2fdc177c6550ea2184c29f8b291eaa2cdc0ec87510a7e195417783948cab19543a8c1d90ea2204c3c391470f923d5453247c98c26451c5274787a28e28ba3b9c5110876025c33547518ee632f43a8478589fe1d349b096788eff14fc58c880114011dceb398bf88e5b0e5c1a041e38b3e10640f146138e5a204c0ec853f0c2628bc8a38b228c271dfc29f8785068614fc3b980570ef617948a38a650826292483186128f0b14fc1a183490efe015c29b877b0bca451c5328a590c2629223bfc53f00ae179459e8b3714021ef43bd8599173230b44008b2718aa23c45858b190a021de480a90350efe1e1c1cb8aff10ea2c7a396c1d90a7e1cb43a9cb3f0ea3451c536472d85de2fdc29f8c948ddf0a8476142ef8a7e17948b78b3d140216645cc88010dde23bc4788b191136405481a839705de3334585471f91162e62377c61711de1bbcb3591e317951bbe5918cc5163d1b2e5c4928917491ace1a38ff1055d19c67c084128caf218451446258bfa48522f4cf81032202fc2f440a79e4a285a02bc1d92506029c9e79283014e3ca44788057202a10e202bc0571c264a0a2d9c0cf019233cca0c40a780ae4a0c2c8853f014e206459e85b3252e0e564098b3e814f076429f8395101e2cfc94180a700ae05141ca85b3025a1f2c40785910a7e17943128617124623c43bc86991cbe280459b838b1652238c38984ff1c6e38cc28887308c4b0514941812d0a7e001c94d8e2105ae2cda2d9c53f16310e5602b8145250614fc3cd88bb11b227dc9268a0280af015c05388130729104e7928a26872b0764209881925063ca44778f81032216442f283950b6617a67928be28b673bd48a38a26872b0f4c1ca4413902620642094395a506164417b8f9f072e461483394fd0c2e23c434c84910ed652441ca8d60882714fc59f8b3d03b214fc4b592830b221794500861724ee23644788b1f0ef21a6417b83d31f3e0e5c8c2906708aa53f43b58341072b4dd4024822b0286058c345405783b2029c02b839525063ca44778f810322104c7928f2911e240546218a2688274a0c79488f10d3216442f281d9082612461cb82f70ed60f4c83585bd0852007c655441387a60e5c30883bb103e453c6318a6c87770e5c629439583b20eec941853f0b662cdc20983a30729104e941841319124a0c2c8853f0bca001c59f8a0107ae1f44407861702422364b4f8b3d11e21de40a19015206a0d1c89395f728dd104e2d983958a7e0e521ddd2830a7e17941cb83bb072e0bdc2c8861711e21a643b587df085244fc4b643bb8a7e314c59f4057814e015c20992830b220eea203c03f007a0d1a02bc1d9250616442f280a7080e104c30b88ef20a60c4429f849100ae16ce29f8b1e892327fc95089f8889714fc59e44138fea4a0c30883d3072e07642098f2911de207c8a78c632dea2992209c7f50c22207c1cb83d30a7e453c6318a00880f1fd41f9c6110fb2207a1ddcef518d22f7a1cacaff2702280205fcef52dea2f7a02bcb9911e21a641c588f3215a04842c8815102e600bc82b88d90cae23bc29686010f52112c46f805700f620e441d88b511d6104c3c286252fa2101a053c0bf1026029c05f92830caa20645fb81d90e3e3ca447781910b2214b42f28601117a23cc85688f10d3240544778f81032228bc090814f237e5d941c5817301b202f4248806d254a2faa053c395014e02fc94188130bd1029e0ec80bf10320e5405f928310260c440534395817e206494181d90775065e8ec822a814f) (q (ReplayFast.packedGroup 6 0x80c100854307e248f422e80a70e3e0964b3c952f14ca13fc2c7841a814f0f5c91e958d0fa218340c880570a5e152c13a80f5020202142058fcd087e0f2c087830708da1a1c053454b8c1a0644297934900d2019c053c58d0b1e54bc4778f810a96029a22ed6c508b90fc6ac685770f621eb41f88e3f0b8e11b222ec60d0a5e200c33e86ab0b3e3f9c2ab90910eb6119c87b9337021e0a9422e81028a87080410187d103221ecc7d28da709a619d41ba8303087e150c38f894a8a8718f479744d38af2058c71f843e88274cdc2ac43fb872a56ac1eb958d0fa2128c02b83fb0826223c024800d0022010c26982ad056e48f41408577280e43a487b958088270e541eb87d12996128c02b820b082619ec2a18245140d19ee0c8871f0a8609145a24543935a08fc2a144138322152c5108e391f66104c2ab43fb872a128cad583d72b1a1f440c885e50c22544472a8303060a134c1fd94b3249251dca1f933f0e5e0adc05e80ff0b664c7c2e18ce326ca54ba269c88f2a9a012402182b726e6152c36043fb872a015c25195ab07ae544472a83030e1e56342f2820b0a960fec71c867b140a287c2698a1887f7015c7d985570af20fec3448f2b0d8324b450346b3968a2f143498bb28cf7167c3d588bc874b563415982b704fe0a0410086451f9219d2018c3a5027a50e42d082f725624afc018833d19ca098468c45e9868e184c1a044a383b2016a105c6b1299218a4105405b8a96005c409805a88f31664365444ba64e23bc2cc85e8887f5634b9644138b1e0964a9740178806005a105d4c91fee1eaa0b9c599029e214c993401783220e5400b83d700fb418402dd67314d9005e225839500ae14bc2f286112b1a005c644881f0fa25a7c02d807d00da040407d80f5010a02742059349004a3f3474183cb0bf20bfc3848173084e1c3c92b8795040e50d413882a3022a1a444668a110f0a283a0b9c1910bca1844277861911de23c47c09015100206441058f25141901f602d83950c22005c40f87d12d3e5634225805700fa09d413b93972692081c009801900d205cc2098139276a108499b9181078d1086936870d09d5104e225801700fa184440f83950fa209d49a48173032217942a582cb0c32096633888ee8417064479287f7170d05ce13a80690322015c2f2859f08ee13b430c88ef1f02152c209407d80b60e543088017103e1f44b4f844b0322015c03e81731ef21ec433e923c82e752b434887d12b1a4e5c12f93490d06004c35594d90c560a2499b8eed032a15dc2c7923d2a5e1c3c39788ef02723e047928bdf0f0a2e1203ec05b072a184400b881f0fa25a7c2258c892b1a015c29f85e50b3e1a840b9826f00fa036407c92070416489c21f8471136a241412c8619237623c40ab89f528b2289203ed7ff0d421a9c2cf87d10c1a5634193820b277a162c91e872f1ece18ec99b807d23165cd4231810284175a7cac680251f9a0f2c1e682ff050649920b9c6a10d4e0e54308881f0fa21834ac6819100ae17949cb825f045a11e400c80671fa21eb440194c300fa1c2498982a3020613b430c88ef1f02231c3e98f2517be50bc5c3407d8a5e17e4a9f8bb880b70e543088017103e1f44b4f844b191256340ff805b020203ec07a808508165c94156405b88960e543088017103e1f4417281ff2b1a015c7e5826f254e088c00c805b0d565214a6c862d286a3be41ab8115017a490c9e485992752017e27f8a4e80b7014400c81ff04de01a40338223051e184440f860d045e563418884490b3e1a9ca4690e90f5a200c140835729860ab407f84710d82045402d82591b7201f47268df30576394a02dc2af0da20ab405e85e5264e23bc4788f81118640d435984a31855005e1ca844b2b561f44a658057002e016c02f8543047e09144be8d190c560a2499b8d6b078d017e3e8969f29965634297859f00be040407d80870126481c0128fcd1d060f2c2fc87092f463444309405f8b3e08fc88f8a07032217942cc814f264e22ec8de405b80ae1ac4a64859f0c561e5433187ab107a197408a9337051202b415187db1681005e3088395089656ac3e894cb0c1a064402b852f0bca222c0b983c729c60f2c14084210a8608fc122806d020203ec01f80a104163f1400b931f00b6017c4c8923d09de163438786190b1e23bc7c0867a8a8706442f28a07264e23bc7c08f2516a510861e3827f21ee1f44b4f94cb2b1a5d9c2108101010e481c78144219fb2167c11f911f08ee0c9c27680f9004a18649de88ef029a3e0444f81ba82e71f44b4f94cb2b1a14bc17f84210aea15dc2bc858f247a54bc47788f31f0242b40b985490f2a0ecc2a18547048a3a0c50391bf01b21c0c036810111b2102c92b47039a4a1c0a0b9c577247a1c3c2cf858f0af215d43e8969f299656342978875068e091408a813f0a8a281c741814f02e601b438148758fa25a7ca65958d032214bc197820910ea17e474191810e0610240368857082623660c8814f237e05dc44f838901be2f5a43ad58d032257142e1933704fe1c0c036810101424c7c33dc4130c2213bc2f288d91e423bc433d8bde8e07064411f8a07237e036403580251e4a25ba210c2ff0fa25a7ca65860d2b1a14bc21087952db60ecc12288bd140e1c0c2fc819301a6154c15683c310e91c0e0a78599237a0364ac696db117a) (ReplayFast.packedGroup 6 0x1e0457f42cb88060f6c0ec842b09aa1ecc09389ef15de0b2c92494770e5e06bc7fb8a911caa0fec1c783b3267e24d475b42cb95de27bc0538781152106be3cd843f2e863e9420d8773290a0244994875b19e5029e6d3842b09aa5d0c053875b111e285c1008a510d7a09dc110865d2655029e6d38e39014e08041d282a70561021640f8085059627041ca81af12b10b2e0118641061652cc204801108560f5c0ec888f21ee15640934085810a0b2c5e08395155d0b2e04289b3035f0e544574085903e0f5c0ec8085059606bc5e042cb83b2084c3bc82cb06564a141a1432b8806287a165c40313de2aec1c18ee2810b07640428bc104272ba40d5ca6118de5e7459940858356207c04281b783b206be557810f88062f1c03e8b18810b100c21583d703b2043c0428126821f323c3ad832b111d02161eb842b03b2100c71c820307e2202405382010a5e183420982b3042602149a4825d00ce06dc8af844302061634276858f0c3623cc856810f251626545f0410f83b2100c1a68a00810b17941eb82010406104c1598809087e56343068403035e527c13a806d010a4ca47e689cf07961ca4343810f0b1a163c30b88f3215a0b2c08f928b119a2c7a165c1d908062804165834d80fa195a109ce39014e10ac297820104060fc420982b3101256344f785990426085c12e81b722be040c92b84ed2136186c17488ef21d62aec1c1834c8827563415392f31d5e4cdc1e388572801084e15981af04ea04045778abb07063ada0d7c20304025634b62867d1ef206bc7b3851101ce040a0d5c1d9103e06ac2098b430426049a209c1d9103e049c55784130427100c0ec83d70856532c109875b142e357411f421387ae10aca658403041633d411f8245141e040407a80fb007e3eccae282b30426155c2e182810c5215d42bb84e50e5e2022209c403168e150c57d41ab8826100c0ec812707ae10ac57486ab111e285c0678049055a0c6c1e18f1d280206aca3246ab88060764530872b023e38b2209c40303b20f5cac6842b024e2264209888f001a033c02482ad06363c74a03862d28ca20242fc86aa882738e47d982a7082522661eb840303b210aca658899024e283c50b8e39041627dc7d985dd0aae163c30b88f3215a28949458a2b262a1b02515c38f16a5289697f8a91047e0e3c84348998806226450fca0100fa29aa50bc88f019e3212507c1d901a60adc7d981270bf24d3c506c88f0ab1280e2d08fb3269a515c7eb49f9a69a4cb415b454b94ca152c4f749f7ab8a38e24fad265280526ce5ee89b318dd1b2e3658b3c93db0e5457a49eb9562015c5e149db9c1a399c29c8e7086130c6c1848e3893af0234a3141af835e273e7b18fcd004a0f2c183846c936b04d408947db9c722aba2d5cbdd0fb631c21d2c5ab0749025629797ef0b4200944d48095027648724d9cb33207e2fca427cabb13de23a493b484d868e043419f4751ab1a080c100884e87130e24426418b831635e20cbc75126ea065c19f445d8b4214bc22e49b188060f4c1fd878705ee1d443b592828f5b532c3d649ad829e21948568bee93472a048b98a7893430e3c557401787124e0c5358a01002e29824cac07d163d25de55f8a7d27be2bda4b7c977299125b63e88fcd0799253e1eb87d1087d253631582031b0d22be55f8abb115e2bd2429c853151d23ae4758b509273204c57b4929872a2dda475d08f15ad23a62cc8ae891c73a4c76882c71bf5214e5768aeb1572214c4f548df9e5223bc53e8aef2dea2bda46dc5e5231123660258524917b1c045a6972691772d0c5028a83228e2bea43aca7d10ea2aea44fc2c11d1522664ed89ed0e0627820d7c1a7003606ba445d277157521d60ab90b52195214e60092bb2195200653e8af713de58fc55d47fd952a276c538963f15091f6e8188b328fa7451c53547b1a0622f7237fc0f501f6040415682b708163d9c37f84e50b8652023adc03d111d049e941879b028a1d6c02b8af5155e049c4f747ad95761c0c577479995de13fc56b478596ee015c548475b95d231bc9268bc0887f007c009800b003610fa381c2192d911b2eb258a6a80bf179430c805f14c91b0629f8a0125824ad2355d09b28020f0c905467b97322802338d33b1f8e4ce22a5d2a314d9150e0ec807c89a7015c03e86110b4214bc40f845d82be18343d986bb2849106eac6820304020ecc4e2923f11320dd2053c0d3054a4cdcae2407d814e204c03e43fb860a524212cc75f278a4edc651407d832201f2053c3950946015cad583d70fa256341fd80a7191e223c024803d0022010c953827704de0ab415b87b32a2208848af877329b1029e02b8395094656ac1fd83d70c1a029c9248259083650f49258799013a4a9c13780672919106ea3b9249296656343e8852f0f6654447d2872f0b661dcc15b948528ea02442fc885684b351dc92494b32b1a1f440c885e5040250fc4e283b31db60f1ca7183cb0e5e09fc0d28fcd244e4c7c99494c1239e13b47bc86190a9623bc38f8670814f015c1ca84a32b560fec1eb87d1014e38e412c841b247a15dc3d883f10aae1984a1e441b9006152c1378a510ff909663e887b31f4a369c12c827701ea0404048840b09a6593c21f4259aa22563433e82590c5e19742d982b684b334f480686aa814f015c1ca84a32b560fec29f83d70322)))) (q (q (ReplayFast.packedGroup 6 0x14fc0874073955e01be008881900de0e540918011103201bc1ca81d903a602fa037c1d900de004440c81d302462cf400888190fa501c62f187bb19061f72037c5e303a6100c008881303b201bc08c881900e201f459f807307a62804053811f250a2e643bc88f11b4e405481a81ad2c9a02f41054073880600440e9881900fa280443d86c080e3074c53e84030022206408c85e303a6076403783430f760d5c1e997430426590c67e895d12c227bc0938ad115ba066c0cc8599264e437447795ff0f4e1e9489a844b014e063ca7d80710e2e01cc5ca8ad6889716642f188cd02e60c8c62a421388060f4cba1801125de523c354809d293e10247d2821304ed0d5e1a1811903b2213a1a1c9390021084e10082030442273c00d87508247004440c8af480df01d409186b500dd048e0378011103214fc0ec8123068505a629f82131445048e2018011103201bc0ec853f00fa043c5008aff071e20d2037c06f02332074008406f80de2ba205fc9ef14fa5c6c55f406f80ea076454880111032074c57a85e32c3e2abc4f78a7d12ba258456b8af70b322684a18932702e61eec67e90dd0246046403795ff03361e9c3d286d280eb204c008c0bf0022206c03a8169101e074c0ec8c6d14c22fcc63897b5166505a61ab80110806203c3e581690f8e0f4c17b843f2d3e41ac2aa871105023e9c0678209056e0e963f6833e86af02fc0088075101e1ad20b4c0bf0022206c03a880f03a631b45ee8c7125462cca05fc01110362ba403ac0bf0022074c03a835700ae45a40b484a1166e28048ba8b2282d3015c8b4845480eb004403a80bf02d214fc1d28bad22de2c621d2c80f179105a603a8aae817f01d40088403101e07640e9835700ae02fc1e9816917922c645e28757144102fe00881d306ae076440783a5089616645cc88ef20a602fc59b92a1163d112e2a18a00874b179459f844b14d906be5e48b19175258fc510416985ee1e4c5cf8786829b1d5c4ef407586220d5c29f81d900ea12843bf8b2280eb00443e5835700ae0764297853f0622100c2508a0112ce25ac08f8b9911e642b4bcf8b1f07a639040b48aff071e4ec446d814d00ea2c9c85c859f08261fb450b8b4d19d60a0445b41699c821f2c2a587ed074a06bc07880fb02d2161c7d2454b9c821f2c2fd85b31e9112861ab801103b212848a3854a8b673ccc33885790ce9152e2f28a652dea23bc02f86192b521ae22a1c54b144d134e3f68fd6894300441ab81d908ab203c29f875286af07641ab81d3083727bc577875714f9104e2fd87cb080219c21ddc3bb13dd0fc699c933b02c60dd21ddca7d157e2b5c3cc95e286af5b54008434d872a06aa195c5e3157e1ef44f788e924024a0c53e814f264e59bc47995ff15222bbc3bc90ad0dae23ac86a432792ea514c33f880885cb17e47eb401183a6004203fc699202a5d9403f838a8597064490792fa836b41e40da886284171b441d241ab8356178c10541ab8596166430b88ef1f02414c0db89a30b32185c4778f81035641e456142cb93c6276493589f28427451c58d420b958227c453f8af92e3a2bc20d5d26b2dea2af2042c9ad25f5005e7ce83270a225b8a008c01103ba207a008c08508062054172801707e200440ec8c6f16662fcc16581ab03fe311a0d5cc6d1a622dda00bc085102a0b9420181ab072a31bc5998bdd17e6005c0ff8c5e802f20541ca8bdd16ee076400b88348357021440a82e503b2029c165820b16660cac1eb958d129e1f44b4f9329280607fc201826f0d0620546368c6f03b24d249cb81ab10620d5c62486d7118a315c1098c3729b213f477c80ff1e310cae40a8c6d07ae1f445bb8bdd29961c0a105c1d90686205420181d905962e6447a891900ae20c496083d70fa25a7c4a7958d09462cdc58f820b03fe4ca4a01826f0d221a0c1ab8b290dae13fc3a687550e1e20247e585870e2a0b0c1958b2a84172e6447990ad0b32015c20181d915fe005c82b8177022a01b4105892c8597298453584a3140100460ec840307b65d0c1dd923321e2461483582f71f3e544416581ff020e06942c482212c56457c3208011069a050a1f8c40307b65d0c1ca8057077643c48c2906b1f3e5444165812903fe041c2c4822122be0d3637f94850a22481a109c213090a473a195c5c91c150b9604281d9014e2ba457a8a7d12be27bc2cc952f11de3e0417282cb20f22afa172caf50b3254bc47888c311de3e0453e814f2e362afc1eb80850fa25a7c4a78abb15ea178c4af8a7d15de3c94b1d81c1031e16e406c83cb079a0bfc140832b05ca4ca410981390f322b5ca3f86d7094202f477c432b8f5a2a42165c403077643c417b8f9f129e4abc22a81ff0b123f24b1580f501f2012c2389484842702744fa41b7984a29ea0d5d3751ee902160ee81d9010a029e20189cd138225ac03e8962810b207c04281ab014e0f6c0ec842b09aa06dc1ca8bf3162a2f0c3de85f10806076450e90792632218c41a8f5905d2405444e816f06e243044898db4836f2ac453a8aab13be5c6c55341ab903e021405381d9036e0e540d541b783b2029c5748abf14fa2bd4b8d89ee814f029c0db8bc0835f5d0c50b85b30749029e0ec82130856100c1ed81d909aa1ecc16580570656029c0d79524865707641958a6b16f6570459e432b880607642698b371402) (q (ReplayFast.packedGroup 6 0x1f6400881971cc60a8c1058eed017a03ec7ab80ad24da09dc1448f650d4a1aa4a3b81ab213e482471c85570b1e54bc478901528b206ca0d5c52f0bf20344a9b4197a9125d0c2f187d90da21d943ac87612dc609c413b822101223f340b996a50e1606ac2c7952f11e240d4a2c964d189d05ceba1852f0bf21bc437294df1ec60f420b1c40303b2065c0088a9113de26840b1820d26b60114b65416383b2065c54889ef1342058c0b8ce891d65058e0a6819703b22a444f789a11d321664a9788f3215a0f4c2f187d900221d8436181630e16199471e817104960954127965082e305c40b9908114e9065e0a68011032e464c43c94f3041a4d6c2d2858f008a54bcaaa88f128b224b45b5419783b205341e997431026178c3ec801102c6084c1518eed017a4dc4a2a9313213e03ec0568025008e065c112858f0b3e1324a97868311e225ec80a94591c7206ce0d98191162108962a985570b8e197ca1d4197925a065c36f8b6a84271f643688ad30ec2065c48f93e919e906ae33386652b0217143ad8556832f178c5be964d12665f6c5034163ae861f642fc816305463bb408e80d12d1e3f24be081971fde51f41e2819b878649b4a3641979eca223a0b1c5f92e8614bc2f187d90da21b943ac8f5702c615cc2bc858f28fa1324be0952f0606537c4788225206a45643f192e70f723f920b1c3fb0bf25d0c99f94df0f6a0fc20a6c1d30fb2004430881d9035605340d8819a829b06ac1cb81d90fb20044308814d03620e541a683db032e0eec2fc87b31f4a5d0c1098455040e462c2048419099e0dc41ba822102c642848ac8cd109aa3d9c14d42138c1a2224ac085d9185e1c120d8c011036105363ec81ab04260e5412c859f029909663ec81d90356084c1a682590fb2004438483db0356084c1cb84551f12150c22585c5064e151487f83310c2515161d884748a875de42e284d51caa133e19884ce88ab5e5477642598fb207640d5839704260d343d983db072a09640a6444b9f12462a12cd5e90832147487f837106ea4a4c237414d95222bbc170814c8427004430881b1a27e207a0d5c01103622a8c20181b103b21f6410981ab04b2065e2c781972a5d09661ed842b09aa00443d9844b0bf21c24105919326c6096414d444b836a0fc41e4820a8427084c0d881d90fb2004430883d3036e15e42c7859f28fa54bc18188f1206a0fcca88832b0e12150c8c983b30896151499b93892d962abc22a8aee8a870044105432b86060f4c33a9743002217e4195820b23260dae1d9844a8657536435e854b0e0a239ca4e862f1889084e0d881d90c22084c1958aae84270f4cba181b103b20044109858f0b3e51f4264952f060623cc46083f32a224f044dd87d90022150c1b587088a87004414d8e591dd90dae2fc87d90d7a1c142a5862f191e4df409c8a9115a22bbc4f7845915b9084e0ec83f32a2200443ec83d32e86084a0d8c1d9002206c425088f1202a2e041b585428a971af44fe43d1860a5f041e885851fc9150e21c8b0a89432e64509436b823e284a02fcb9900bd06c60d8839d0fb20e541e981d9002218440db858f28fa54bc18188f1206a51641b591930766112c2fc8545266e1c249c496cb176a312c22ac6d919ae16fa225d34f22d90dae1ce83d30fb206dc2bc86750b3e004440f842b2a22082c38494d90d7a17e4a6e87050eb651a20dbc3d3073a5d0c00881b7103e10aca88820b232606d41abd0f70766155c42c888e86871cc43674259aa8e2b120dad1932bf106c6201801103b206c45a08259036a167c3588f7b1dcd06d63ec839507a65d0c00881d903622d0412c8e3f10f206dc1f9842b036a2e4c77486d716122dfc98a8a10836b54441e997430a5e00442fc896f18fe26ec1e383cd06060daca9f8cd1036909669c78b808363100c0ec87d9072a0f4c2f1801107e610aca8882590b1e1324a9789bb11e24cdc1e69015031e06cc0d880bd022a4b9c14d9469041d09661ca951107a65d0c008821390f206dc105cb4b1dd906de38485f91c7e2324ab8933f2b024cec99c86451ec6069436183d0836b1ecc30690da83370e5454c8a732e3627720cbc8ef11e23e0481a81b72cea2afa08cc119161501be1ca8a9900de29ca0a6c5e315222b4457786d927ed048e2cc859713cd04660c8967317061c7c50a410f8276545203ec14d156501d64ee8aa10eae2a92039c38f1c9d01be9358aa4802301cc0088819023231bc008811900de01cc4098075021e074c2f8840303b2298403e8b33036a2fca087c06f021e0044409807500e6046420183d303b25d0c8c2906b0f9209fc4248cdb14c2048403e87bb0246535c08382210ef221fc3688ef9019e03ec07894031b9e1a944e7412380de0f4c17b94e30022100c3e4906b230a20640ec881307f609646b08f57032d043e03a80730232004440981d30b5501f608c8c7080eb0464574807383a601cc008881913da01bc008881300e620640ec812300ae1f24365407380222064039839503b202fa039c5e300de04640088403102601cc0ec83d305ee1f248c2906b29c64a0c66d8f2911e21a643ef82591eae26c2039c01110260764039807500222064201807d14025f7458f40a78a461b5203ac0730232213a039c0111032100c57b807d167d01be03a806f02321ad4574406f80de0764008881900e6) (ReplayFast.packedGroup 6 0x45bc04b412794022e64477889b199a0b5c59041238246451c16b8b3a82470b5c5344097a28e025a08cd6d71fbd043e039880f15ee07640e980731032106a03ac1d300e60044407803100e9025e4fd95d7145a596c518407580ea2e2a03ec5fb0a5e4b9c7768cd501961fb43f484ad0b525baa03ac155174901ce0188395023100c620180752a220044018880f17461f4489f881303a60f4c308807300fa07640db85790b1e167ca3e84c906561c24105919304ba089448491d50336040c2ee84ed0c2e23c480a8af5012e288ca288b1a812f2cf46708a6a80fb01d44078031029901ce03a880f006205340188075101e004489f881308ba2deca8881d307a601cc7c494f30b4a08944dd823e80e7203c0088ba300e6065c5e3407587a6004409188190f96043c1ce807505ee41ac83392b129fa274c2aa90fd1e9210a49418779024d01d6087839d02460f4c0ec881903a6004403e8169012e01d45099147161505a6091881903a606c209fc10101ea102c9944097a3261f2c2fd8e1d2ca651f42ac819b0fda551c14d407d821e0e7409183d303b21f2c40c81d300220fbca44807d253617ec2aa81b3027e05a404b831b033619c204bc26f2cce5224ac687cb290a05cc87f83cb196a3f3404b8511172d05ce93687cb078632e474b416984de088413b8e410bf656343e583c7079a0c0c1b685d702d21fcc99c859f29b105a63f6948505be1dcc1a1413f8bf656343e58091013a040407d875b1f9a38e41e583cd0fda066c9368cf9235501f6087812303b220640e98169027e015c03e413f873a52241e981d92b1a2064008813f0aaa49b40da826f04ee08840b941b58f96024407d8fcd15b105a6087839d02460f4c0ec881903a605a41378277044205cc0d8c05711be4a0a0b9c3d303b21f2c40c80110bf604fc93681b1032a066ca3e410f87a6048c008810f02e60e5c0ec8f9f20d64614958844b229e1e44476821082e7043c1e9812300224da49ad8f49132e4cda087c123021e0e5c17b833d067e04543bc879312464a0a087c40303b2043c02b9283028a2abc71c87792606248a087c1d9024620640e9801102e606cc087807580ea29ca087c10f168106ce5818a97228e282a0b9c1230bf614bc0ec87cb1032074c1e980110c2204fc93681b10d6206cc0b48173123e2a420d9c6b111761acc9f5824504963f947fe8dba82e704fc0b48172836317ec3e580110b3e104c3f682a31cc603fcb9e973482e717ec3588173123e1fb415180ff10ee1ce45bc41738d62179418d933b1c725cc4181858f0282185c02188f11bca405421c8f6c82d31f2c07d875b05461fb471c413f8bf60f1c9738eed06061fb47ed96ea80fb29d403e8aac82470f4c008813f02d241ac09184292d1e1552091c13f02d20e743088123036105a60188af5006207640e9816914d62e6408f88f1202a10e459e413f880656ac01883d3002204fc958812302e60532091c3d305ee53f4958906720d600440188ba3067a0cfc08a87791246048c941413f806200445bd813f29e61694496413f806256ac0ec8b7b00222bd45d18169027e0e3c5354073956227c4549807315e1065e0cb8b012c0a28220cbc1f31ca239741c782e114cd053602b8af4824f598c19e411980622bd2087c53f1426570458540bf8b42043a018c14d03a602fc40980312506015c08c80bf0fb200c4008913f03b2049a05fc03100ae076405f81d900624a0c2c880570bc6004430883d307e6065c1cb82f71f3e43fc79488f10d3212443b58f8903661de4895872d14fa1e144f78663022a15145a888cc836700441e98397230a41ac01892830b22178c79488f10d32124490f82f70ed640d43ec8057124655f408a8d610c5a31e468c8103254a14a4b0788d0832f1f64093c611024d0536018805700222a8a08ccaef18b22afa037c783155d00c6008814d023200c440981d300de0f4c835958d032e06ca037c0110bc61f6403741b38062004408c8397029a074c0ec881307a6461483582f70caa26ec90f90ff121e2a8c3ec8011094612845868b0512fe2c1a018c1d3006105ce2258d6b28f904fe75981711cba1d841248ee68063053408c803102e600441e9906b2b1a04fc0cbd68f04c104fe1e992b105ee419c83583970fb200447cf852f08960cfc19e81238f2a04fc32a81230faa3d943858648824747b47f286c3054500c608c83970fb200441ca83d31f3e00c417b92b12b1a048c8c5844b08120982091c7d909460cfc19e8779022a3564478867a823305344098123032e00440ec81191545065e008840d1545048e0e987d902460e540a68173902625da091c1d30245058e059926d1eca176a091c3d3029a204c3ec801102c6065c0b9919303b24bbc091952f11e240d40d9821315ee1eec2f187e30dbe2b5a0b9c163073a05340ec819707a600449b794892e861f643ac87611eae09c413b8221012203ec7e692e72d4a05cc0bc870b11ce19943ed41978022065c8c981d9029a058c1ce83d310261f640d98213044a4e24b6581b50b1e54bc4789015206a5164627960f049e286c8a38b10849f0c8c21c8b28836b464c0da85c506ad08961e3933706060daa109d1930a4617e4aaa84bf2a8e01142ea8a0c836700448c983d328be002c0068179078e4cdc1b5419783b2058c1ce814d29120f4cba188130bc6))) (q (ReplayFast.packedGroup 6 0x3cf4870407388be11a42c64019901e00643d9815f281e566c1ef83a1029a45a40aa81ed03d2049c039800706e619e44c7407392be00662fd852f0b4226a43d9860d02be062c00c807307be0f8c403809500ea5b5c87285530fda119c22d873880eb14bc2d089a9003217ecbf78075012a02dc03988070162506c0cb8fd708b61ecc0af944d27e2040a04ac073100e0f7c3d9815f003251342d097ef00ea1f1404b85fb0a5e26a43068e971faa02547ec941b016a065c7eb93f108b6040a04ac0750bf6057c2d081350226154c1ac93f1031901ce3d9860d0032546c0af944d2fde01d440587c5012e17ec29784d50ac61ecc00c815f289a202c3e284d500ea45a42fd860d0e5e0ea40ca40198b425fbc406818b10161f14407809722d217ec29789a90c1a057c00c84432b3a0254051880709b2136c2ed81950246044403941238c1a14bc3e285fb0bb645a409a96d7283602dc7c594971fae18b40919116832b203c8b487b30c1a057c2d0852f06c9048e2fd84c50846048c68a8195000e06c40d98501052e2a6a0d9c007052e2a7a0d8ce6f1545065614b8b8c81470064bf7852f0b4226a404b80750886028c3e285fb0c1a065409a8025084e506c24385db016e065c7eb97a10bf65fbc03a80190a5e16844d480970886028c0ca8135004a506c30687c5090e176c05b87f3032f1e3c3c487ed091219120cac0190b42025c05185fb2c1246aa051c0970a5e16844d484432b3a1f1403a85fb2fde138426e8ed7273a02c48728d9323561e243f695a90c8a0a143674095998e0f8c7d7892e803301d48b4852f0b4226a43d9860d02be19dc2238fb700ca006488183e30f9a22e40c280739f16439200cc7b30b42183429789a900ea111c836815f1f6e202c2fd819522d201cca8880950e5e3d9c1d080190d7a280cbaf40738a5e16844d48075088e004c30687b30cee5fbc40587c50bf606a474b8fd5234201cc245827d0a5e16844d48075088e004c30687c50f6619dc0d48e9710163f542fd91a100e6122c3c48fd71f7e1fca039c60d0f8a3a5c3d985a10a5e26a403a844720da057c7db86770bf60654406880f012e45a431d84811f520c34051837707425a84093975300e5062e405880f14bd02563d9815f281e17ec30685a10a5e045c1ef83791d061aec10f80948313325c5f341878bf65312093d1690bf60e845018127055d05ce003895e824f061409341559302001c4ab41278fda439200cd1690bf60e84501839f00ea057c2d087cb1c82006415792dd117a049c0aa86fd0dd6140c2e6941d0c8a07ac0a682350136428a00cce410f9601d42fd81ed003204ec7999620803345a42fd83a114060e7c03a85a1003210241158fd70aa6061c76f897b046a254c4b94169963a2d820aac36306ba0f1a0a6c971000e254209dc1ed2579049e1e68359079d048e2fd87ed0e0210bc7eb410f8196120c67c40bf95fa001c53840758f6a18d4319809702be16848b4852f017e345403a810f06f20ddc091914525a2163463f8445024e0ef48bb41278c7218dc2d085fb0a5e4b9c776890d1fae154c3f58135219d048e3da815f0a5e1684087837706f219cc0918b41013209ba091cd231cc633541de8ff4821f1ed4345822110ba33645a0407582be168429780750d160d7c6ad4075874202fc68a85a10bf601d40878123024e321c687818708d6154a093c0bf1a2a0e8403a8cdd021d048e68a85fb02462d04691890d09a5048e2fd8c871a1e428c37a86b0821f398c5a08189190d01d61d0839f017e34540918075017e0e8429785a102be451496887b50b1a111408787e70246025c05f839f074214bc2d0815f25a21ed42c684450d0e345421b86390c6e18cc2fd87d91e3e5d4c0128117026a0a2c2a98eed09620dcc5a097c90ed22a741208a9f09f22a82091c0bf074214bc2d0815f228a4b443da858d088a1fb4087cd150c5217ec29790e51fae04d40c39117046a2d0408784bb13a65da2087c6390c6e456415140bf8f6a18e431b86350c52057c2d091690bf614bc05f810f1e9243947eb87f3026a525c2e597e1228a1a2c222911706ee03541d094a3056d043e05f80110c6a025c8b48123021e0e844a2812706b60adc1d08b4d015a057c319818b022e04ea093c2b707422d3405685cd02be049c4da82b7027718e431b802501e216040c4806a824f004431993d10315043e091860d0c1e02fc00887b50c6e18d4314809702be45a4087837506ee08841f58b4d022e217a087c1230b9602fc31b86330c52025c8b4810f04420da40c5843f0949043e0938123002202fc66587b502be16848b48379021e1a7c92883bd1fd603ec0c6410f8f6a057c1bc8123002202fc8b493e5021e2d32093c123002202fc2fd8ccb0f6a057c8b492ed0566280c110867527ca0dda091c0970a5e16840af87b50b1a111405f86390c6e18cc09182b7055e02b401281172719048e29785a102be1a2c96891690bf6280c1d0810f813209d205fc7010dee004404b815f0b4217ec297810f05521fb47eb80bf29dd043e3f687010dee00440af85a10bf614bc8728fd711b202fe6659144812f16842fd813b21ca025c3f689f8812f04ec2fd815f0b4202fc1d090e5073e4d3499687ed00eb0a8c64640738fda14bc91b86bb20b100c6039810f00ea074c01881d91032203c6408123024e) (q (ReplayFast.packedGroup 6 0x190614793628c7f0a3c8ea463d851e1c3231bc28f244518c6147935a8c5f0a3c8284625851e4b82309d2ed0145172e147909e8b930a3c48045bf851e3fea2d9c28f11f916ae14788768b0b0a3c7c44563851e3e122abc28f1f4515561478f648a971bb405142ab8556028a100c2010145082610480a2842b0a3c10a42a5854a028a153c2a701450a0614080a2819b033405141ff83fe028a108c28f04210836147820c850b0a3c14245458dce028a2a1c6f90145140e147870889c30a3c38540d7851e035a145c28f05150ade15b80a28407080c05144db8de6028a156c2ad0145136614787048193032405140cf819e028a13fc27f0145134e3ef80a28993397c05144a58e02028a250c1672289124636e94810145122e2438a5e81a7034c051448987a641aa243c1dd18d9120e4038e0088d70044051855708d511e652b8b37039e3072236cd2d1a720a44682445d914202b4110420f8022028c05e805f053a4b9c1518d1b0fe2274a02fc0110146100c02f92e10cda346463c87ed2d96117464082a11c6a083c6de445d8806017c3f680110cda31e405196cb1a324b846e98dc31b2e083e0b7825103b2281a02fc0111f12017c33482110092386c0058d5301464a0c0bc83fc80bf117440d8819101e083c236847916ee00c400880bd08063e240ec81d301fe1ff40da805700be36c44788115202a06b223cc01108ba31f420180fb125911b6008845d18fa206c107840321fa03ec496878488bb3d6c10780111f12028c200845d0f9643f45b8846b80f24a0a22ec01116ce0652107c01126b639641078dc10329083e008820d001a002c107862d0c564d6c7ad87cb08ba0c2c1e993d288bb1f2c00893ec87fb34bca0689d10526386429c8e9e835715d42c48587136d05c60ff8399067901e6a0689d1054238d478485391e2d009e00880a31dda0a8c05681d900763fec06b8027008e03c407f8171035600440518e691be2367470680791ccd06ae00880a305463bb405680d7008e00ec05e81ab1ce6368473b844f08ba0ff4730816f143a286c5028a1909fe53743548bc487fb004405183fd26dd117672b8251080639820b8c45d02e107ee66f81fa82e300440518dbd1c6a381c7868ec71e12100c1238053089e196c0b881fb193e5e3a22ec01101460a7c6fc8e211d8236ac7618079880601e40b7817088b71b241ac41ab9b96427c707401f803e06aa09dc01f0275115600f89ce8113007c04440d5803e0352225c01f0c4900de00f8036888f007c3b940c5803e031221cc01f0cd503ae00f80ea8853007c42b441b803e25a2209c01f12c9103600f846c8273007c09c440b803e2ee200ec01f0039052e00f814a8813007c8ac43fb803e57321fac01f29bd0fce00f8d0687e3007ca2243eb803e489a1edc01f2a7d0f5e00f950287a3007c8cc424d803e0932158c01f05610f3e00f842885db007c17643cd803e42ca1ddc01f1b910ede00f96248753007c7a343a1803e57821cec01f09490e5e00f9418872b007c7e4438f803e47ba1bcc01f1f990dd600f926486e7007c92b4371803e46321b6c01f21dd0dae00f910486d3007c8834365803e43a21b1c01f21410d7e00f8f6286bb007c497435b803e3cda1acc01f0c89009600f802486af007c29185f90a5e561a02dc0312c7e2adc02d8ba6869b18c4ab7434398da1a4c61b432b803e25b2193caef0d262b42191c01f17b50bbe651876885d7004422a80a28513055415b828885bf0c4435a42b580221c2c40c87068567007c2c2857f00c23f347b98024855f2ff45ff8c0b09ee3062154cf3b2206310214dc42516c1093e70a824f04c10a66215881e852f34fc8388ce6836306c45e0427d8bf24cfc2ac424f86460c7412742619c2e36fa12cc0111a2d093e6ea8eaa807b00f4ae8424b8dee028a10fc21f02e705cc4cd422583da07a4a4392e7014508861578eed0145087e0f681e90022028c9738eed0c6218fc110870b0976260c321933f043d088640c8011014607b40f48eed292a07b400880a303d24b9c77684bb13061fb410fd7612b8e0b9474a4213ae4e028a105c629269507ce45288ad1f02420c0dbd56b038106d62e293208367007c0f692988363015c55741979762008e0038aae803f06cc4e689630362008c4e0801f05dd008e0ee81b0803f06c40088963036627340da863d0c82008c00f80310a7e26344b584a3032240c44c2830b13aa1c7c1eb894b214a171c0cb41b3836e06cc4e041b792c606c4018853f0bca203c4c6896b13aa599452e84ed0e1e5b8a0dac1b5000e258a0dac99f036e06d440a8f52836f06d440e899e836306c44b141b592c6001c4e08057133d06ce0d988171ea506ce4b1880f0363001c4cf41978512498203fc07f10c5065614d818d8566028a0c5c7ed0f35055615a8299014504d62408fa9097d025617583f5114a22b444d9083012a185a093d05b2a5d048e7c0963082275eec15f91c28147044c0518aa3000e2e3435a88151739044e5518007171a00c429f80a317122e0458580b51426001c0ec8b8c816b0e0c98a40a39546001c5c680a3016a2e7429f80570bca2c2c0899169101e11e45094113800e2e342518ba2816b028c5518007016a2a8c0038b892f9240c494f40b5971a075c58540a39546001c5c68031173a07745c640958b6216bc1db4075a75e) (ReplayFast.packedGroup 6 0x7340ea83070f8e00440f480c712fa104c41183e10e0d031e00a854301a61bac7d9819500e6013c2918103039a0754337840f060e00443078419010e11a422f86f30e1e043c13f811d0b82177465182ed0ef25a840da80c709420bc4003853f17ca28eca258c1485e3214c674861711de23c4829869914b614ec57341b58022201c3e6885f036a10147438dff057e3ad2176c1e910460bc41fd880705f60ca442f864d036b2ad44f28389150d043e0278523002a1bac20c86f300e6075418387c703d2104c403836280e7148c00a854301a6264c0278103060e1bac0f4860f0bfa043c67c83d10b9e12040da8fb321fa1fcc379884b07ae1a1403941b5802a1f1c0f4804f0a460c1c2a1810f0826034c08186eb027e0274135884b098e26940ca969123490056027852305da1bd400a81032aaa264c36a858521fa1b1200ac2ed03d2148c37a810f009e0c1c40c80fb0e3a06d436a866f101600542ec83710f96104c34f84c70cf60e641f3401585da06d436a880b0a461bd402783070e3a12ac0f4810f01f617f442d90fd0fe60054425870d2fee2cb435481d10d9251b40e285c4836b148c17686f5009e0c1c38e80fb0bfa12fc0da84810fe61c360f4870d066e0f5c34f867b098d1c762fe8585042206d4a1943238a4607a4009801b0196047419181030bf21b12363c2bb1d4917165ec8e9d1d7e3dbc4a4448381960684b0e42ed83a607541768822860f011401f810285db013c17680cb060e1f3c14282bc860f0bb402780cb0e3a26e440384831d3a0aec75f42ed809e148c081860f05da0c1c2e295550b0a1b1604e884a8b8b195c3ac87ce860f1aec29785f9098a1b9432b87d10e150bb6291804f020600fc0ca863704ba2552027c0e105da013c2a184bd10f5013e17685f9009e03c4aaa81950b0a212c31f8b2c809f0bb42fc85fd0bea038407281e900221bac069804d0cde212c012804f03fe2cb40e68145234a208c0f482f10e3a0c1cb5f8194809f038407281e90dd6013401283d105da17e442580d30bfa17d42e285c11f66127c0e6819506c6013cb5f83e12d3d013e069819506c61bac00885230c1e1b243b491f708ce20143268c1b009e2b1a326c4051dc50d8e008882285db0bb41b1800d0c6e19343ea86eb01a617542408fb3032a5afc0e4969e8c9b0bb41b1800d0c6e148c2c286c68c6f19a4108854286c7148c17681e901ca10240708025009a1bac26186f50eb21934240885703aa074c0e488230c6e2022176c0e101ca148c0f4887f05da0094026832285db07a443f852305da1da434f866306c60384072800d042a034c0e4888e86c70394070887f03fe08140f48025033e183c29a8163060303c40ca42ed90fe03a407080e50a4607a436282ed03fe081c102863f004a065424f80ef0cf61cd41ac836506c6202c18088770eed19ee34f94b085db148c43f80e101ca07a444480110402034c1e888990d3e1a2434281c907e6073413a83ab06f60bb433d489990fe2224101820103d2148c36280e90e6a038407280d3100e223e22a867a9113148c36a86c781e2130a362c0e101ca1b1c362885a90ff03c4070854310f705e40e488799d7e377c1498e9c90ef0cec1d991a490bf001c42ec53f1835216e307930f0c9b07a401284090c9921663ac868e90af17542e280450c9b0134260449f866a0ca48d244878c9a11441214479a04e55f200fc5f92746145c23f931f274a182c1af8357003e55b20b8d31b137102d65778171090e00c45ef8479016a127c9478a68893f58fc53240b588f202d45e28171090e015c8b484a318e911e60b88487093e2cda05ac171090e127c0188bdf016a11e494e89fe816b05c4243803117be02d40ec8a6482e356b424540a382e2028a147c28f1f9d213e147885a869b0a3c1a64849851e39620b1c28f02c5061e0c380a2906b24dc05147fd93f2028a3f5c28f2cfd066e147819a827704ec05140a7814e028a3f3c8d901451f8eb2f80a288ab115405147df929a028a3edcf710145022604480a281ab035405147d596d2028a2f4c28f0bd110861478420887f10fc05140118022028a071c0e30145149629280a28fa70a3c56947c99df2028a3e3ccc101451ed661e80a28f5b0a3cab8403b851e00ea3ccc28f13a51e561478c788f230a3c6904787851e232224dc28f09351e0e147909c8f030a3cb9a45318a62028a313c6270145103620680a28a83150405145bd8b7a028a083c107014507de14781f682f30a3c0bc40838106028a3bfc28f23d91dce14791c48ed70a3ca79475b851e51523abc28f1a751d56b0f80a28ea70a3cbab4751851e4c4a3a6c28f2d9d1cb6147966c8e570a3c64e471f851e3e1a388c28f2dbd1c3614795468e170a3c7f24709ab52028a383d2cf01451c161478e1c8e070a3c5f64701851e3c6a37fc28f2e751bf614790888df30a3c68b43c9851e0f2237bc28f29151bce9a180a287e30fc405145a5851e1692376c28f2d051bae77080a28dcf0a3c90846dd851e3f8a36ac28f23251b4e14797328d9f0a3c93346c1851e5a5a176c2ed01451aee147926c8d7339f405146b3851e594a355c28f25bd1a2e14791c88cf7586c0514679851e450233bd4d7014519ce147945e8cd70a3ca4e4657851e23fa32ac28f25ed1926a0f80a2872f0e5c0514645851e3242321c28f18f9))))) (q (q (q (ReplayFast.packedGroup 6 0x1cb42bd8123016605e44dc862f006609fc07381990c1207b4151941304d2076c30e96cb02c60d8c1bc820500450106019827f0332048c0ea83ef0a26204440b8761008205ac38882a2808316742f9883d1a6e02cc0f687fd056e0fac29291ab2ef2196412f83b3138a3694085810900ca48fc69940338246039c0cc80b30a2607b402080330be6167440b855303b64b3407a836b00ca51dc4dc808905124e643fe866d09be0de41d04089824602cc289881728ee26e4924881103aa001c1f781ed054e136c140934104320d7c2eb84dd29c634ac7b5836f035500ce09180b30a2600cc31f81790ed100ce0ea812301b20fbc13c81ed00660a9c9cc870f279a1c8c40b80f503b62ef4206963110ce21f416682d105b2085c58e862704ea02243cd8da7075500ce020819903aa048c289881103b603d406c8007006609cc1be8277163a0cb61c889ee84e7001c4f783f917aa1032019c0f507de1cdc16c8b1d04ee09cc6a28032808309fc0cc81231f3605ac3ed8041056e1674a87416b9f3602cc0bc82a2808309fc7cd812301ce066440881d5000e0fbc289860903da1f9c2928613056e003402084db2a1e10b42f981db1a6e0a0426e83690f1a0fc41b094e305ee0cb40b592052b962a421b0c3ed077a10dc1b093b886d3175c2ea800707de182410c93410b1a538c695836f06c209cc11a8425296a2a0a140c00707de4e941f8878d0046214457b8ad713de25744b08a7d0bda00aa13fc12301ce066405981d507de07b41a789b92d7e03d41a785a3102240e42868661076e1a7413f804d0ec20ada13fc45504360fb2116c75d0a0906ae1398235152106660788122824b001c5714123902e2e6c09185130d76139c092870f0f760b54bdc412590223262091c00710222bdc0ed81d507de205c428800708b62b5c2f6822d08762b4453e896112ba110422184350a2618240f689ef0b3611a488e918f15762afc13f828100562abc0d5812301ba036c00389ef231e2afc88e8abb15a2166c0a78ad70bda1eec4b0895d0b0e162430481ab1f02414c89a88f723661c5c38c81990f4a049422f8ae2824b17b409288dd11ae20dc4988e85105e4674b1a9446824b10442cd85ed258e14ec092962c83570bdc2bd88a511a60fe41be83690356134c60b4469800e07b416c8a9108d20b0cb5891350b6a067445288d30c0a2afcb428abb04fe2abc1cc80a30b7a0dac57144698f76001c0f696312386218c7c0886b15761a6445289432d0a1fe4557870f0732139c3668fd507ae16f40948ae288bf0dac6e28be90205116e2fa847f0fa9104e00383ef07da307c57b8af529c60ba443a420184020ada116c8110a2607542728fd509d21c3c391861f0eb21d7400383ef15ee29f489a88a503b627bcb428aaf045a340c548422d8b9e18243e481ff01f6189c13b96291a8a08b4a71806705fe35ea206c00714f90fce1d782f707590a6e14d90ec87cf11fc37883a08067377c77d8e6500663bf21ebc3f106b21a943b4428d8dee0a9a032c1ed1faa1ccc14684e709c651c4a3b806506d61f921bfc00706fe2aea1e8c85d158d0e3e35d85da871315c44e443838cfa116a1bdc67901470bdc0514363800e0e344f7429b8622261c14d43078a7e2b1a180cf8111de219c46594610aba469a178c3652a410b3e3ba87d68497183c250421984960862019c0330cb6125c0f0891510e6001c423800285531d648fb882284331db499f41cb8966129a063c2af000e031a0dac19d2c2e229461d8d9e83433ea433384e0831b0864167415b954e001c5d540e18cd21362061c015018655e40da40c3831a01cc403801501c2072cba080c305524b2c43c40c3802a030cac58073031a201c07081cb06025d0440181b50a7e3cec186815b039a068412d837b075506868ff81a11dc5056e0ad816703423fe20e5c63f0c82072c68940e180e6201c0c681b50c220054070863f060e17f441340e180e6201c0c6801503d203841788301040a0d8c35e810f01861cbc33e86870d12084c24f827486c701cc403818d06473bfc74e82951d7d0c060c68073100e038417881b5002a07a41918301032a3cec3ca813904150c8e2c2853f002a19a408787ed1aa608442fe934f00920ff457142f183d200fc1e883f301f60844334819484270f44711802481c3038424141c7a9ce26aa0c6c1b5031a1844178418d831a201c03941a1ad36279455483831569063600a80c32b16071c25280730f8a17f406981e9031a0aa40d041c7894a01cc1f082131006071a176c59913dd072e88191dd1e76162418590cd2b1506d60398015036a562c1768803100e203463681cb05ae3afa183c6c90c822cc438041cb80e61f142fe81e9094a13240e382a90396068630787331faa004c00581a10bb615fc1ae42a9a79a0c020e3c66d01a601cc0f4860f0346344c20683311efa1a1c154852f038e03e42c6854709850bc600a882685db00540ea88268397034c0c641b580e6142c074847f219a4c7c2c487ff100e072c2e381b4818711fc285931f00e617f43e280c3036b068442d410f8cd20a3a039c1d300e5031e0538adb09ee2b32053c50109f22b2a039c01503aa2092027c63309020e3a00ac1e90a46013c00a80110a861f1c069830703aa040c03980c7064609ac20980a7100e208a063c073009e148c00a80d30206) (q (ReplayFast.packedGroup 6 0x218c97d42d3802231bc3dd8ae92fce2cca038c22100fa1fb40fb8813002233540bb846d05220a640ec877900621b44365807115ee0a0459f405b83b2016a14cc665267e48fc7ef884e8523004411081f70eca3a84409881d00fa19941e487ed0ef205dc66a86d105221384a3b831103b2016c14c8c6f18e22ccc2f687bb0fba24ac829904b17ba1224b358bf2853302ac2ec85d70b8e004427d84f101ae1e04bb3857509c630c202dcc4d1892313c594805b149d0a460fb881d044201f433287ed0dca044c11583f50f1a0d5c2008403078e0c82115c21f12ce272c4af8281137907de110807d0cca1fb4008846d02ee33541a685030f5a04640fb8f3907b61b4a0fbc177044201f43f680110a0612d47508cd508da199408c80ab09761a2c35f83ef07923a8c0d680b528ee1b4c20088090aee154cb6b8333078d06b63a581a18e7e3b2208cc3ef1f5207dc1b387e91fbd029e1a38e3906ad01f6148807d08060d1a03ec40102ee010c14881dd002211b466a822101fe03ec20180f11d4205d4426807d0eb220643b0842729ba029c3e9875101ae08ac0558235152224a4008933703422ddc5b5847309f61132053c17701f6088403e876129ba0a4420180430eb2206440981d9205e0cfc00880f1022a077405e846d19aa12f406584bb0dca42142c780a709120464365952f11e240540d6888b15ed04660088b7705a6238a053c2cf023101f60ec81770086100c8178291109a05d400880ff1d4203c407d811508da335411080a7064e01f414c432787de140c3f4877e814f0044110817707de07640218403205e0a44426833f02ea03fc75080f101f604540ee80bd08da335417f82990fd21c7c21484bb211e102422590850b1e0e843418223014d0a66008822102ee0fbc0ee80bd0a061eb425d908f02724214a6c858f29ba029e7518f6d014e0d0c5bb40a7a486029c1938b7885230fb40ee81d902ee0884008835708020a447ed976305310a46008822102ee0fb41ab83ef052106be1f881af17810fc60188bc087df1fc425e8502853311b40bb8cd50b9605147ed810b00fa0a647ef429182ee5bac0bb8011250610cca068a450522276a1f6c1d902ee100c188831b1fba38e21f5c809247a1b021f3c53502163efa1d4c32f292d048e2bf857b0a6a048a1d0c5750af201aa1cfcf111b7a095c77443838cd20124108436f9036140a142c6bb0d823fcc142436980462aa20c9c6c303250d860bc800b2d1901fe0c8807f25f50d5e0118bb110262abc35a81d90a7e00c40d743518b3242bcb17430988fa13c406f83010382577c2b584d081d70d3c297859f289a10dc3d780eb076e21ba168c419211e39d485c878909020d62166c5e12e450ade27a95f1275d0ab607a91028547165c717404f8c56013a0cdc3c503350a7e188830880670e7c0194295805e121a144c4f70f410a063ec84a284ff1e4400840838eea020a139c1ed070508662a28530832726e40084177a5ce0ab20bac551043d0496a1c821e822707bc3b88358820f14d438140e391c202d203ac0df0e3601d2047c08f2c61032615182b68057076c40b8b9b177a00ac003895d12c22abc5d080a383aa1032015c00713de075400380e3020e10344af814f02261eec2ce85f3043205ac8e08b6515ba144c01580a305b22a440ff8677055a088407880cf01921d64a61836b2355028e003895f07de463c0c48125114a0fe41c88a9103fe028c33b82ad01920daa092c7f51f0244d4b1888f70e1e03640c7819309cd044e08387bb000e07542068abb070e044c2fb410787de205c42840e3902e0fbc42880070432038c0928175163a27bc1cc87bb0bce0fbc083818902ee5414834964d03fe1de4368884d068e55fc15b4177800e27bc4958f8120f2075453e41078b2a1eec5b280a3020e045424c4175800e27bc09283910b2a1eec3fa80071a0622944548f8120a642b48d987f90ada1c3c0bb8b5103aa29f4b1880d9222a2d5a071c00715c6205c1f788510432001c3dd8abb219624ec81a9505000e2aec4f787a9070e05448658943112a0d441749699127a42b449d86990b2a14b430284350f7608641f785f702ea05dc08a806d0476038c5488779248e4dac5684219800e05ac56b41938baa33fa0b5c81d02d61fbc0b5881d158e205c42882730f76266c10c816d102218440a78b6316be167435a882b032606241ab8b8e84e705ac408881d184508b63ac876107ea47ec2c4867482d720440038af703aa086440b83ef10a21eec116800712be17d428f840d029e30cc16a91c103125bcc4348add0e1e063c00f816b0752550494383e7109603c4151422d9022326410c881703aa10340a785430bea034caa8800707de21449488adc8433076c40e8bbd1065085e6968d39052a35b2104c143068906ae2c28637098506665978c0282d7147c2d18f51087608b423b80ef0a0d048e035802482130cbc33540899f66212431884c281070f1445940659a0a35b414f8d38808334342028887147900ce1cd8bb0805700ac0cc81230166144c2fa847f010605e486f402b83b6205c020881103aa001c0198af515ee4b144f7895d12c22abc0158a7c806707540918811033209fc01980650c3e205c3b082b70cc602cc289860903da1f2410494130d5e42ac1f596bf08824e9429a858d072a104a032c5130d76) (ReplayFast.packedGroup 6 0x10cc153961d010e009210bc2170e8e1d2c6c242179a821d146a34049806a013433782f50a5e486c2e7857b0b8215c4b06804908ed03f610b80fd03ce00442e885c10fe621420f3c0350a5e486c091c23d0b0903f60f380fd006a048c36a823904f30bdc32b421783ce03f429780350a6614d413c83a9061a085c158c433128d0aae01a858504721a8434b421781fa079c13c803510da270c01a82170a6a03f429981e704f20c3429793a107520aac34e867d06290aae0ff866f03d2514c3ae93da84f300d4297804d2436174417b86d51f66004426482930d520ac441041e781fa14bc01a921b0ba215fcb24832f03ce4e847ae8279002213240ff82d30a5e00d40ff80110afe4e847ae8005055610cc0208cae855700d4297921b08c60aaa169cd35191628245148385147d0aae2e085cf10690a4e15282a710d909e607e9649065e00d429781e7274214cc337826d8b0a1aa435082390d2e094e1398314847314bc696821708660a4a0f3c0fd2c920cbc01a857f02461614af9823903cd08f62bd85710a3a52f211cc0350a5e486c2c285d10af617042b887f3095e52f20f3c0350a5e103c57a8ae517c229ac428838b00ae234c637881503ae31ec8f18b3c8277132442840bba436173c2e080ba81fb03f4091c52f006a486c2e884c90022214207ecd39006a0134297921b03d214d42be85710b0a03f410b81e7014a353c6a58cb1096202b46b280250e923f4c4eb86a904be2f7c1a58d1c81fb00d436a83410b0a0134297921b0a6a15ec2b88433095e0a4c69686970d4211dc04f8142814b00d42c2804d0a5e486c33781e90a6614d42be85711aaa353410b81e7197e12c405680251fa6275c354825f04e634a4052823c81771314024c7e30a32209a01acd39027609b419a8d4f006a094c12882391ad234743418f2b192500d609d80fd03fe00445b0844901fa01240038d5f017600d465840bb854a03c418e8d2c809303f402481231a59012669c826d04f203f402481e90af615c46b682ab05a611d405d846e85a7497cb8c4123854e35b207ec0fd04da048c1c182b583ce32c2091c57d0ae204ec13681230af611bc23a80fd052634b402482b50a6a081ca3c825d03660ba40f383330d2d079e20b8d38824704ec07e82931a5a09b419d8049056a17442bd85c10ae21914331847104220c9c35487f30a5e14d42939669104d03f6136804903d215ec2b881e7042e02b416980f301fa048c23a825f0c85079e136838303d234e4190925f04be079a190c57b0ae20c8423a433389361a3a193c763271509b613680ff05a707a429a857b0ae211c42378645052f021c1cb426d928e04ea130c29704c200146614261852e00146528539196d02ee2e985cf0a6a021c07b80bb0049079601183631a9d04ee2bd857102765b141d8413b83ca004409d41e58ae215ec23a866308e256e419385330a5e15fc10a85a504da3d743ce81e4827715c42bd84750cc614cc297879d2b7215fc09d8f5d03cb14bc49f898904c104ee2b8857b08e211d4adc852f04d2524c09d87631a7224fc0988a8d06a504ee2b8857b08ea524c23895b9064e174429785c1032a1fcc09d8d752baa14d4299830d05a504ee299866302761a740f242d385a6008a193c57b0ae20c9c00888490d9e198c04e8474864f4b2c022857b0ae20c9c23a84712d9a1aa4331852f0a661e742e885c10fe60792193c57b0ae25b14190c0fd08dd0c7615d8cd2862b0e246b68d39131235c439e8a6485e70a4c69642e9995a32a415f8ca0852732c41498d3885a733b46ba831d1a950ad628e85cf0af617042b884bf098211c42378645055509869418a39000e27a2127c657002102be1278e1504c202bc1498eb1062a3af2057c24f015e3772138c879002102be1278dbf062a3762053c401002202bc053887883ef2bdc29f8c70814f074c0fb86c3014e0ad20d0c6951bb5029e05780110cd21974053880f103202d420184011bca0b4c13882772cce04040d0874b0e823c3a0d0c1a11d850b4e1078dde814f004428186650cd218b40ec80110806204c053832105e60504169833f1db20ba40188b3318e25c7c5f942f3801605e2169c6690cca100c19080a70cba18a40ec8141067e0bdc1798229048a0b4a190c0a7109a043418d835685eb004410a83a304210a661fe9282815f0a64057881915aa1af400880450ee64e2415e40af8022140c20182990cd24b2c39586e7101e02d43f6875706e20d9c32a81dd008a035c05580af0ee607643ad80ff0802139cb5282f500620c3c1a087831ab63a5a17ac01111f236046bf811885334f84115c1d300e107de008881d06dd01c6008822119aa05dc236807d0fda07dc40e8761045601c431c87d32492032c14c854906d60ce417a82d3044609c217ac24500ce572a14cc1f7103a08ac110807d0fda01c4924817700221f4c25e84bb053203443b08ea307923f9c2a985750aee1a3c17a82d3179a0a442018e9885eb03eca6e42d395222ddc57f828116f50a6609e97e48523095c4d3422b844207dc409881d00fa1fb43bc81d9250608ac0188057100108ae5748c6f05ea2982038c011044207dc40e807d0fda11b40bb8cd505220a643c6807104560fd2038c221002233540bb846d00fa1fb40fb881d05220a640ec83111026016c03882d314c62bb46398b3528b2))) (q (ReplayFast.packedGroup 6 0x43c04182f905ee207c0eb81a901620af20e1c0111026038408786bf09a9027e0138011013e3f1443c4111940227bc530828114d5027e008811110f2029c372809e8223009c04181cf10261d843ac81110022161405384af096e0cbc02782710166066c08190930d89044605386e5065200442c2804d03de044417f82fd07ea0094111813f04e904460538011059e0a34afd8cb31f7e04440d481c30579073e01380a70106083c1978011009e4a0c1fe81cf04f200420e7c02701060cbc00880a7009e083c94183fd039e08c41de8083004e0cbc00880a7009e083ca05928284630c3c00d828c841f17e48c041cf81060bfc1274083814e009c008804f0ce65e3433586d5053201f61b08010809f18943b883310fda596436a827c804f0044013804f02ee032414e8d230d861fb405386650d16044c40991d9010617e438540718e8a1d2c763404f8802013c053936f0021013e013877103de004403882211cc60194056807d078a0f0c4dc8481009d01f603882590441013e31585db009e17e43cb407180e23fd41154071802201f413681a300e101f601386650fda1004b528113249208c41ff822b1fea0f147ef402783a601f40138071039e004413680a70bf214bc25d84a91a46176c1e2824e839f01c4008829700fa009c05385f9210a15cc00880710d8614bc385407d839e01f401380a703de0044201822b0d864f84149834726ee40bc37b840700960f1417f82872cc21bf4407844b016a1a0c137820f0f0a0b841194293828a38e40d841cf80fa009c0538011039e1fc425e84b70bf205dc36182a708060a4a153d6610df90a4e14381831c720d1c0d842878022068413b8286839f00440e7817705260a5e1e286c08527009c0e781770d860044691829d0e150a1e0088de505221e120e7c02727c2073c038426d8bb217342e985c707861bfa03ec81b0022009c40e80a70bea075c310807d0d8613643338193015a4732013c403004d01be1928e20804f088406480ad002201bc40d845d0bfa16fc71c8347004d01be11082eb07860f1406480ad00220194731806f008616fc0ec902f0bf20e3a133c6cb18dd01be00880651cc6032413385c30dba15640ee92831c720d1c0fa801113d61b6478b8bc100ae01ba133c3471c7200440328e630bb618745e08aaf00ae17e401342539006548a098c13f0ca504b60968130847b02643b5421d80aa1a3410e42398b3e0b4420c869d2cb9085602286630429085e88183b8841322ac5714201819e08020fac3571789079e52f81990d2605a20f2cc07000e2b5a0a3c4d52d7504ee1618e06801f07bc00780210411048e35f87d681fb3acc18b8eac81ab07a40f68220819b12d428140c58a063c3205dc08b067a0d5a052c33f06ad027e143801081170c4ca5a40499196135a01ac6c90d7a0882002c0350092022c002809f0b0a099c134960d128d027e01a852f2436034c002808b128d001601a804d0cde012417a80050a5e486c2e7857b0b8215c436a8fb32c72099cb0684770fc61464ba7408b806a0134024852f0a6a0cd40a44049806a013404f9583006a01247d9852f0562022a04fc049006a022c5708d2d0a5e486c0f484af0af615c423b925f2e55022e01a80490b0a022c29780d32435022e01a80490b0a004400287d90a5e02ea024c049006a0134297921b03d2173c29a85c1013e029411c808b04ea119404684c5015a0092045c035014a08e404f852f0cde14cc9d086a904e6022c18a40a5813e029402480050fb200d4026852f243619bc0f4853303fe1e7c062827508c6595c0f295d51a9236546c487490d523072062c5cf0a6a1704232808d01aa131204fc0a5009200143ec80350a5e486c33781e90b9e14cc2e08433095e03140ff87e30a961e7c1ba8275013e0794aea8d491b2236243a58c1c818b00d400287d90af615f411c82ab1f8a216434b40a5809200143ec852f006a486c0f485330af615f40088239018a0aac05240c5806a004436a80c504720134297921b0cde07a429985350ae2251c25880ad004a275c04686a904a503162be8011006a012400287d9009a14bc90d81e90b9e14cc29a857b0b8208e4045827508ca023401280ad098a02967e2885907e9022e01a86d51a9e15f42bf8049065e0ddc00286a90556347404586d913162f7a045c0a51a8d01262978035243615ec2b8825f04ba583423b84af00920ad400840498a5e00d490d857b0ae2097c12e84770a32146cba78005800a022c02480c503e9012601a852f2742012433785330c4a09b2062c0350a5e4e84024921b0cde07a42998293094a1e7419d81ff25d24f6c34e8314811700140248035009a14bc90d81e90b9e14d42bd857d0afe15c407e84770246079c00884a519f2035406689d70116344406280411a9d048e01a852f2436048c2bd857101fa11dc0f48535052e001401a866f0a6614bc3cf833b128d03f601a852f0a3a486a024c52f0a664dfa002c52f006a486c07e800504d21614026866f05ea174409d4005806a14bc90d8123006a013433780fd05ea14bc90d81e90ba2132402482671f660ca4002816b0a820fec4114005806a03f4297921b0ba21324024846504ce3ecc0a3804d0cde0bd460982171a86360c0028749197610cc6c542178a5e00d490d804d08ca19bc17a8c1301ea07a42e98535042e) (q (ReplayFast.packedGroup 6 0x58a023c04701de03cc78440ef835606840008f9b0a5203ba079c1a11e223b1c0eb80f31c0e1d7c09241d7834206ac077cec70ed216ac75282bb01de381a0d5c2d51d8d06860c28ec683173a340bfc75d02930b0478a403b800200ec9c48ea51d8e052412f816385723a320a4cec70e6e08bc1738881120e00ec101804500023c4407d8dbd01af188c04cc44908a210bc784403b9d8e08bc39b8e6d01920264788864f00762454016804781f636f201dc0991e22088406480ad1d8e000401d80d701de36f40238e070b5604de784812587b23c5204ccec701de026470340ef9d8e08bc0008737024a0b9c4408871026e39b406481e101de3c246de83e91e221aa4bc84137824a3b1c39b822f05ce220448380f501f236f478681852bd63c42092c001024a065411080450ee50496763863f1e2a05fc08ec63f01e203e42c180c8819b2d740038a8a8003000406480010d72148c763822101e2381c0f680998eba02261618f14805f03ec064400182d60054017811d1d8e0004066402f802a148c786816b091a1cdc04c8dbd024a02242c28f092aaa00bc22786430f2a033478886290c8e05b412194411d1a0e7c1cd8228824b02646de801502d612341178ec7026e02fc066816d000204947849441027b061478841258a4607a406880cb027a12e442588b1024a052209ecb2d0d524fcc7c795f302663f62092c16b22d222c441187d1024904de04c85231ada35bc0ca9555132208b4952804d0ed22cb4b7285f902c5026600a816b026e02640664137807e148c07d81aa823b00540f4852302d6034c37587c703fe264c09b818b1e224e842fc90fd019a047488683b3027a50441b6418b802a04dc76380d3032a1bac291816b0d221da40c58e07057e329c746418b80b202cc07680cd0efa25e209bcec701a6379c00885231e1a36f49528029026e062c788876908a64f04746821d06925db477f418b8eba5b9c0c141378476095474696e71e2100060b685231e1a123439b813701a61d546f3822f013236f40c28f1108a6000441d883f1086220c001800705cd06163ae825f03073c540bfc2c11d1904de0b68523091a1b5411e80891e1255546de822f28820832066c1df017f100477f408384f60b5c74886571d8d010e0eb8f16803b19943128043044a05dc691829d0d861fb434584e1017e033409b808323b21e5c3b287610eb203841af801d0eda0ed402583e70a0a3f640a1817f1f1d020e02187ed017e04dc041840121ed04de31280430cae05da070c76504fe130205fc625008605dc36186650fda1384345829d1a461d9405f8449076a33ec0c1862500861fb40bb86c30d161d943b080bf08920ed409b831e817f189402181770d861fb434587650cca138414e8d23017e0ed467d80e10307153438540e1817e010c31281770d861fb434587611bca03840d0813704ee0a440a6ca89000e2d6209bc625008605dc0bc818326ed038619c818a817f02fc066c625008605dc36187ed0d161d9433284e1053a348c2a7854d19f61c2a05fc625008605dc36180bf01364ddc4dc40bf8c4a010c0bb86c30fda1a2c33284e10dda4a92055c0ad015633542368fde80871fb402186250cca4f84281834d0d160a3c0668cd508da12ec25e86bf026a3c7c05f822b104d02fe085862503ba076c7ed957f06720f6c0ea8e9910425b5c07d9511290a0102021c7ed0c4a4f8466a846d017e010c33284e12492476409b86650fda02fc27086250456038209bc1370c721022070c4450c7218d40b587ed0cca4764411854906ca163403380e0817f1fb4332863b0d7e1b9438f854d0f2d010e9f087610c4a010c10f833904560532021c7ed0cca138425e84ad0c4a4f842368cd500860d643b78f1f0bb6042c012822b017e0ce40c28c8e817f1fb49f086251d32199427084ad08da12f466a83590ede176c78f876102d6044c3ac811510463b6c0f58d1307be50f41148c1f1a0209145a4890b150e36a405f41eb82161d6402196d701520af20a6c1eb2f6609140a6420d842a1b5478392cb1e220114106822f01fe3c2c07880fb1c0a0c7c6dd802f06aa4eccac840a5863602920f6c5ab0ed106ce0f684e3084e110c0d941498b424cb4126414182820b940a44261805a2bca12cc577247508ce145947b0ac63fca118c6650301006e00d86bb050a15540d285da832700440c9807883031b0c26c417b8be6167430487ed259a05dc25d878082bb2b1c60d8b25279e2ec2092c15d02f60604092815908124e240ec92eb064508b631f8494841f173c8e741d79d960a846f541cf8f121e3c1ac41cb8d923eb2054c0a901ca00920e1c345043d042625e84bb210a15d486640e18ec21d64a6383f4809f4a0c02b8f2911de3e0402780e111ee29da070d2831e5223bc7c080571e4a29f2027c9d91e4a2782002c027014e0014008804f021212f4b75928309761004a0540058022009c04f83610162020c3f88011004e042404f826d014e1ba43f4805f009e19a40f7820505fe0d640708005041e4a0c0e182610395070e00886bb19e1001625484af1f7e3a5c002922481c3004408480a70ae616046849283193612bc42586a1297902c60088657013f00442008878810710040088027039e16140418329014e07bc04f82fb045a029c0e784b70022009c7e28cb301c20bcc7d4809f0386) (ReplayFast.packedGroup 6 0x4b34245800f01e203ec2368ea11d4606b408c803902721cc2023c3d103bd008611087e90fda014401483ff007605dc2368053015603447ef8021007210243a980470d62536409f82230cfa1a0433f826f1a02084c1d381a900aa050c0bd81de80ab05dc1a283bf247a02d407880550fc23a9c1628e0880ab0b8c75f40478fda034401087e9007210243a984bb0dd2423c0238fd92afe021c23881fd068a168c412805507e64dcc1d68cc7035101560438fd906ea098c1cc878b04260f94a00403987fe042c01c404787fe0f340998039820e0d12010c021295252bc01c81752af60e9c0a140298052011c05a80518dea0882023c05103b600ec304804702ee088423680d10fda1fa47ef91e905ae0152028c73700a10156728806f2ea9014e0bb84b50441014611580291049011e11581968053203c3e2880b043e00ec2fe8177044202ac23686e90df60d9401480470fda065c06884bb0c1a3f7c10f8051035205042148319077e0c2cac5880880a3041c0858318808f087c0bb803b04421f1405580d100521ba437d84bb08da18347ef84b51016011c1ef9511078e0cac0d28305073a0d6c33e8ea302620ebc1e681e6808f088436896d72bca1fb418c81f50106056a014c177044200ec236860d0f8a3f7c25a880b043e067c02383e323ee203401487ed039a03447ed80a917b20c64ac58216808f0884ba081d5039a00a43f683ab053d00ee25280d302a900e60f781c2806b2b1c003832c805f031c52f402986d2008c29f8bae8007227c78040018006381c7638089005e00a47468ec7000200d40ca9667100e3bfa01ac0031c0e2424363402f9d8e39b411080c90b5600bc78882490006381c07d80ff1b7a3c340298260805f00a47468221019216ac06780d30002457cb3380351cda3b1c06a80031c0e09946de8053048e03fc786891d2da23c243308fb92f220d947dd944d0872098c4df402d8cbe044a014c0031c0e0afc763400381f23c340788de700523c2424b80f5098602fc0ca80b301923b1c06a80030e8601c416b82db05ba3c547888b5b279a00e433e81cb0cc6080401740039e1a3c2424b8dbd089e00046148c0508e6001c16a82d9138e000c0e38e8c805303d4078819501923b1c0008d6f005a00a478a82c11d1a271c77f81c92776141421d911f0af20172014c0f1019219bc0268029032a02cc06a80010c7e4f34008803901ce3e6422a8729104900e60008038805b03c4064800112f200b478a8039add23bfa016c0f1032a03247cd8991132625e4763870f05823a349dd81c9028e01ca014c0f1032a03d46de80c91d8e00046b68d6f03aa187c016802912f24eec7468149016603b4398806104a500a66f38f0d1e12130c227849700522b22016c61f03aa03d407881951d8e000401684710a1a10f49dd8f67030500b60788195016603247868ec701aa0004026866f005a1d0c0388f151e2219f431f86c9279a3d9c7d6802f81ce1152016c1dd0002297a014c007017e2fea000c02d000200a40178d2705dd00b601c8f09005a36f43b38f110ebe3b1c78a83d901f2381a000c0391e1200b46de802900c6381c00087671e221d7c0928ec6800300b4014806302063b1c7868e0700d200e46de802f00020044023875d1e2a243c266803b0199011e6de8f091e1a113c788847304aa0532000c02d0052018c08180010ea100e60238029005e00e402a82ee807300b40238ec7007200a4000805100c601a40338e0701ae36f47888ec704aa35bc786805d1cda08840f6826080bb3e6c90d82591fa1015607f8038808f00a40178d271d8e1d7478a802900c604ea01dc251048e3ba4736874d054a0b1c7524039805a00a4017803b00723c44b738102807700042948f9b019100e63488029005e00e470393c10ed100e601680d9020500b6080802d005201740178d270ed100b6014805d005e328a014ce8d005236f404c8ec6805300a411d8ec6805300040148039089200b47848f9b00763c442298f0d01fe032201dc0011f365e44064402d8e6e0a542278f110ece3c32014c02d005239b46f393891d4a0ae4763403980aa00bc39b807b1082228c01c8f11052a08dc121821d1e1239b4325804d1f663c5c19b8d112d6500e60bf8ec6805f00041178ec7007639b406480471e221a94354876724123c34784865b007200bc6de844f01e2381c029959103f620ec45a84150a6e03bc131818a81df0c4477493c7251a1b8a017c03b005d011e01d80c901f61a440238e070076032411080ad1d8e00046de80ef03da16ac2948f1507b23c24904862b137103be0238e0700a600ec7368ec7045e098478680d785861d7c78a4047807603c4064403b9d8e00ec0ca804703423c4406b825b1d1a0afc1608e070c7e3c5206bc0d71b7a011c01d81951d8e00043488275023a381c08185291f3608b409b40d7808e00ec0ca8ec704ba09ac74682bf1c0e18fc07b8768808f3b1c0238dbd04ba3a3404cc2bf01ea381a023c20304023b1c11780010e6e011c1738881120e035c09e40478076379c014820304020044763822f0002011c774826904b63c447468099057e0874703834905823bfc7e18f14808f07fc1ab8203045e1cdc1c681851e2202640b0403b9d8e08bc39b804703fe0a9401d83571d4a03ec6de80ef1dd20e3407f81851e1a26bc78840ef84b6)))) (q (q (ReplayFast.packedGroup 6 0x440028d5112124f840569389137218ac36780fb01fe03c400886bb09ce006c0ee8029079e26e431d863303d2074c2aa81d90006203c40c844b21fa02d42008557260e063c02788f918e22ba45998a5d17b9000e00d802903d2074c008855508025a7c012800307d6204c2c5858700d6097c39c81dd18da2bbc63a8281166d000e200801b03ba207c3b4825f00060b22002c0430052001401d401b83ba10040e98031003a008400d401d803a006e06480ff0022019411081d3006202b401483ff03b20044201802721ee538c19e85bf097e4ee400d957e803b074c0188011045600741188038803b004420180270176007405240398806009c19f4031880200a4026880f00722f040fa81d9002200c4b058027045643dca718aaf007e000436c8bc6807f015c1ab8011014e1b0c0c0803f08461bf4a34858f270e045448f8277248a2bea01cc03900510136014804d007307640088403004e43dca7180390636022c06481450a9e45ac2e5404d83b206ba01fd581030100ee20083c6806f2ba43d88c70805f00241d1800b00520f1c1028013062207a400883d507965a7c0d38379027e18f401b8179005e013413a806300d2108401d92a5007d00ee01d8c5c809b0044004802900160f2c0d383c702f243dc00983d50c7a00dca718311103e1d9c262803f80b603046ef403780120044014800b0796069c1e38179005e08140f4837929c6004c40f8b5708861faa009c00b001207a401480110f96203c02f83a3040e08141e7840110320f1c87b94e3260e5a7c2e985cd06f200dc01f87990e161fcc017863301c61edc009403f834e18f201bc00900be08140f48029001610049838379034e17342e9880f10321f2c05a969f29c643dc1e383a3079e081c00887990e1618f43f990fd0c66015c3db801311f200be01f8f14802706cc22184eb0566172402c846104e9002e00480290016017c1028207065e1f2c198800500a9002e0e9800b002600bc0048d090052204c0028195078a0f0c1888011056a065435d85db0bf2016c36f80be805f076400480290016204c17b8af518de14fc3654013801600440048329000a0654197802905ee0bfc0f480730b0a0134337921b08622cb436485b3005d002e0148005032a0f14008800906520ad419782f705fe07a440f860d006e1b242d9863d0e16002c00985f900e616143378052802700140ca8011006e207c31e800b00260ad430686c900520f14385800905ee16cc19482ff0bfe0174030821104e6040413a406189da0cc4194832f00520bdc00882070cc619bc3d585e92f7e02842c7823f03a62ddc5b5861b11de3e045488c3916aa3cd4580405d800a0654008863d00161aec31f800900520bdc2d986c906620ca419782ff03d2019c02e837309ca081c2ba85e880bb07a4008820b09de00bc1084037880200a40028195078a207c404858b0aee004400483292d960cc419782fd03d211ac2c2804d0cde0d94141802500c2133c8498037011a017400880011b8621146cb40618052002417e8005080206541e2881f101215dc197833108d601340f4866f06ca0a0c01280110b0a162c19496cb086257cc04681d300ba370c6cb816f02210176008806f1d7d00fe0088ec9054237a201dc05d01690026004803f00764a0c00886d51b9a56ec1fe807d00f100ee008800900c200fc94186d500e2004405f84030f3600ea038c66b0ce6002c201879b0022064c0574061836200fe030800900221b5401480a70cd609f42fc85590f0e0ecc20080e1078d00260148011001210040028361078d002602f8029002206542018071034e3d6c40c81711eb61aac01f80090b8e1f2c359819507820f0c2e682b50e0a554ca3e870b0c665f62038c19500521f2c00886d500e20f4c1e5807b2b7601ca03dc5fb03361c12039c01125063df403c407180521f2c00886d508020f2c2ab8f490bf64a0cadd807880df0a84000406780021bbc6f140438802010a014c0110052019c200832280cf004437c802900c31004028405d80221b6405f4055802243f43f992831b4601e2029c02f0861014600880bf19020a846ef40438646004201dd6cb008603f418b82a11bad00a600880290622100c200800500724b2c339800b0dee21e201cc08b003a0c6a014c029007201443ac80b11fea00ea028c0110cd2060404f80110cd20604087803b81e20af201cc22b000a100c01480a700221b0c7fa86f7007217e425984b726ce0a9c6f2803b003a02ec345403ba5060cfc0fa935d0e96503201cc0110dee02dc7fa8d23053a158c36180050bb600e43c3842b024500e62018011102608cc0524029814e00442fe87e9007200a47fa86f70ac60a746918ff28073074c12787e90fda00142008403014e17f437d801110f21b3c1a08d5b014e07642569509019616a2017c375293d00a6115800e8043100c00283a4801f088437d8051005200ec3f687e9004205dc25a84bb01a2032c01c802f211e11cc04d8087001e0092017c03b0052014411086fb0fda1fa40bb8053004217f4017403987fe14d401c8118805f032c06884bb096a0ffc07880fb08da3a8408c8039005e07340e28055018e0abc003831f159d015625a8109001e2f62017c1a9005e10a4b038f992b19014e0bb8221097612d401087e90fda1bec028802907fe00ec30881db101a) (q (ReplayFast.packedGroup 6 0x42c8886117a249fc4778a5f2dea308c001843b28a2332451e80d9041e14f2000c003007201345928ac702e60824000801b0a22010c52f8017006e00bc2f2861917a223bc01f96f5184500be001802f158d005e00180010036144400b8208807f144421d80210f6610e2010c59f01264792000c003041200e40268b25158e000451e81db006e17942cb861510c22f44010801910a2004452c81888043000c0008a3d03b600dc2cb8039158e179430a88ef1f020134592886117a206440b98c232ce606fc61080d9012e59ac0c481172dea44d42d68a5e8003000c01c804d164a2b1c0008c2328a24bec01b886b128600840c4917310562fc2010c003009a2c9401c8ac70002308ca28803725f621ac4a18863118611240b98021102e1f2c52f814b250200c42d785b72336061c69b87930d69008600180370a2a40542f9859d009a2c946118039158e0644303817310a220842f882df0f76570c60691b302d62ec4387856500625de4094882d2ab211ec10c93a509ce0f5c1ac80f100123ed401040018006166c01c804d164a2b1c00085dd0be617ec01b892510c206240088bd08003000c01c804d164a2b1c0009451006d00060018ac7009a2c9401c860b02e614542ce8811101a21440f881890fa2052c35b80c5007e175c46a8000807f052c2ce852f0c1653842ed81a506f20e5c9a684908073000c0268b25158e05cc01c801b009e01444088a5f09fa00c40ed8a3d007e0824406885103e206243e8814a807f000c0ed8a3d158e4bec0428863089e00fa028c003009e00e400d804d164a2b1c0b98c2300a200c40b581db14be28f4b7a928111a61ee43e1818902960824042844f071501460018c23009e184456382df176220cc0018039003613f452f804f009a2c94276881710a21eec56385ef0322181c0b9814f25f65abc81890f91e7e218c7c0820917a21594b55859d0be620b40c4847b091e086409493a505962dd41ac404f800600e400d84ed006e13ec2cb85010062297c020c003158e013459281912d0223bc7c0804101b206fa020c00308fe581ca5d870f226a308a01ec0031ac62b1a01cc00309da01345928ac702e610ec0218a5f007a00dc2f284ff00623d4428280d9120a28f401c85a701361df4acf88ef11e211c433e82091f021a6420786610b223cd444686ad1c622f4201ec003158e13b400b8209009a2c940ed967d1479005e00185a3009a2c940218a5f0876510c56381730a5e17cc0ed8a3d007a01445e88f3510d6013c4a192a11846203442881f103121f440a588310d6e005c8538041100e0dccb4f8ce5107a05f40e840418006076c2f9852f0b46510c3058f4f2472039c07880f525ca175c24283bb223e12446728fab06ea0cdc0208eba802f1f4440288032d3e005a028c00308721e8c3d9908b184500f601e9544809f000c0ed8a3d1762047c97d979d10ca21ac61090ad12862034611908b25421e8c2af8bd12276111c14d404d800601160ea83d08087000c5638043006e205c428804d03b628f4bce8045176101360018043006e2044611881710a21eec0b580310c0e2b1c104807f1065011600188111846205c42887bb158e0644a2181730be65d9cb1e8bd1072a03aa021c003158e06440dc834f0876182c0b980432bb607e439286030b86173c2ea803101b2202c4288905147a169c29e809b0efa2f4423886a31e6a0d94431927b1012119c3b0945904120f940ac87fd0565010e0018c2300062b1cb398c2103220d3c21d8173228e45bc51e81890b4e392404d877d08e2002434e83b7081e010c6d38bd124f6224c0ab8927041245a41c04043800605cc3bc81cf08f2082201fc699071500ee001822715b900e60018173059a3ca472380310412567c00d40378006294a018c00303c900be001800702e606447928f8111de391c166914724f6006c6038a3d2b3e0822014c003000e076c4f7852102d6297c188836303aa00a453e83ab25fe3b947718007101a201c7a18af51dd616c439d94ce8053000c0ed842b0622001c4f7816b0bea257c0ea8a7d029e203430f910b15ea0624811951107be0824338814b2a49005600a86b8801f000caad8709018619040074025804a0074001850e804b007400183068043032432e8241020208d200ec01b003a07540038ae90bc6165cb878003000e0b6400482dd14be0b5400d801d03aa2ba42cb87d902e654bc47888fb0d32438c01281890e0e1f7cb01966f024e2b5c368877906fa13ec100842f00522aec01096f706d227bc0ff88852f7e2b8a014c16707c61ecc7d28efd01f20d72012c00305b2002416e8a5f05aa001c0b987d107c2344c0e6843f13de5b7455d91030606039415482010049009e77e88070e2a3c3a00ec007003a2bd44068ae8803b001c00e8af480430dfc04a401d8036000c4058a5f25ea391a00dc0030331004e249808105ba157c2d7970e8023000ca8f88268017000c477800b14be14a40038ae902e654bc794861710a208242f0823915ad002e0038ae900064d5456b861b1e52185c27c82090bba078c56e4009800605a2002c8250007100400e81dd0052006c001800b29c60f1c87b8013001207a40ec801103a6001436886691f8a1b0c29182f10982161408883cf005e1ee413380210b325802010c1dd006e1c8200ec0a7000b0144001c01b008a) (ReplayFast.packedGroup 6 0xc002803b0a2e1684000800702e610ec3be809b069e4adc01083b70012086c8bc8aba804f07040df85612a6500563fd87f90abe4b5a002c0030002001c2658005002a00dc0168a5f0056009a016c0df09f21c549ac81c112b6577c2b585b909a100ae0018001000e005401b800501be202c42885e300561c3c01681892a222aecad18f8111de4e7c017801a805b439c6d7819d0f7a2dcc431402b800a037c00a8037005a178c015801b005e23bc7c081c128b6256a017c0030002001c00a8037000a0c2401881731e5200cca97402d919e231c43588ef036d00ae27a97d6802b18840008007000a132c00a802796ae2bdc03a85bb005d005600180150002001c00280df0372132c0b98811101a1ffc4038a5f10a20b74279803103b600a44f78023029e107c5dd8bb703120e1c01a969f087e2aec004813f00810056001881114be000c0008007000a0b740ed89ef029e107c5dd8189070e544455d40058006132c0008007000a2d5c38a8a5f1022000c2658001000e00145ab871514be00544058af4803b0b0c1fb4015800600040038a7d000a132c5ab801d006e009438a8a5f002a00c4278802707c63bf2013c0370002001c55d96f7039a27ba00ec0030002001c002871514be29f42658b570a520092002c0030002001c53e802b000a00740138a5e803b007401b851d0062000497a82cc804f14a400e4005800600ac0168a5f000a00dc27c8026805b00040038a7d005600e401b801d002a00c42788efd100e3c3a00ac003006e183c000800702e6202c01e8851002a14bc2fc859f0832423c7f3959f0ef204544f7962f06a223c455d9035049641a40c481a31a261f4489c82ad026a0434016841c802b000c10480371e5223ec87180012c2e005201cc0030002001c53e802b003a112401b84cb12ba05cc0fb8903006200f401c91d32b864ebcbba87a70f4a1ea457a87b90f82062455d86f50472444c0d1891b07ba08243bc931b184e0da4983892308f21cd40978f7d1cf2497201ec0030002001c0b985e30bbe2bd411c8208807325048419053000200dc00381f7120600c401c82ed0c2d00e60018037000205ccacf82090b22002a019c2092b3e0bb200ec0370002006c00e84f50b2e07dc15b93930c3500ae0518000802f00ac4088af68003000c00080451649000600180010076037c00b84ed158e00cc38a8a5f0a5614a42918037003600c42f285972b9e0592019c003000200ec06f8ac7002e13b401980370a56148452f8031118a20ca019c1910bca4d640dd85610ad64aa430a40178006000401d8ac7002e308c5b7803907a200cc592403980061fbc0018001002e2dbc611803b158e00ce0c8802f81be01d44ad88550b6e219c2b48048802f005c4068003002e00dc1e88b2500662f44405802f14bd00ce001800100760f4459280df006e005c563880b14be13e438a8033120a082400c8a3c8067164479491bd11de15ac8eb4017800600cc42880171846076c0018ac7006e0f446324017800600cc0b6801706922144000803b158e076c01b83d1164a064406f8039006200f40c490e710c63e0480a889d206a23bc7948104807b000c30680170066057c428800100762b1c0b9910f2a222ec448882090a5e1684acf8253003613d470140398006000401d80df06022db4873870f2a220622019c003002e2144000803b158e28f40198039007a204452f81d5164a064406f87f7118a218c4338031202a232c49082891762006c04e8041186619e40c4404181a607fc3248103277605da01ec00300662144000803b18461eec03a87ee8067000c0194039800628f400b80390062000c0b58a5f00122144000803b158e075459281910fee218c432886b202a23044a1892108b242a45d8801b184600f4b4e8208807b000cabd877b18a6062201cc003147a2144000803b158e075459287f7118a21ac52f8943102258cc61140178006005c01c87ef000621445e88039147a000401d8ac70322037c3fb979d10c621945d89015112200f401888c52d5e023caac8a5f0412006c40887b518463004004403d80062b1c51e800100761fdc433887d11962f44428979d1762037c01c860902e605ac2fa8a5f0512063400d8009013a00f429783db179e1dec84780b90d4206243c6840a807b000c5638a3d2cfa082201cc003008d00ce000803b158e00dc1e888bf1649005e0018bd1000200ec563817303b6073401b8b2501be3cd4180803126460824acf96b50035000600180171066000c00b851500022b1c0268b250322053c97d812110c6219480a8699215a5d941c58bef017a103c036850d00364b1c01885f52119005e0018039006e000493f88f10d3223bc7c0804d164a2b1c2c8886117a226644ce80170a2e010c020801b006248a42ad8411024204ac08d8bb1147a0e6c01e888501b603747cd88291dde225c1c94017800600dc01c804d164a2b1c000859110c22f4452f80170036514451e927f11e24054027818900a200cc6d9815311de3e0487380dd01b606442f5939511e623044cc899d00a604ac4148839112e0e4c02a8031082201dc2c940558a163b92029c003158e00dc02681bd164901462f58537025a41fa027c003158e01345928039000200dc52f9451147a49fc47796f5184616444308bd1221e057200bc003006e00e40268b25158e))) (q (ReplayFast.packedGroup 5 0x11fc29793e28033000c0008007002229f4007800b14be0b7447d90e3000a00ec000800701d2073488189ef002b41d455d4011800600040058a5f05ba00dc00883f68027000c000800702e60b347238f292a5e00c4019801a8023001401d88a5115a3e0484182cd1c8e009c018958f0035003e001800b14be00dc0008007031200440078a7d00060674000800705ba004c20f953b2efa2bdc4f785df1576006410440118006002c413400f8006002c52f80370006001401d8001000e05cc009903b15ee22b40129083059a3ca401882090a0a423c3948727039d002e0008007002229f4002803b01d2000c01b800b0412177c0008007002229f439b8005007625844ae801503ee3ca447788f111e623ec82988c31182438c00781890346440c55d904b21961ea48bc85b70f7e1f0457a87fb0a121c3c38c8031222a006c208869b09f612743bc86d10ca23d2447285c32c6e0a8a007cf2911f6438c47988c111de414c00080070b221cdc002803b12c22574bba91670e1e1c5c38c85690f4a4454943801b0062104434d82a309f6115c32588e504ae4462005c0030002001c0088a7d000a00ec074801503ee145c01b86010016006c2cb801d086a003c47788f320a6007c0c497750e1e387c7ea82bc803f001401d80e90002001c0e6910313de2aec82587a902a215ba007c0030b2e001401d8001000e05cca97939b15ea00c400f800e803b000c2cb8001000e001401d80e9219a13a4018870f0bc24e6c27d88ef25aa414c3d497751576440c0c4400b800600040038005007603a400a81f70a2e14bc01b817308760734a6194430b3e0084176870f08361e8ca52800a802b180c0124011800600dc0008015003a0824015880b10a2178c016801b0b2e185c47788fb1f02438c008402d8006202c4288001000e001401d81730876180c01f859f01b22aec72181f322f20022015c003003a082401b8001000e2bdc0008c6b000e00b4017859705da00ac00d402d8006001401d8001000e05cc2f185e1005900be0008617005e23ba00ec0370002001c79488ef003a2bdc017c56718ed007601b8f2911f6438c4778f81002a00044058011803a004200ac0030002001c01b80050076005457b802f0c0603644058851002207cc7c088ef1e5254bc104802b05d900be0008007006e005457b8003006e006c2cb880b10a254bc4778f810022036401740118006001401d8001000e439cad1818900222aea017c0050076145c00d87252c2a00c427d8f0e802b000c0008007000a00ec0b9904d18d644d410488ef002a2504b2089ef0056006c2cb939b2a5e00b60188af50e12007c0da81888057) (q (ReplayFast.packedGroup 4 0x36407a870f1a1658c481c86d110ce1a44ab3400980060004003800f13de002c0ea8a7d14be00c4008800907225c1c0098af68023000c018800d0002001c002803b0016075453e851514be0b7400789ef0c1605cc04e90390d4e004438787131e9e48e457b80d90b86173c2ea85d7090a2034b188fab06ca3e040788195101222947ea83df00290046001800b0002001c0ea8a7d14be003c4f780110027203437088508023000c006800b000a00ec04e90390d22000400381d514fa297c16e800f13de2bdc7a59707226a0e3448b80f100461d3c36886db0f9100360018001000e002c0ea8a7d14be0b740068af70e265bca006c0030002001c52f82dd000a00ec00581d514fa0044004801b001e27bc0a7851502e62034428841f176e06243e8801309fa00c42fa847f0052034c0a58023244a13040068091009604e41bd80d9157658c480790748027000c0008007000a00ec00581d514fa003c4f7814f14be203416e841f03121f4400d859b0a2a350476683df157641d41c388a72a5a5394461818f0b725dbc00188510036000452f82dd001600c42f686d71daa51fc7698451093900460008007001e27bc00d859b029e0e445a894e4801f076c005c003006e001401d8001000e002c52f800f002229f400c82cd1e52004c018820915ea) (ReplayFast.packedGroup 1 0x2001c0058017000600040038a5f05ba003c4f7800b000a00ec0ea8a7d001a00247a8850501e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40116 : (runProg 6 (evenMask 217) (s40116,get4 s40116 0) p40116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h60 h64 h72 h78 h80 h87 h88 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3241 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,(R (R Z4934 u60 60) u124 124),Z921,Z921⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5757,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7137 u30 30) u31 31) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3547,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1077,(R Z5072 u78 78),Z1077,Z1077⟩,⟨(R u109 Z1924 109),Z5960,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),(R (R Z7504 u31 31) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3773,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1290,Z5206,Z1290,Z1290⟩,⟨Z2066,Z6310,Z2066,Z2066⟩,⟨Z2780,(R (R (R Z7773 u30 30) u31 31) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u80 Z597 80),Z4430,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1415,(R (R Z5440 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u107 Z2235 107),(R Z6620 u31 31),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2964⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R Z3312 u124 124) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,(R (R Z4988 u60 60) u124 124),Z971,Z971⟩,⟨Z1772,(R (R Z5786 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z191,Z3596,Z191,Z191⟩,⟨Z1111,(R Z5098 u78 78),Z1111,Z1111⟩,⟨Z1967,Z6030,Z1967,Z1967⟩,⟨Z2664,(R (R Z7599 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z472,Z3843,Z472,Z472⟩,⟨Z1322,Z5264,Z1322,Z1322⟩,⟨(R u72 Z2090 72),(R Z6370 u31 31),(R u72 Z2090 72),(R u72 Z2090 72)⟩,Z2818⟩,⟨⟨(R u109 Z659 109),Z4584,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1447,(R (R Z5503 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u107 Z2272 107),Z6789,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z5020,Z998,Z998⟩,⟨(R u107 Z1827 107),Z5819,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R Z7399 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,Z3654,Z267,Z267⟩,⟨(R u23 Z1155 23),(R Z5146 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1991,Z6092,Z1991,Z1991⟩,⟨(R u113 Z2713 113),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3885,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1356 u94 94),(R (R Z5324 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2192,(R Z6470 u88 88),Z2192,Z2192⟩,Z2847⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z4700 u60 60) u124 124),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1506,(R (R Z5644 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u109 Z2314 109),Z6907,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1023,(R (R Z5048 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1869,(R (R Z5851 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z7449,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3719,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1214,(R Z5179 u78 78),Z1214,Z1214⟩,⟨Z2041,Z6160,Z2041,Z2041⟩,⟨Z2757,(R (R Z7703 u30 30) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1392,(R (R Z5379 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u43 Z2214 43),(R (R Z6576 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4909 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1614,(R (R Z5705 u60 60) u124 124),Z1614,Z1614⟩,⟨(R u45 Z2331 45),(R (R Z7002 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z4950,Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5766,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7142 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z175,Z3561,Z175,Z175⟩,⟨(R Z1091 u87 87),(R Z5079 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1936 109),Z5980,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2614 113),Z7526,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1301,Z5218,Z1301,Z1301⟩,⟨Z2078,(R Z6318 u31 31),Z2078,Z2078⟩,⟨Z2784,(R (R Z7778 u30 30) u94 94),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4502 u60 60) u124 124),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1421,(R (R Z5451 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u107 Z2239 107),Z6666,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2978⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z984 u87 87),Z5000,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1777,Z5792,Z1777,Z1777⟩,⟨(R u113 Z2506 113),(R Z7236 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1131,(R Z5117 u78 78),Z1131,Z1131⟩,⟨Z1975,Z6046,Z1975,Z1975⟩,⟨Z2673,(R (R Z7603 u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨Z476,Z3868,Z476,Z476⟩,⟨Z1335,(R (R Z5289 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u72 Z2094 72),Z6386,(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2830⟩,⟨⟨(R Z665 u78 78),Z4624,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1461 u124 124),(R (R Z5595 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2294 u124 124),(R Z6819 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3415,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R (R Z5026 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1837,(R (R Z5829 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z7406,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3682,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u23 Z1167 23),(R Z5157 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1995,Z6112,Z1995,Z1995⟩,⟨(R u113 Z2720 113),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4111 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨Z2197,(R Z6486 u88 88),Z2197,Z2197⟩,Z2856⟩,⟨⟨(R u80 Z758 80),(R (R Z4712 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1514 u94 94),(R (R Z5651 u60 60) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z6937 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z5053,Z1030,Z1030⟩,⟨Z1878,(R (R Z5860 u60 60) u124 124),Z1878,Z1878⟩,⟨(R u113 Z2555 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z335 72),Z3739,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1254,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1254,Z1254⟩,⟨Z2047,Z6194,Z2047,Z2047⟩,⟨Z2768,(R (R Z7737 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4243 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1397,Z5391,Z1397,Z1397⟩,⟨(R u43 Z2222 43),(R (R Z6582 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4915 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1621,(R (R Z5722 u60 60) u124 124),Z1621,Z1621⟩,⟨(R u45 Z2335 45),(R (R Z7006 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3298 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,Z4962,Z932,Z932⟩,⟨Z1742,Z5772,Z1742,Z1742⟩,⟨Z2435,(R Z7203 u88 88),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z179 72),Z3575,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1096,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1096,Z1096⟩,⟨Z1950,Z5992,Z1950,Z1950⟩,⟨Z2628,(R (R (R Z7569 u30 30) u88 88) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z449 65),Z3813,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,Z5239,Z1307,Z1307⟩,⟨(R u72 Z2082 72),Z6334,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2795,(R (R Z7787 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4541 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1430,Z5481,Z1430,Z1430⟩,⟨(R u43 Z2243 43),Z6682,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2990⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,Z5011,Z990,Z990⟩,⟨Z1781,(R (R Z5799 u60 60) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2510 113),(R (R (R Z7257 u30 30) u31 31) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3620,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1144 u88 88),(R Z5125 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1982,(R (R Z6066 u30 30) u94 94),Z1982,Z1982⟩,⟨(R Z2679 u124 124),(R Z7641 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z483,Z3876,Z483,Z483⟩,⟨Z1342,Z5302,Z1342,Z1342⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6420 u31 31),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2837 u87 87)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4664 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1466,(R (R Z5614 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u45 Z2301 45),(R (R Z6839 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨Z88,Z3434,Z88,Z88⟩,⟨Z1006,Z5034,Z1006,Z1006⟩,⟨Z1853,Z5839,Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3694,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R u23 Z1174 23) u31 31),(R (R (R Z5162 u60 60) u78 78) u124 124),(R (R u23 Z1174 23) u31 31),(R (R u23 Z1174 23) u31 31)⟩,⟨Z2018,Z6132,Z2018,Z2018⟩,⟨Z2734,(R (R Z7664 u31 31) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z522 43),(R Z4126 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1383 u31 31),Z5358,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2202,(R (R Z6536 u30 30) u94 94),Z2202,Z2202⟩,(R Z2864 u64 64)⟩,⟨⟨(R u80 Z810 80),(R (R Z4726 u60 60) u124 124),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1518,(R (R Z5669 u60 60) u124 124),Z1518,Z1518⟩,⟨(R u109 Z2323 109),(R Z6972 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z150,Z3491,Z150,Z150⟩,⟨(R Z1037 u88 88),(R Z5057 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1885,(R (R Z5867 u60 60) u124 124),Z1885,Z1885⟩,⟨Z2574,(R (R Z7459 u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3759,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1275,(R Z5188 u78 78),Z1275,Z1275⟩,⟨Z2051,(R Z6202 u31 31),Z2051,Z2051⟩,⟨Z2772,Z7754,Z2772,Z2772⟩⟩,⟨⟨(R Z586 u16 16),Z4274,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1407,Z5399,Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R (R Z6590 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2928 113)⟩,⟨⟨Z883,(R Z4919 u78 78),Z883,Z883⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),Z5743,(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u45 Z2339 45),(R (R Z7073 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3305 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z941 23),Z4982,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1768,Z5779,Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7218 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z184 72),Z3586,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1102,(R Z5091 u78 78),Z1102,Z1102⟩,⟨Z1959,(R Z6000 u31 31),Z1959,Z1959⟩,⟨(R Z2653 u60 60),(R (R Z7588 u30 30) u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z462,Z3829,Z462,Z462⟩,⟨Z1315,(R (R Z5244 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2086,(R Z6356 u88 88),Z2086,Z2086⟩,⟨(R u23 Z2805 23),(R Z7804 u31 31),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4577 u60 60) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1441,Z5495,Z1441,Z1441⟩,⟨(R u43 Z2249 43),Z6779,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,Z5015,Z994,Z994⟩,⟨Z1807,(R (R Z5811 u60 60) u124 124),Z1807,Z1807⟩,⟨(R u113 Z2514 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1149 23),(R Z5133 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1987,Z6080,Z1987,Z1987⟩,⟨(R u49 Z2688 49),(R Z7647 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z499,Z3881,Z499,Z499⟩,⟨Z1349,Z5308,Z1349,Z1349⟩,⟨Z2175,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2175,Z2175⟩,Z2841⟩,⟨⟨Z724,(R (R Z4684 u60 60) u124 124),Z724,Z724⟩,⟨(R (R Z1490 u30 30) u31 31),Z5633,(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u45 Z2310 45),(R (R Z6850 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1010,Z5043,Z1010,Z1010⟩,⟨Z1862,Z5846,Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z7434,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3712,Z300,Z300⟩,⟨(R u23 Z1206 23),(R Z5171 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2028,(R Z6140 u31 31),Z2028,Z2028⟩,⟨Z2749,Z7693,Z2749,Z2749⟩⟩,⟨⟨(R u107 Z542 107),(R Z4140 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1387,Z5373,Z1387,Z1387⟩,⟨Z2206,(R (R (R Z6570 u30 30) u31 31) u94 94),Z2206,Z2206⟩,(R u128 Z2868 128)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4904 u78 78),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1604,(R (R Z5695 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u109 Z2327 109),Z6990,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3158⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3510,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1042,(R Z5062 u78 78),Z1042,Z1042⟩,⟨Z1889,Z5871,Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z7483,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3763,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1283,(R Z5192 u78 78),Z1283,Z1283⟩,⟨Z2057,Z6222,Z2057,Z2057⟩,⟨Z2776,Z7763,Z2776,Z2776⟩⟩,⟨⟨(R Z591 u16 16),Z4306,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1411,(R (R Z5412 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R Z6608 u31 31),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2946⟩,⟨⟨Z906,Z4925,Z906,Z906⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z5751 u60 60) u124 124),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2360 109),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3235 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3242 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,Z4935,Z922,Z922⟩,⟨(R u128 (R u80 Z1670 80) 128),(R (R Z5758 u60 60) u124 124),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7139 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3550,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1088,(R Z5075 u78 78),Z1088,Z1088⟩,⟨(R u109 Z1925 109),Z5962,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R Z7506 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3774,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1292,Z5209,Z1292,Z1292⟩,⟨(R Z2073 u8 8),Z6312,(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2781,(R (R (R Z7774 u30 30) u31 31) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4458 u60 60) u124 124),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1416,Z5442,Z1416,Z1416⟩,⟨(R u107 Z2236 107),Z6654,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R Z3313 u124 124) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4989,Z972,Z972⟩,⟨Z1774,(R (R Z5787 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2490 49),(R Z7232 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1114,Z1114⟩,⟨Z1968,Z6032,Z1968,Z1968⟩,⟨Z2666,(R (R Z7600 u30 30) u94 94),Z2666,Z2666⟩⟩,⟨⟨Z473,Z3854,Z473,Z473⟩,⟨Z1323,(R (R Z5265 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u72 Z2091 72),(R Z6372 u31 31),(R u72 Z2091 72),(R u72 Z2091 72)⟩,Z2819⟩,⟨⟨(R u109 Z660 109),Z4592,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1450,(R (R Z5506 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u107 Z2273 107),(R Z6794 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z5022,Z999,Z999⟩,⟨(R u107 Z1828 107),(R (R Z5820 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),Z7401,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3672,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u23 Z1158 23),(R Z5147 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1992,Z6094,Z1992,Z1992⟩,⟨(R u113 Z2714 113),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3886,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1357,Z5347,Z1357,Z1357⟩,⟨Z2193,(R Z6474 u88 88),Z2193,Z2193⟩,Z2850⟩,⟨⟨(R u80 Z752 80),(R (R Z4709 u60 60) u124 124),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1509,Z5645,Z1509,Z1509⟩,⟨(R u109 Z2315 109),(R (R Z6908 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1024,Z5050,Z1024,Z1024⟩,⟨Z1875,Z5852,Z1875,Z1875⟩,⟨(R u113 Z2552 113),Z7451,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z330 72),Z3733,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1216,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1216,Z1216⟩,⟨Z2043,Z6174,Z2043,Z2043⟩,⟨Z2762,(R (R (R Z7733 u30 30) u31 31) u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1393,Z5383,Z1393,Z1393⟩,⟨(R u43 Z2216 43),(R (R Z6577 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2878⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4910 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1617,(R (R Z5706 u60 60) u124 124),Z1617,Z1617⟩,⟨(R u45 Z2332 45),(R (R Z7003 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3292 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,Z4953,Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5769,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7148 u31 31),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z176,Z3566,Z176,Z176⟩,⟨Z1093,(R Z5081 u78 78),Z1093,Z1093⟩,⟨Z1939,(R Z5982 u88 88),Z1939,Z1939⟩,⟨(R u113 Z2616 113),(R (R (R Z7531 u30 30) u31 31) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1304,(R (R Z5219 u60 60) u124 124),Z1304,Z1304⟩,⟨(R u72 Z2079 72),(R Z6320 u31 31),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2785,(R (R Z7782 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4503 u60 60) u124 124),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1424,(R (R Z5461 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u107 Z2240 107),Z6674,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2979⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z985 u87 87),Z5002,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1778,(R (R Z5793 u60 60) u124 124),Z1778,Z1778⟩,⟨(R u113 Z2507 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3617,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,(R Z5122 u78 78),Z1140,Z1140⟩,⟨Z1976,Z6048,Z1976,Z1976⟩,⟨(R Z2675 u124 124),(R Z7633 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z477,Z3873,Z477,Z477⟩,⟨Z1336,(R (R Z5295 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u72 Z2095 72),Z6412,(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2834⟩,⟨⟨Z676,(R (R Z4637 u60 60) u124 124),Z676,Z676⟩,⟨(R Z1462 u124 124),Z5598,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2298 45),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u43 Z3019 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,Z5029,Z1003,Z1003⟩,⟨Z1841,(R (R Z5832 u60 60) u124 124),Z1841,Z1841⟩,⟨(R u49 Z2524 49),(R (R Z7414 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3684,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R u23 Z1170 23) u31 31),(R Z5158 u78 78),(R (R u23 Z1170 23) u31 31),(R (R u23 Z1170 23) u31 31)⟩,⟨Z1996,Z6116,Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4112 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1362,Z5354,Z1362,Z1362⟩,⟨Z2199,(R (R Z6498 u30 30) u94 94),Z2199,Z2199⟩,Z2859⟩,⟨⟨Z776,(R (R Z4722 u60 60) u124 124),Z776,Z776⟩,⟨(R Z1515 u94 94),(R (R Z5660 u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2320 109),Z6942,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨Z139,Z3467,Z139,Z139⟩,⟨Z1031,(R (R Z5054 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1879,(R (R Z5861 u60 60) u124 124),Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z341,Z3741,Z341,Z341⟩,⟨Z1255,(R Z5185 u78 78),Z1255,Z1255⟩,⟨Z2048,Z6196,Z2048,Z2048⟩,⟨Z2769,(R (R Z7738 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z559,(R (R Z4244 u60 60) u124 124),Z559,Z559⟩,⟨Z1400,(R (R Z5394 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u43 Z2223 43),(R (R Z6584 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4916 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1622 u87 87),(R (R Z5729 u60 60) u124 124),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2336 45),(R (R Z7007 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3299 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R (R Z4963 u60 60) u124 124),Z933,Z933⟩,⟨Z1754,Z5773,Z1754,Z1754⟩,⟨(R Z2456 u64 64),(R Z7215 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u72 Z180 72),Z3578,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1098,(R Z5086 u78 78),Z1098,Z1098⟩,⟨Z1953,(R (R Z5994 u30 30) u94 94),Z1953,Z1953⟩,⟨Z2647,(R (R Z7570 u31 31) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z455,Z3816,Z455,Z455⟩,⟨Z1309,Z5240,Z1309,Z1309⟩,⟨Z2083,Z6338,Z2083,Z2083⟩,⟨(R u23 Z2796 23),(R (R Z7788 u30 30) u94 94),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4542 u60 60) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1436 u60 60),(R (R Z5485 u60 60) u124 124),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2244 43),Z6690,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z991,Z5012,Z991,Z991⟩,⟨Z1782,(R (R Z5804 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2511 113),(R (R Z7259 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5126 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1983,(R (R Z6068 u30 30) u94 94),Z1983,Z1983⟩,⟨(R Z2680 u124 124),(R (R (R Z7643 u30 30) u88 88) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z488,Z3878,Z488,Z488⟩,⟨Z1343,(R (R Z5304 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6440,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2838 u87 87)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4681 u60 60) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1487 u30 30) u31 31),(R (R Z5622 u60 60) u124 124),(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R u45 Z2307 45),Z6843,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1007,Z5036,Z1007,Z1007⟩,⟨Z1856,(R (R Z5840 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z7428 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3707,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u23 Z1202 23),(R Z5164 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2020,(R (R Z6134 u30 30) u94 94),Z2020,Z2020⟩,⟨Z2742,(R Z7673 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u43 Z525 43),(R Z4128 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1384,(R (R Z5360 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2203,Z6552,Z2203,Z2203⟩,(R Z2865 u64 64)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4727 u60 60) u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1599,(R (R Z5677 u60 60) u124 124),Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z156,Z3495,Z156,Z156⟩,⟨(R Z1038 u88 88),(R Z5058 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1886,Z5868,Z1886,Z1886⟩,⟨Z2575,Z7470,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z383 72),Z3760,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1278,(R Z5189 u78 78),Z1278,Z1278⟩,⟨Z2052,Z6206,Z2052,Z2052⟩,⟨Z2773,Z7755,Z2773,Z2773⟩⟩,⟨⟨(R Z587 u16 16),Z4276,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1408,(R (R Z5400 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u107 Z2227 107),(R (R Z6592 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2934 113)⟩,⟨⟨Z894,(R Z4920 u78 78),Z894,Z894⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R Z5744 u60 60) u124 124),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u109 Z2356 109),Z7076,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3306 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z954 23),Z4983,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1769,(R (R Z5780 u60 60) u124 124),Z1769,Z1769⟩,⟨(R (R Z2460 u16 16) u64 64),Z7225,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z185 72),Z3589,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1105,(R Z5093 u78 78),Z1105,Z1105⟩,⟨Z1962,Z6004,Z1962,Z1962⟩,⟨(R Z2654 u60 60),Z7595,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z466,Z3830,Z466,Z466⟩,⟨Z1316,Z5245,Z1316,Z1316⟩,⟨Z2087,Z6364,Z2087,Z2087⟩,(R u23 Z2807 23)⟩,⟨⟨(R u45 Z633 45),(R (R Z4578 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1442,(R (R Z5496 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u43 Z2251 43),(R Z6781 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z5016,Z995,Z995⟩,⟨(R u107 Z1815 107),(R (R Z5814 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R Z7266 u31 31),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R u23 Z1151 23),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1988,Z6082,Z1988,Z1988⟩,⟨(R u49 Z2693 49),(R Z7648 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z500,Z3882,Z500,Z500⟩,⟨Z1353,Z5309,Z1353,Z1353⟩,⟨Z2176,(R (R (R Z6460 u30 30) u88 88) u94 94),Z2176,Z2176⟩,Z2843⟩,⟨⟨(R Z746 u16 16),(R (R Z4697 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1491 u30 30),(R (R Z5635 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z6851 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1017,(R (R Z5044 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1864,(R (R Z5847 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u49 Z2532 49),(R (R Z7435 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u23 Z314 23),Z3713,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1208 23),(R Z5173 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2034,Z6142,Z2034,Z2034⟩,⟨Z2750,(R (R (R Z7697 u30 30) u31 31) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u107 Z545 107),(R Z4160 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1388,Z5374,Z1388,Z1388⟩,⟨(R u43 Z2210 43),(R (R (R Z6572 u30 30) u31 31) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2869⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4905 u78 78),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1605,Z5697,Z1605,Z1605⟩,⟨(R u109 Z2328 109),(R (R Z6992 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3163⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3536,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1044 23),(R Z5069 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1890,(R (R Z5872 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u49 Z2591 49),(R (R Z7492 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3764,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1284,Z5195,Z1284,Z1284⟩,⟨Z2060,Z6296,Z2060,Z2060⟩,⟨Z2777,(R (R (R Z7769 u30 30) u31 31) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z592 80),Z4308,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1412,(R (R Z5415 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R Z6612 u31 31),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2952⟩,⟨⟨Z907,Z4926,Z907,Z907⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5753,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z7110 u31 31) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3236 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3244 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z923,Z4939,Z923,Z923⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5764,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7140 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u72 Z173 72),Z3553,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1089 u87 87),(R Z5076 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1930 109),Z5972,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),(R Z7507 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3794,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1293,Z5214,Z1293,Z1293⟩,⟨Z2076,(R (R Z6314 u30 30) u94 94),Z2076,Z2076⟩,⟨Z2782,(R (R Z7776 u30 30) u94 94),Z2782,Z2782⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4460 u60 60) u124 124),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1418,Z5446,Z1418,Z1418⟩,⟨(R u107 Z2237 107),Z6658,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z2968 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R Z3315 u124 124) 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,Z4994,Z982,Z982⟩,⟨Z1775,Z5789,Z1775,Z1775⟩,⟨(R u49 Z2496 49),(R Z7233 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3614,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,(R Z5101 u78 78),Z1127,Z1127⟩,⟨Z1969,Z6034,Z1969,Z1969⟩,⟨Z2667,(R (R Z7601 u30 30) u94 94),Z2667,Z2667⟩⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,⟨Z1327,(R (R Z5274 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2092,Z6382,Z2092,Z2092⟩,Z2821⟩,⟨⟨(R u109 Z663 109),Z4596,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1451,(R (R Z5507 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u107 Z2275 107),Z6796,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,Z5023,Z1000,Z1000⟩,⟨(R u107 Z1830 107),(R (R Z5825 u60 60) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),(R (R Z7402 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3675,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u23 Z1160 23),(R Z5151 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1993,Z6102,Z1993,Z1993⟩,⟨(R u113 Z2718 113),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4109 u60 60) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1358 u94 94),(R (R Z5349 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2194,(R Z6476 u88 88),Z2194,Z2194⟩,Z2852⟩,⟨⟨(R u80 Z753 80),(R (R Z4710 u60 60) u124 124),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1510,(R (R Z5647 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u109 Z2316 109),Z6915,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,(R (R Z5051 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1876,(R (R Z5854 u60 60) u124 124),Z1876,Z1876⟩,⟨(R u113 Z2553 113),(R (R (R Z7453 u30 30) u31 31) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3735,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1219,(R Z5181 u78 78),Z1219,Z1219⟩,⟨Z2044,Z6178,Z2044,Z2044⟩,⟨Z2763,(R (R Z7735 u30 30) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4241 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1394,(R (R Z5387 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u43 Z2217 43),(R (R Z6578 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u128 Z2880 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4911 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1619 u87 87),Z5712,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2333 45),(R (R Z7004 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3293 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,Z4954,Z930,Z930⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5770,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7193 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z177,Z3572,Z177,Z177⟩,⟨(R Z1094 u87 87),(R Z5082 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1943,(R Z5984 u88 88),Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R (R Z7535 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1305,Z5221,Z1305,Z1305⟩,⟨Z2080,Z6330,Z2080,Z2080⟩,⟨Z2786,(R (R Z7783 u30 30) u94 94),Z2786,Z2786⟩⟩,⟨⟨Z615,(R (R Z4504 u60 60) u124 124),Z615,Z615⟩,⟨Z1425,(R (R Z5470 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u107 Z2241 107),Z6678,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z988 u87 87),Z5008,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1779,Z5797,Z1779,Z1779⟩,⟨(R u113 Z2508 113),(R (R Z7248 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3618,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5123 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1979,(R Z6054 u88 88),Z1979,Z1979⟩,⟨(R Z2676 u124 124),(R (R (R Z7634 u30 30) u88 88) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨Z1337,Z5299,Z1337,Z1337⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6414 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2835 u87 87)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4639 u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1464 u124 124),(R (R Z5605 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z6821 u31 31) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,Z5032,Z1004,Z1004⟩,⟨Z1849,(R (R Z5835 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z7417,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3686,Z283,Z283⟩,⟨(R (R u23 Z1172 23) u31 31),(R Z5160 u78 78),(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨Z2006,Z6120,Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R (R Z7661 u31 31) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,⟨(R Z1381 u31 31),Z5355,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2200,Z6518,Z2200,Z2200⟩,(R Z2861 u64 64)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z4724 u60 60) u124 124),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1516 u94 94),Z5661,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6947 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z141,Z3488,Z141,Z141⟩,⟨Z1035,(R (R Z5055 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1880,(R (R Z5863 u60 60) u124 124),Z1880,Z1880⟩,⟨(R u113 Z2557 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3756,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1266,(R Z5186 u78 78),Z1266,Z1266⟩,⟨Z2049,(R (R Z6198 u30 30) u94 94),Z2049,Z2049⟩,⟨Z2770,(R (R Z7739 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨Z1401,Z5396,Z1401,Z1401⟩,⟨(R u43 Z2224 43),(R (R Z6586 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4917 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1623 u87 87),(R (R Z5735 u60 60) u124 124),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2337 45),(R Z7041 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3300 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z4965,Z934,Z934⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z7216,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z181,Z3579,Z181,Z181⟩,⟨Z1099,(R Z5087 u78 78),Z1099,Z1099⟩,⟨Z1955,(R (R Z5996 u30 30) u94 94),Z1955,Z1955⟩,⟨(R Z2650 u60 60),Z7578,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨Z1310,Z5242,Z1310,Z1310⟩,⟨(R u72 Z2084 72),Z6340,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u23 Z2797 23),(R (R Z7791 u30 30) u94 94),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4543 u60 60) u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1437 u60 60),Z5487,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2246 43),Z6694,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3337,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z992,Z5013,Z992,Z992⟩,⟨Z1784,Z5807,Z1784,Z1784⟩,⟨(R u113 Z2512 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1146 u94 94),(R Z5128 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1985,(R Z6072 u31 31),Z1985,Z1985⟩,⟨(R u49 Z2682 49),(R (R Z7644 u31 31) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z489,Z3879,Z489,Z489⟩,⟨Z1347,Z5306,Z1347,Z1347⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6454 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2839 u87 87)⟩,⟨⟨(R Z696 u30 30),(R (R Z4682 u60 60) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1488 u30 30) u31 31),(R (R Z5629 u60 60) u124 124),(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R u45 Z2308 45),(R (R (R Z6848 u30 30) u31 31) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1008,Z5038,Z1008,Z1008⟩,⟨Z1858,Z5843,Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R Z7429 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3708,Z292,Z292⟩,⟨(R u23 Z1203 23),(R Z5166 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2021,(R (R Z6136 u30 30) u94 94),Z2021,Z2021⟩,⟨Z2745,(R Z7674 u88 88),Z2745,Z2745⟩⟩,⟨⟨(R u43 Z530 43),(R Z4132 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1385 u31 31),Z5361,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2204,Z6554,Z2204,Z2204⟩,(R Z2866 u64 64)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4728 u60 60) u124 124),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1601,(R (R Z5684 u60 60) u124 124),Z1601,Z1601⟩,⟨(R u109 Z2325 109),Z6982,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z161,Z3496,Z161,Z161⟩,⟨(R Z1040 u88 88),(R Z5060 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1887,(R (R Z5869 u60 60) u124 124),Z1887,Z1887⟩,⟨(R u49 Z2576 49),Z7474,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3761,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1279,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1279,Z1279⟩,⟨Z2054,Z6214,Z2054,Z2054⟩,⟨Z2774,Z7759,Z2774,Z2774⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4302 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1409,(R (R Z5405 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u107 Z2228 107),(R (R Z6594 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2937 113)⟩,⟨⟨Z904,Z4922,Z904,Z904⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R Z5747 u60 60) u124 124),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z7086 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 Z3310 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z960,Z4986,Z960,Z960⟩,⟨Z1770,(R (R Z5783 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7227 u88 88),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R u72 Z186 72),Z3591,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1107,(R Z5095 u78 78),Z1107,Z1107⟩,⟨Z1964,Z6012,Z1964,Z1964⟩,⟨Z2660,(R (R (R Z7597 u30 30) u31 31) u94 94),Z2660,Z2660⟩⟩,⟨⟨Z470,Z3831,Z470,Z470⟩,⟨Z1317,Z5252,Z1317,Z1317⟩,⟨(R u72 Z2088 72),(R (R Z6366 u30 30) u94 94),(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2815⟩,⟨⟨(R u45 Z634 45),(R (R Z4579 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1444,(R (R Z5500 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u107 Z2269 107),(R (R Z6784 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R (R Z5018 u60 60) u124 124),Z996,Z996⟩,⟨(R u107 Z1818 107),(R (R Z5815 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R Z7270 u31 31),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨(R u23 Z1152 23),(R Z5144 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1989,Z6084,Z1989,Z1989⟩,⟨(R u113 Z2708 113),(R Z7650 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,Z3883,Z501,Z501⟩,⟨(R Z1354 u94 94),(R (R Z5310 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2177,(R (R Z6464 u31 31) u88 88),Z2177,Z2177⟩,Z2844⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4698 u60 60) u124 124),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1503,Z5639,Z1503,Z1503⟩,⟨(R u45 Z2312 45),(R (R Z6852 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,Z5045,Z1018,Z1018⟩,⟨Z1866,Z5848,Z1866,Z1866⟩,⟨(R u113 Z2549 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3715,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1210 23),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2035,Z6148,Z2035,Z2035⟩,⟨Z2751,(R (R Z7701 u30 30) u94 94),Z2751,Z2751⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4177 u60 60) u78 78) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1390,Z5375,Z1390,Z1390⟩,⟨(R u43 Z2212 43),(R (R Z6573 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z2871 128)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4906 u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1610,(R (R Z5699 u60 60) u124 124),Z1610,Z1610⟩,⟨Z2329,Z6999,Z2329,Z2329⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z165,Z3540,Z165,Z165⟩,⟨(R u23 Z1056 23),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u45 Z1892 45),Z5956,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z7502 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3765,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1286,Z5198,Z1286,Z1286⟩,⟨Z2061,Z6300,Z2061,Z2061⟩,⟨Z2778,(R (R (R Z7770 u30 30) u31 31) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z593,(R (R Z4358 u60 60) u124 124),Z593,Z593⟩,⟨Z1413,(R (R Z5416 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R Z6616 u31 31),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2953⟩,⟨⟨Z908,Z4931,Z908,Z908⟩,⟨(R u80 Z1657 80),Z5754,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2363 109),(R (R Z7128 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3237 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3246 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R (R Z4949 u60 60) u124 124),Z924,Z924⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5765 u60 60) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7141 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3560,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1090 u87 87),(R Z5078 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1931 109),Z5976,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R Z7523 u31 31),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3795,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1299,Z5215,Z1299,Z1299⟩,⟨Z2077,(R (R Z6316 u30 30) u94 94),Z2077,Z2077⟩,⟨Z2783,(R (R Z7777 u30 30) u94 94),Z2783,Z2783⟩⟩,⟨⟨Z605,(R (R Z4501 u60 60) u124 124),Z605,Z605⟩,⟨Z1419,Z5447,Z1419,Z1419⟩,⟨(R u107 Z2238 107),Z6662,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨Z35,(R u128 (R Z3316 u124 124) 128),Z35,Z35⟩,⟨(R Z983 u87 87),(R (R Z4999 u60 60) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1776,Z5791,Z1776,Z1776⟩,⟨(R u49 Z2505 49),(R Z7234 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3615,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1128,(R Z5116 u78 78),Z1128,Z1128⟩,⟨Z1972,Z6044,Z1972,Z1972⟩,⟨Z2670,(R (R Z7602 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z475,Z3866,Z475,Z475⟩,⟨(R Z1330 u30 30),(R (R Z5282 u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u72 Z2093 72),Z6384,(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2827⟩,⟨⟨(R u109 Z664 109),(R (R Z4612 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1453,Z5590,Z1453,Z1453⟩,⟨(R u107 Z2277 107),Z6801,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3378,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,Z5025,Z1001,Z1001⟩,⟨Z1833,Z5828,Z1833,Z1833⟩,⟨Z2522,Z7405,Z2522,Z2522⟩⟩,⟨⟨(R Z273 u8 8),Z3680,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u23 Z1164 23),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1994,Z6110,Z1994,Z1994⟩,⟨(R u113 Z2719 113),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z509,(R (R Z4110 u60 60) u124 124),Z509,Z509⟩,⟨(R Z1359 u94 94),Z5350,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2195,(R Z6478 u88 88),Z2195,Z2195⟩,Z2853⟩,⟨⟨(R u80 Z755 80),(R (R Z4711 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1513 u94 94),(R (R Z5650 u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2317 109),(R Z6934 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1029,Z5052,Z1029,Z1029⟩,⟨Z1877,(R (R Z5857 u60 60) u124 124),Z1877,Z1877⟩,⟨(R u113 Z2554 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z333 72),Z3737,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1227 u8 8),(R Z5182 u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2046,(R Z6186 u88 88),Z2046,Z2046⟩,⟨Z2764,(R (R Z7736 u30 30) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4242 u60 60) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1395,Z5390,Z1395,Z1395⟩,⟨(R u43 Z2221 43),(R (R Z6580 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u128 Z2883 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4912 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1620 u87 87),(R (R Z5714 u60 60) u124 124),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2334 45),(R (R Z7005 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3294 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z4958,Z931,Z931⟩,⟨Z1731,(R (R Z5771 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7198,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3574,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1095,(R Z5083 u78 78),Z1095,Z1095⟩,⟨Z1947,Z5990,Z1947,Z1947⟩,⟨Z2626,Z7552,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),Z3811,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1306,Z5238,Z1306,Z1306⟩,⟨Z2081,Z6332,Z2081,Z2081⟩,⟨Z2787,(R (R Z7784 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z618,Z4514,Z618,Z618⟩,⟨Z1427,(R (R Z5478 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2242,Z6680,Z2242,Z2242⟩,Z2989⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R (R Z5009 u60 60) u124 124),Z989,Z989⟩,⟨Z1780,Z5798,Z1780,Z1780⟩,⟨(R u113 Z2509 113),(R Z7249 u31 31),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3619,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z5124 u60 60) u78 78) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1981,Z6062,Z1981,Z1981⟩,⟨(R Z2678 u124 124),(R Z7637 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,⟨Z1341,(R (R Z5300 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6416 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2836 u87 87)⟩,⟨⟨(R Z693 u16 16),(R (R Z4640 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1465 u124 124),Z5612,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2300 45),(R Z6824 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨Z87,Z3433,Z87,Z87⟩,⟨Z1005,(R (R Z5033 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1850,(R (R Z5836 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R Z7424 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3688,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R u23 Z1173 23) u31 31),(R Z5161 u78 78),(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z2017,(R Z6124 u88 88),Z2017,Z2017⟩,⟨Z2731,(R (R Z7662 u31 31) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z519 43),Z4119,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1382 u31 31),Z5356,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2201,(R (R Z6534 u30 30) u94 94),Z2201,Z2201⟩,(R Z2862 u64 64)⟩,⟨⟨(R u80 Z809 80),(R (R Z4725 u60 60) u124 124),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1517 u94 94),Z5667,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z6962 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z149,Z3489,Z149,Z149⟩,⟨(R Z1036 u88 88),Z5056,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1884,(R (R Z5866 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u113 Z2558 113),(R (R Z7458 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3758,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1267,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1267,Z1267⟩,⟨Z2050,(R (R Z6200 u30 30) u94 94),Z2050,Z2050⟩,⟨Z2771,Z7748,Z2771,Z2771⟩⟩,⟨⟨Z579,Z4268,Z579,Z579⟩,⟨Z1403,Z5398,Z1403,Z1403⟩,⟨(R u43 Z2225 43),(R (R Z6588 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1625,(R (R Z5740 u60 60) u124 124),Z1625,Z1625⟩,⟨(R u45 Z2338 45),Z7043,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3304 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z4979,Z936,Z936⟩,⟨Z1756,(R (R Z5776 u60 60) u124 124),Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),Z7217,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z183,Z3581,Z183,Z183⟩,⟨Z1101,(R Z5089 u78 78),Z1101,Z1101⟩,⟨Z1956,(R Z5998 u31 31),Z1956,Z1956⟩,⟨Z2651,Z7586,Z2651,Z2651⟩⟩,⟨⟨Z460,Z3826,Z460,Z460⟩,⟨Z1311,Z5243,Z1311,Z1311⟩,⟨(R u72 Z2085 72),Z6352,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u23 Z2802 23),(R (R Z7792 u30 30) u94 94),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4544 u60 60) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1440,(R (R Z5491 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u43 Z2247 43),(R (R Z6722 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z5014,Z993,Z993⟩,⟨(R u43 Z1789 43),(R (R Z5808 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),(R (R Z7262 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3635,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5130 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1986,Z6074,Z1986,Z1986⟩,⟨(R u49 Z2687 49),(R Z7646 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z495,Z3880,Z495,Z495⟩,⟨Z1348,(R (R Z5307 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2155,(R Z6456 u88 88),Z2155,Z2155⟩,Z2840⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4683 u60 60) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1489 u30 30) u31 31),Z5632,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u45 Z2309 45),(R (R Z6849 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1009,(R (R Z5039 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1859,(R (R Z5844 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R Z7430 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3710,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1205 23),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2022,(R Z6138 u31 31),Z2022,Z2022⟩,⟨Z2748,(R (R Z7688 u30 30) u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u43 Z531 43),(R Z4138 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1386 u31 31),(R (R Z5370 u60 60) u124 124),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2205,Z6560,Z2205,Z2205⟩,Z2867⟩,⟨⟨(R u80 Z813 80),Z4732,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1602,(R (R Z5690 u60 60) u124 124),Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R (R Z6983 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3153⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3498,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1041 u88 88),(R Z5061 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1888,(R (R Z5870 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u49 Z2579 49),Z7475,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3762,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1281,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1281,Z1281⟩,⟨Z2055,Z6218,Z2055,Z2055⟩,⟨Z2775,Z7761,Z2775,Z2775⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4304 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1410,(R (R Z5409 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R (R Z6596 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2942⟩,⟨⟨Z905,Z4924,Z905,Z905⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R Z5750 u60 60) u124 124),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u109 Z2358 109),(R (R Z7098 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 (R Z3311 u124 124) 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z4987,Z970,Z970⟩,⟨Z1771,Z5784,Z1771,Z1771⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7228 u88 88),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z187,Z3595,Z187,Z187⟩,⟨Z1108,(R Z5097 u78 78),Z1108,Z1108⟩,⟨Z1966,Z6020,Z1966,Z1966⟩,⟨Z2661,(R (R Z7598 u30 30) u94 94),Z2661,Z2661⟩⟩,⟨⟨Z471,Z3842,Z471,Z471⟩,⟨Z1321,(R (R Z5255 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2089,(R (R Z6368 u30 30) u94 94),Z2089,Z2089⟩,Z2816⟩,⟨⟨(R u109 Z657 109),(R (R Z4580 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1445,Z5502,Z1445,Z1445⟩,⟨(R u107 Z2270 107),Z6788,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,Z5019,Z997,Z997⟩,⟨(R u107 Z1819 107),Z5818,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),Z7272,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z256,Z3653,Z256,Z256⟩,⟨(R u23 Z1154 23),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1990,Z6086,Z1990,Z1990⟩,⟨(R u113 Z2712 113),(R (R (R (R Z7652 u30 30) u31 31) u88 88) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z505,Z3884,Z505,Z505⟩,⟨(R Z1355 u94 94),(R (R Z5311 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2178,(R Z6466 u88 88),Z2178,Z2178⟩,Z2846⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4699 u60 60) u124 124),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1504,(R (R Z5640 u60 60) u124 124),Z1504,Z1504⟩,⟨(R u109 Z2313 109),Z6906,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1019,Z5046,Z1019,Z1019⟩,⟨Z1867,(R (R Z5850 u60 60) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2550 113),Z7448,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3716,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1212,(R Z5177 u78 78),Z1212,Z1212⟩,⟨Z2038,Z6152,Z2038,Z2038⟩,⟨Z2754,(R (R Z7702 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1391,Z5377,Z1391,Z1391⟩,⟨(R u43 Z2213 43),(R (R Z6574 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z2874 128)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z4908 u78 78),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1611,(R (R Z5702 u60 60) u124 124),Z1611,Z1611⟩,⟨(R u45 Z2330 45),(R (R (R Z7001 u30 30) u31 31) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3546,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1076,(R Z5071 u78 78),Z1076,Z1076⟩,⟨(R u109 Z1918 109),Z5958,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3767,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1287,(R (R Z5205 u60 60) u124 124),Z1287,Z1287⟩,⟨Z2063,(R Z6304 u88 88),Z2063,Z2063⟩,⟨Z2779,(R (R (R Z7772 u30 30) u31 31) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4360 u60 60) u124 124),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1414,Z5439,Z1414,Z1414⟩,⟨(R u107 Z2234 107),(R Z6618 u31 31),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2963⟩,⟨⟨Z920,Z4933,Z920,Z920⟩,⟨(R u128 Z1658 128),Z5756,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R Z2381 u78 78),(R Z7129 u31 31),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 Z3239 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40116 ok40116)
