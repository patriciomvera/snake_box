import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 6936768495413189017636) (lf 57349)) (node (lf 3288670245) (lf 900799095412162576) (lf 3288670245) (lf 3288670245)) (node (lf 140200551866551) (lf 1008908579434659898) (lf 140200551866551) (lf 140200551866551)) (node (lf 9445746397716005191888) (lf 936830091722391564) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110510650499207) (lf 3375445) (lf 7231970447087142141994) (lf 110510650499207)) (node (lf 130304007577765) (lf 864774699660869656) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 16107044940) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 140750642249740) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361898505) (lf 89619862355984) (lf 1153025970828460092) (lf 44531361898505)) (node (lf 132504104607913) (lf 900806791993557022) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843418129) (lf 1099000915631702052) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 9002749779680795328532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1532059) (lf 16107724912) (lf 1532059) (lf 1532059)) (node (lf 34638710399019) (lf 9371783753541599313964) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288981) (lf 97865662087176) (lf 6510288981) (lf 6510288981)) (node (lf 8523833403) (lf 114361021104176) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597579) (lf 3162407) (lf 8707709969688055742500) (lf 1597579)) (node (lf 1044931881915957412) (lf 9371873810140984098832) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 141300197744829) (lf 12885524544) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892547) (lf 16375513100) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793297612932) (lf 3473761) (lf 7674647272159237783600) (lf 7379454317793297612932)) (node (lf 12819243151) (lf 123155503644696) (lf 12819243151) (lf 12819243151)) (node (lf 5302231115) (lf 139652204838996) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 134149948997646) (lf 15906726059) (lf 15906726059))) (node (node (lf 936845489248256136) (lf 10940039198) (lf 8781713131959281877052) (lf 936845489248256136)) (node (lf 417813) (lf 9371873817837565493278) (lf 417813) (lf 417813)) (node (lf 1008921229322158224) (lf 1062972119552196658) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507192074449) (lf 8560136008302017871892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399830) (lf 8855121781696298680336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 11543740460) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007699) (lf 8560027915313891016712) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902529118) (lf 129754989428796) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 1153049058962374692) (lf 11074183301)) (node (lf 15772115115) (lf 711652309108768792) (lf 15772115115) (lf 15772115115)) (node (lf 42336097181701) (lf 9371954901322555981888) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906709733) (lf 792726996127137804) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 3342701) (lf 8707746005082144538672) (lf 42334217707533)) (node (lf 1071961176731336846) (lf 6715389548831227346974) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939109294114897932) (lf 122606552645644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 8560136005003482988558) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954846693886673028) (lf 1144014371850010678) (lf 1153035866970128452) (lf 954846693886673028)) (node (lf 7852236821) (lf 102265856147496) (lf 7852236821) (lf 7852236821)) (node (lf 102762974726248130400632852) (lf 140751649931332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 107763145932836) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351717) (lf 7600815242275805528080) (lf 1351717) (lf 1351717)) (node (lf 8389140541) (lf 1008906378532192310) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 8707655911099364409352) (lf 1728667) (lf 1728667)) (node (lf 141304358904033) (lf 127557308317776) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 1153024869840420902) (lf 13356032135)) (node (lf 59926672416805) (lf 7084369463003828371480) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503794375) (lf 8855446071655795523656) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1098976173398310924) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671497359) (lf 3441021) (lf 7010609522600271380530) (lf 10671497359)) (node (lf 12953460909) (lf 7379535385880762466334) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 14161362986) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 97866467393556) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1677893641) (lf 109964250021960) (lf 1153055660595642472) (lf 1677893641)) (node (lf 1107989974220161174) (lf 116559507521576) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 581655) (lf 1062924286097981448) (lf 581655) (lf 581655)) (node (lf 16443654372) (lf 17181229094) (lf 16443654372) (lf 16443654372))) (node (node (lf 15503532199) (lf 819734305340571664) (lf 15503532199) (lf 15503532199)) (node (lf 69823216705591) (lf 9371810782835944980538) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 1153049057083326472) (lf 778319) (lf 778319)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 8560081973902582349860) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 109960827043856) (lf 7046766629) (lf 7046766629)) (node (lf 12819292319) (lf 9372026955618059157562) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564909264) (lf 11006148620) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 84122371432581) (lf 3490133) (lf 1153024870108856362) (lf 84122371432581)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 116562057658446) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461608) (lf 140753058463756) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44533509398541) (lf 878296495538143256) (lf 8781532987974186729532) (lf 44533509398541)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 950367284655325222) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 1153014973027663892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550627475) (lf 1597564) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 927836086473424940) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 114358336749576) (lf 6510288921) (lf 6510288921)) (node (lf 16846315707) (lf 134152230699056) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3326247) (lf 8560145024297365651492) (lf 1089541)) (node (lf 1400875) (lf 1008885489690476560) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151792) (lf 8265069192104676802624) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 792723697592205324) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3228003) (lf 7010609521500759752752) (lf 1006739467)) (node (lf 11476983951) (lf 139648178307096) (lf 11476983951) (lf 11476983951)) (node (lf 1053955576127045770) (lf 139653010145376) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 7231862345302922264590) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 13087604776) (lf 1153055657642852412) (lf 10403094675)) (node (lf 7852236851) (lf 1008893186271871006) (lf 7852236851) (lf 7852236851)) (node (lf 1080987069898621072) (lf 950367286131720252) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507191877809) (lf 1153025968144105492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 999886538786652302) (lf 6715326490739862650896) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227824150620029082) (lf 102266795671606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007643) (lf 6272640657369000624136) (lf 1007643) (lf 1007643)) (node (lf 115457101795695841518534718) (lf 107764890763326) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3244351) (lf 8560054953404329705510) (lf 1105927)) (node (lf 26941055131685) (lf 711652312329994264) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115943859833552900) (lf 12885917760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 140748897206284) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270128132100) (lf 3375473) (lf 8707800048277673082928) (lf 9887797121270128132100)) (node (lf 26941055115281) (lf 8855211861385427648542) (lf 26941055115281) (lf 26941055115281)) (node (lf 100948774286038799349235726) (lf 116011630624780) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152620) (lf 8560145012202737745934) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3691241495) (lf 12483584058) (lf 1153055658179723332) (lf 3691241495)) (node (lf 3691405351) (lf 7600923341861002149928) (lf 3691405351) (lf 3691405351)) (node (lf 8117540287063797563540) (lf 1099008065611399276) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 130852890460196) (lf 1990771) (lf 1990771))) (node (node (lf 125905692598437) (lf 774698305845559312) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559227) (lf 116560447045686) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956932425629850) (lf 7674692286165279014920) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304291786976) (lf 17181573200) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 40133315338247) (lf 3457353) (lf 1153035864956862502) (lf 40133315338247)) (node (lf 33538124849165) (lf 100065759117336) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 139651399532616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 936852081955274764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124955787) (lf 3359103) (lf 9002857882564526833714) (lf 113810124955787)) (node (lf 11879653521) (lf 8855274911780210950174) (lf 11879653521) (lf 11879653521)) (node (lf 44535523155985) (lf 14161576004) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735759) (lf 114359142055956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84122707067016) (lf 1597516) (lf 84122707067016) (lf 84122707067016)) (node (lf 532535) (lf 11275305000) (lf 532535) (lf 532535)) (node (lf 1777863) (lf 6051171642093026263048) (lf 1777863) (lf 1777863)) (node (lf 16443539668) (lf 104465013653546) (lf 16443539668) (lf 16443539668))) (node (node (lf 8486322021408760414342) (lf 8264979093723850162192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405495) (lf 927843783054819386) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827023) (lf 738668406630367244) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 8560036937906308562980) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1153018272636338212) (lf 1335429)) (node (lf 7046766601) (lf 1080943082922934288) (lf 7046766601) (lf 7046766601)) (node (lf 9371810785588751548574) (lf 7600959383852160712768) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 106994141370981130044981282) (lf 11945787404) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3490135) (lf 1153035865225297962) (lf 110511187370117)) (node (lf 1062952877965025444) (lf 1080947480969445400) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128107132035209) (lf 1008919574550937678) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992018976014504) (lf 140753461166092) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 97316511015049) (lf 10939990040) (lf 8707800054874742849596) (lf 97316511015049)) (node (lf 133603213598867) (lf 1080950779504328734) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353743) (lf 846773493344731184) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 9002803822876323872788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12617728148) (lf 5829855753602429288464) (lf 12617728148) (lf 12617728148)) (node (lf 94905178124558541550665754) (lf 8855364991469339918380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 134149546344456) (lf 14564368537) (lf 14564368537)) (node (lf 14020088513050675347548) (lf 114361155321906) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630585349) (lf 3260715) (lf 1153029267752779812) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 9372026932528314974224) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1597507) (lf 9371873836529263165504) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 882795691481792524) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3211625) (lf 8707709976285125509168) (lf 11476787339)) (node (lf 16040419471) (lf 756691603917439006) (lf 16040419471) (lf 16040419471)) (node (lf 44535388872717) (lf 950340894362599432) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 6936723447322287325198) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1677893651) (lf 1080971124496269356) (lf 1153035866567475262) (lf 1677893651)) (node (lf 499749) (lf 9372026940224896368670) (lf 499749) (lf 499749)) (node (lf 1745107) (lf 1044951124778221630) (lf 1745107) (lf 1745107)) (node (lf 141303419347153) (lf 1153051256911921172) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8191210140077751713934) (lf 711647911062257680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548349) (lf 7600923349557583544374) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413)) (node (lf 141304358953199) (lf 130854635290686) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8560081975002093977638) (lf 9597689991)) (node (lf 33538124898341) (lf 7600815246673852039192) (lf 33538124898341) (lf 33538124898341)) (node (lf 1026937276696404162) (lf 1008916274136842312) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547813) (lf 936845484885409804) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794827) (lf 3506545) (lf 8707908134668730171440) (lf 43432789794827)) (node (lf 35737416572945) (lf 6863008537417445982238) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858300559) (lf 17181597708) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1153035863346249742) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 12886237248) (lf 8781713142954398154832) (lf 12282175639)) (node (lf 105015642841239) (lf 864783495753891880) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 140753864745076) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 96768163708966) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026913085091496068) (lf 774698309066784784) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1564735) (lf 12214829110) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 1153024867827154952) (lf 8389402717) (lf 8389402717)) (node (lf 1157564758318907584) (lf 17181769832) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 6567833617236861780010) (lf 40134926082057)) (node (lf 90673421238059478307602444) (lf 837753101896597528) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 13825065036) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040680) (lf 1098981670956531724) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13892706439) (lf 3473791) (lf 9002893911361545863218) (lf 13892706439)) (node (lf 16174686353) (lf 864777994974527518) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192783) (lf 2097375) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 134150351650836) (lf 16040943823) (lf 16040943823))) (node (node (lf 118757524684936) (lf 14228414548) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362526745) (lf 7600878308063751618604) (lf 4362526745) (lf 4362526745)) (node (lf 2023635) (lf 7010402333927667777544) (lf 2023635) (lf 2023635)) (node (lf 16577880247) (lf 129753781469226) (lf 16577880247) (lf 16577880247))) (node (node (lf 22542605918217) (lf 7379562399781945344016) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575607) (lf 102262903504954) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 936826793187459084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 6567806592340562624548) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1153019372147982372) (lf 1335431)) (node (lf 97318121808009) (lf 8265069165716397735952) (lf 97318121808009) (lf 97318121808009)) (node (lf 4362592305) (lf 109964048269376) (lf 4362592305) (lf 4362592305)) (node (lf 1876163) (lf 13959299084) (lf 1876163) (lf 1876163))) (node (node (lf 110512261243017) (lf 3318163) (lf 1153055656434892842) (lf 110512261243017)) (node (lf 16040468651) (lf 927825094444171288) (lf 16040468651) (lf 16040468651)) (node (lf 8560262138234951729288) (lf 139651802185806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 103363622961166) (lf 7449960491) (lf 7449960491))) (node (node (lf 96766755192968) (lf 1144003925751349272) (lf 8707908141265799938108) (lf 96766755192968)) (node (lf 1089973376418857106) (lf 8265069173412979130398) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085524113) (lf 950362887414054962) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363565) (lf 9002812830075578630164) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 120958896783508) (lf 7379382255796850196496) (lf 120958896783508) (lf 120958896783508)) (node (lf 103916399648939) (lf 116559775957036) (lf 103916399648939) (lf 103916399648939)) (node (lf 761931) (lf 6493992579054663139336) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 104466221613116) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 9002947946860493013028) (lf 4630814725)) (node (lf 15772000427) (lf 6346391613663047041048) (lf 15772000427) (lf 15772000427)) (node (lf 1663171) (lf 9371900858127027437632) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1071946878649925644) (lf 7315693637) (lf 7315693637))) (node (node (lf 909820593553129611) (lf 3178861) (lf 8707718983484380266544) (lf 909820593553129611)) (node (lf 855780697633505422) (lf 8855193846986918133790) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114947140) (lf 140751649439752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623630630956) (lf 7674638246268285353998) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10268876933) (lf 837769597188259894) (lf 1153051259730493502) (lf 10268876933)) (node (lf 958501) (lf 7084369471799921393704) (lf 958501) (lf 958501)) (node (lf 1744981) (lf 950373883738456132) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 96768029491236) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1351843) (lf 86871082516496) (lf 1351843) (lf 1351843)) (node (lf 4094124077) (lf 9371810780636921724982) (lf 4094124077) (lf 4094124077)) (node (lf 2056415) (lf 8560054936911655288840) (lf 2056415) (lf 2056415)) (node (lf 9445881521099733975230) (lf 127556503011396) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 7674692302657953431590) (lf 10134610055)) (node (lf 59927477723179) (lf 6715389545532692463640) (lf 59927477723179) (lf 59927477723179)) (node (lf 1026937276495052932) (lf 113263120072776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 1098975073886666764) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365067) (lf 3219847) (lf 9003074054247129382960) (lf 87420906365067)) (node (lf 11215908654132547092496) (lf 100066161770526) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8191291231262545068174) (lf 950367283447365652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 1153055654555844622) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282224791) (lf 109964249628744) (lf 1153055658985029712) (lf 12282224791)) (node (lf 105015642742935) (lf 11274911784) (lf 105015642742935) (lf 105015642742935)) (node (lf 974931) (lf 792708304429219848) (lf 974931) (lf 974931)) (node (lf 8389566579) (lf 114360350015526) (lf 8389566579) (lf 8389566579))) (node (node (lf 10847144904496058220550) (lf 819734302119346192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356211743) (lf 8265006138411358617658) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 1153029265873731592) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 134156391448686) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014209030) (lf 3440975) (lf 1153018273038991402) (lf 79791760605869320014209030)) (node (lf 103915460059301) (lf 7600923333064909127704) (lf 103915460059301) (lf 103915460059301)) (node (lf 99135164195684672269221896) (lf 1080987063388209228) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960214593576) (lf 1062953972912341004) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9346855575561) (lf 819744752043212816) (lf 7231979464182001549372) (lf 9346855575561)) (node (lf 106114751766673) (lf 8855301933377975222302) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 1004400584444756004) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 6567779561946705330196) (lf 1974385) (lf 1974385))) (node (node (lf 3959644171) (lf 15033720928) (lf 3959644171) (lf 3959644171)) (node (lf 335897) (lf 837764093791649836) (lf 335897) (lf 335897)) (node (lf 1630359) (lf 90169080578056) (lf 1630359) (lf 1630359)) (node (lf 1144050111280365750) (lf 97868346441776) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 57727649128487) (lf 8855301925681393827856) (lf 57727649128487) (lf 57727649128487)) (node (lf 17114341567) (lf 9371873833230728282170) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 765693303332175884) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162383) (lf 8707628904894762926116) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 7010555471708161441828) (lf 90117)) (node (lf 26940786647049) (lf 7600959357463881646096) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325087) (lf 9371954898024021098554) (lf 12819325087) (lf 12819325087)) (node (lf 1013431976714764496) (lf 1062930883167813644) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92919001325703) (lf 3391829) (lf 7674692304856976687146) (lf 92919001325703)) (node (lf 130304812916909) (lf 9371810764144247308312) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035271) (lf 1015884) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 1062963868517138444) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44533509398543) (lf 107212048400400) (lf 7674728343549600366652) (lf 44533509398543)) (node (lf 132503030800529) (lf 7600959365160463040542) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192777) (lf 140751649669156) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 1153011674492731412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671579283) (lf 131952335093872) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399003) (lf 105564659515436) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973385289) (lf 103363220307976) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 127555160834096) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1335443) (lf 3211559) (lf 8781496945983028166692) (lf 1335443)) (node (lf 8560081976655523119240) (lf 116557896908816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744817) (lf 105561438388288) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892515) (lf 2097164) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793767399558) (lf 3490145) (lf 8707664940288851722288) (lf 7379454317793767399558)) (node (lf 16040583345) (lf 131951596797976) (lf 16040583345) (lf 16040583345)) (node (lf 7181279307) (lf 1144030862041382996) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 17181032462) (lf 16040943787) (lf 16040943787))) (node (node (lf 114361021636744) (lf 13087522846) (lf 9003074060844199149628) (lf 114361021636744)) (node (lf 958515) (lf 8265096195010743402526) (lf 958515) (lf 958515)) (node (lf 1080978823360086160) (lf 1098994319501459506) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192074417) (lf 8707709960891962720276) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399822) (lf 83572547584016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 139649520484396) (lf 138001528610987) (lf 138001528610987)) (node (lf 679963) (lf 8707601867903835865096) (lf 679963) (lf 679963)) (node (lf 14093884496544902398014) (lf 130854501072956) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 9003074047650059616292) (lf 13221666949)) (node (lf 15771984011) (lf 7600770210677578252312) (lf 15771984011) (lf 15771984011)) (node (lf 46734143692805) (lf 131954281152576) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443580645) (lf 801734195516096524) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652990688889487364) (lf 3162479) (lf 9002893910262034235440) (lf 9887652990688889487364)) (node (lf 1071961176328683662) (lf 6862963501421172195358) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1695823) (lf 116009617113100) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 8707709957593427836942) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 1144021519950659638) (lf 1153049061109858372) (lf 1237015)) (node (lf 7852040213) (lf 9371783751342576058408) (lf 7852040213) (lf 7852040213)) (node (lf 119311307415701) (lf 1062965524495695952) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107209818288) (lf 114360215797796) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3020234789) (lf 92368640737296) (lf 3020234789) (lf 3020234789)) (node (lf 68723839311917) (lf 12214435894) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056395) (lf 9002803816279254106120) (lf 2056395) (lf 2056395)) (node (lf 141304358904001) (lf 129756331606096) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 8560145025396877279270) (lf 7305658333200028598407)) (node (lf 33538393350157) (lf 7379517368183718068248) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512007) (lf 123158724870216) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 140749434142732) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124972175) (lf 3473789) (lf 7231970451485188653106) (lf 113810124972175)) (node (lf 11879686289) (lf 837756397210255390) (lf 11879686289) (lf 11879686289)) (node (lf 44535523156041) (lf 14161412144) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194347) (lf 103364025614356) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330573011789929414664) (lf 113262784528460) (lf 1153052362329145452) (lf 10330573011789929414664)) (node (lf 1107986125593821334) (lf 123156577386536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974871) (lf 140746615259144) (lf 974871) (lf 974871)) (node (lf 16443654356) (lf 96768432144426) (lf 16443654356) (lf 16443654356))) (node (node (lf 100616656707719) (lf 7084387473004291375120) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705567) (lf 109963645616186) (lf 69823216705567) (lf 69823216705567)) (node (lf 1040479) (lf 1153051256106614792) (lf 1040479) (lf 1040479)) (node (lf 3547567) (lf 6936723459416915230756) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 8707655926492527198244) (lf 1106053)) (node (lf 57727112224777) (lf 9371846788543219826704) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325175) (lf 12483264570) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 11140382732) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3539285) (lf 8560145027595900534826) (lf 92918464454789)) (node (lf 1062946280693907620) (lf 927825091357147160) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455598217) (lf 954876379022393422) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 1071986461069115404) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44533509398537) (lf 819744752580083736) (lf 9002893916859104002108) (lf 44533509398537)) (node (lf 3959873587) (lf 9371846796239801221150) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 140752455024682) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722499121) (lf 6567833605142233874452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12550627467) (lf 17047249022) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949035) (lf 1080958476085723180) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973286937) (lf 127552476479496) (lf 5973286937) (lf 5973286937)) (node (lf 16846250171) (lf 17181311024) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3162411) (lf 8707718976887310499876) (lf 872488965)) (node (lf 10994520700901422022666) (lf 9371954874934276915216) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 140750441922748) (lf 8855365002464456196160) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 801730896981164044) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3309923) (lf 7231970450385677025328) (lf 2885787659)) (node (lf 16040419495) (lf 6862945487022662680606) (lf 16040419495) (lf 16040419495)) (node (lf 59928551710789) (lf 16107143280) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 7674584203072756809742) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 1144006675268616232) (lf 8707746012778725933118) (lf 12013707411)) (node (lf 3422855189) (lf 9371954882630858309662) (lf 3422855189) (lf 3422855189)) (node (lf 696403) (lf 1044951124644003900) (lf 696403) (lf 696403)) (node (lf 141303419347177) (lf 9002947938064399990804) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 999903581552459926) (lf 6862900443329807499280) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9224227824150619963546) (lf 837769594571014198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608356753915930) (lf 6494001586253917896712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358985975) (lf 114361960628286) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1006706695) (lf 3277119) (lf 1153014974235623462) (lf 1006706695)) (node (lf 33538393350187) (lf 9371657641756916432920) (lf 33538393350187) (lf 33538393350187)) (node (lf 125908377215173) (lf 139650862661696) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 801737494051029004) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121270329483268) (lf 3408241) (lf 8781587024572645507120) (lf 9887797121270329483268)) (node (lf 35737416605713) (lf 94568603549726) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929465358) (lf 116012436029452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302050988) (lf 1153025967741452302) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 10268893331) (lf 13087752250) (lf 8707908152260916215888) (lf 10268893331)) (node (lf 4228309031) (lf 7822284270745919422504) (lf 4228309031) (lf 4228309031)) (node (lf 9003002018649834406036) (lf 140753327775852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 134151425392676) (lf 16577896691) (lf 16577896691))) (node (node (lf 774711505958748292) (lf 7600833256674315042832) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12685107373) (lf 123157516910646) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 8560136001704948105224) (lf 1810525) (lf 1810525)) (node (lf 141304291786944) (lf 129757942218856) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 22541666230281) (lf 3375437) (lf 8781695105466144456742) (lf 22541666230281)) (node (lf 59927477723173) (lf 819738703387082776) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 1144024264971616328) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1044938474622779404) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3383707) (lf 1153024870645727282) (lf 13892706443)) (node (lf 16174686377) (lf 102265185058846) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412361) (lf 14161674320) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114734831) (lf 127553281785876) (lf 17114734831) (lf 17114734831))) (node (node (lf 972861642219094152) (lf 13087244364) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 450601) (lf 139649252048936) (lf 450601) (lf 450601)) (node (lf 2023641) (lf 6493893499862860808200) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 107763548586026) (lf 2023543) (lf 2023543))) (node (node (lf 1384489) (lf 8855274904083629555728) (lf 1384489) (lf 1384489)) (node (lf 12953575611) (lf 1008908577555447866) (lf 12953575611) (lf 12953575611)) (node (lf 2089183) (lf 792711602964119564) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 8707610890496253411364) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 6936777502612443775012) (lf 1597573)) (node (lf 97318121824421) (lf 9664299024) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 7822320312737077985344) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 12616957964) (lf 1892581) (lf 1892581))) (node (node (lf 92919001391241) (lf 3359067) (lf 1153049059365027882) (lf 92919001391241)) (node (lf 11879669927) (lf 10201169944) (lf 11879669927) (lf 11879669927)) (node (lf 8560262142083443769540) (lf 9371954909019137376334) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 140753863868428) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059465) (lf 10201096216) (lf 8781587031169715273788) (lf 114908697059465)) (node (lf 837769598262853778) (lf 10603823134) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573265) (lf 1062946276331118640) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488242360368) (lf 1153018271562596372) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14765211796) (lf 6715299469142098378768) (lf 14765211796) (lf 14765211796)) (node (lf 94905178124558541550600218) (lf 113261241024556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 17180983304) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347516) (lf 129754318340146) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 8560226089090658467876) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 9664692240) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 565315) (lf 8265096213702441074752) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 936838887815544844) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3228009) (lf 8781496952580097933360) (lf 13624270987)) (node (lf 12819161231) (lf 7600815249972386922526) (lf 12819161231) (lf 12819161231)) (node (lf 59928820162573) (lf 9127485448) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 7010510423617259749390) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5704458261) (lf 11544059948) (lf 8707908142365311565886) (lf 5704458261)) (node (lf 499733) (lf 10604216350) (lf 499733) (lf 499733)) (node (lf 1728707) (lf 1062965523287736382) (lf 1728707) (lf 1728707)) (node (lf 141303419347121) (lf 1153055654958497812) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 303139) (lf 7600770206279531741200) (lf 303139) (lf 303139)) (node (lf 4362575931) (lf 8265006136212335362102) (lf 4362575931) (lf 4362575931)) (node (lf 1810587) (lf 8707610875103090622472) (lf 1810587) (lf 1810587)) (node (lf 141304358953151) (lf 134153170223166) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 8707655927592038826022) (lf 10134560903)) (node (lf 24741897609229) (lf 92369177608216) (lf 24741897609229) (lf 24741897609229)) (node (lf 954873085387358340) (lf 1080973869248512072) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369543845) (lf 1044931877552914444) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794823) (lf 3252619) (lf 8781695110963702595632) (lf 43432789794823)) (node (lf 62126769446953) (lf 7084369466302363254814) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858267791) (lf 17181696012) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856929871) (lf 1153049057485979662) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671546515) (lf 13087801408) (lf 9003074071839315427408) (lf 10671546515)) (node (lf 135802505322675) (lf 9371810772940340330536) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 666607512983797768) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 97867675353126) (lf 16846315699) (lf 16846315699))) (node (node (lf 1026915284114751620) (lf 9371720687753653223440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356244535) (lf 139650191573046) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 7674701293364533772296) (lf 6241820749) (lf 6241820749)) (node (lf 141303352131776) (lf 130857722298476) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 79790579942186610048679940) (lf 3539277) (lf 6936768498711723900970) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 9371783742546483036184) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 113258019799116) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 140750105313292) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892837519) (lf 3506559) (lf 9003074055346641010738) (lf 13892837519)) (node (lf 106114751766697) (lf 7600923336363444011038) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412305) (lf 950356289404665892) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718439) (lf 17181081620) (lf 17114718439) (lf 17114718439))) (node (node (lf 118757524668552) (lf 14228676692) (lf 118757524668552) (lf 118757524668552)) (node (lf 3691323417) (lf 8855256905078282829868) (lf 3691323417) (lf 3691323417)) (node (lf 1728663) (lf 81372987424776) (lf 1728663) (lf 1728663)) (node (lf 17114783975) (lf 130853293113386) (lf 17114783975) (lf 17114783975))) (node (node (lf 57727112241189) (lf 864770298393133072) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691372703) (lf 1144016568389828666) (lf 106115691372703) (lf 106115691372703)) (node (lf 12986944728738600517712) (lf 1062927584632881164) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 6936741473815424745508) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 7010609514903689986084) (lf 1597575)) (node (lf 128104984289445) (lf 8855364976076177129488) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362575921) (lf 927847081589702720) (lf 4362575921) (lf 4362575921)) (node (lf 1876131) (lf 15570108428) (lf 1876131) (lf 1876131))) (node (node (lf 6198790635083801870468) (lf 3375457) (lf 6936777509209513541680) (lf 6198790635083801870468)) (node (lf 12819243175) (lf 116558433779736) (lf 12819243175) (lf 12819243175)) (node (lf 8560262142083443769480) (lf 123159530176596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 114358739402766) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358941237384) (lf 819744752982736926) (lf 8781695117560772362300) (lf 114358941237384)) (node (lf 8929061901273685835922) (lf 8855364983772758523934) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178546321) (lf 950367285460631602) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107217) (lf 1153019371074240532) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14765490324) (lf 684626313297985552) (lf 14765490324) (lf 14765490324)) (node (lf 138001394393267) (lf 123156845821996) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007709) (lf 6936714436824497684488) (lf 1007709) (lf 1007709)) (node (lf 14020088509751603462204) (lf 107764756545596) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 1153035864822644772) (lf 10000343173)) (node (lf 102815948431499) (lf 6862900447727854010392) (lf 102815948431499) (lf 102815948431499)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1098968476816801804) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740152582155) (lf 3195245) (lf 9002866888664269963312) (lf 24740152582155)) (node (lf 1071961176731369638) (lf 92369580261406) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344237589254090412032012) (lf 116008409006092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 1153018271159943182) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295441557) (lf 12215148598) (lf 1153052359242137662) (lf 14295441557)) (node (lf 958485) (lf 100066832859176) (lf 958485) (lf 958485)) (node (lf 64327135043605) (lf 1062957271447396420) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 97867541135396) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1368227) (lf 711647914283483152) (lf 1368227) (lf 1368227)) (node (lf 8389107771) (lf 900819986133090358) (lf 8389107771) (lf 8389107771)) (node (lf 1826971) (lf 1153014972222357512) (lf 1826971) (lf 1826971)) (node (lf 9445881521099197104318) (lf 129755526299716) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 8560136018197622521894) (lf 11208351879)) (node (lf 59926403964941) (lf 6862963498122637312024) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630279) (lf 9371873840927309676616) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 140749299908620) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956875) (lf 3375485) (lf 1153051258790969392) (lf 9731956875)) (node (lf 11216124835161333661736) (lf 819742001921966110) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8781650092566125297806) (lf 1044951121959649300) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 90169885884436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282159239) (lf 927851487487967304) (lf 8781713156148537688168) (lf 12282159239)) (node (lf 135802505322663) (lf 1144006672785178664) (lf 135802505322663) (lf 135802505322663)) (node (lf 679959) (lf 846751500762972168) (lf 679959) (lf 679959)) (node (lf 8389566565) (lf 127554489745446) (lf 8389566565) (lf 8389566565))) (node (node (lf 88859811120682653817520134) (lf 7600878292670588829712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956087) (lf 8855301948771138011194) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 8707800026287440527368) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 17181818990) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605869320014209028) (lf 3457359) (lf 6936777505910978658346) (lf 79791760605869320014209028)) (node (lf 130303739125925) (lf 7822284261949826400280) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485877768) (lf 15033172044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404873) (lf 1071961172301299724) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175854093) (lf 107212048007184) (lf 8560145037491505184828) (lf 26939175854093)) (node (lf 132504104607917) (lf 105563719991326) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388905489) (lf 1062965521542905892) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 6936714443421567451156) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302683) (lf 15033983072) (lf 1302683) (lf 1302683)) (node (lf 4362412057) (lf 7600896322462261133356) (lf 4362412057) (lf 4362412057)) (node (lf 2023575) (lf 91268592222216) (lf 2023575) (lf 2023575)) (node (lf 2056315) (lf 103365904662576) (lf 2056315) (lf 2056315))) (node (node (lf 2751782921) (lf 105562780467216) (lf 2751782921) (lf 2751782921)) (node (lf 140200686117023) (lf 116560715481146) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709890961617) (lf 792714901499052044) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293455) (lf 9002776810074652622884) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 7231916400593078714404) (lf 90119)) (node (lf 57727649128485) (lf 8265042144118633463824) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325179) (lf 131953878499386) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564942040) (lf 1098959680723648524) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187370119) (lf 3424597) (lf 8560136020396645777450) (lf 110511187370119)) (node (lf 130304812884133) (lf 900803493458673688) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614601) (lf 17046683724) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 140751447654412) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175837705) (lf 734173610880778264) (lf 8560172059089269456956) (lf 26939175837705)) (node (lf 132504104607889) (lf 8265042151815214858270) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750363153) (lf 140752454975524) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 6494019607249497178132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671579275) (lf 131954482577520) (lf 10671579275) (lf 10671579275)) (node (lf 33539064487979) (lf 8855337969871575646252) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 104462731952136) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 129754184122416) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597587) (lf 3227943) (lf 9002857874867945439268) (lf 1597587)) (node (lf 1044931881915957384) (lf 8855446040869469945872) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 141300197728433) (lf 1144019866924712000) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 747687700647411724) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399556) (lf 3514795) (lf 9002812845468741419056) (lf 7379454317793767399556)) (node (lf 16040468623) (lf 1080947481775046680) (lf 16040468623) (lf 16040468623)) (node (lf 15772278987) (lf 131956428636256) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 6125057700878335901710) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 89620801880094) (lf 1153051259596275772) (lf 3422724115)) (node (lf 4094058533) (lf 116558836432926) (lf 4094058533) (lf 4094058533)) (node (lf 1080987069898670224) (lf 1099000916571226162) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419363537) (lf 9002857866071852417044) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10551960982613777367054) (lf 6198817656675055681552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7010609527555859234970) (lf 1144008871808827436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007691) (lf 8781388844198808289288) (lf 1007691) (lf 1007691)) (node (lf 14093884496544365527102) (lf 134153036005436) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 1153051257985663012) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 8264852997332330070040) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681079912863791333380) (lf 1080969472007602240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 846770192460890124) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 1153029268558086192) (lf 9887797105876965343236)) (node (lf 1450033) (lf 774706002426953758) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 116010422517772) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957302051044) (lf 1153024868229808142) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 2080579607) (lf 107214866579514) (lf 1153051260133146692) (lf 2080579607)) (node (lf 1499191) (lf 7379562412976084877352) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 140751650029648) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464106941382832) (lf 127554355527716) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 88255274378863047984037892) (lf 6715389541134645952528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107757) (lf 100063880249398) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 1153019370268934152) (lf 1663131) (lf 1663131)) (node (lf 141304358772929) (lf 130855843250256) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122313) (lf 3408201) (lf 1153025969352065062) (lf 1122313)) (node (lf 59927477755949) (lf 819738700165857304) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503843527) (lf 131954818023496) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 855787287454646284) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892722831) (lf 3506557) (lf 8560136024794692288562) (lf 13892722831)) (node (lf 16174686381) (lf 7600896314765679738910) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412365) (lf 12617146428) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058063) (lf 104463537258516) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84122774184073) (lf 123156241842252) (lf 1153055660864077932) (lf 84122774184073)) (node (lf 1107989974220062870) (lf 131952670539816) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038938879508502) (lf 5460875831733246869512) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134706416615636) (lf 97867943788586) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 15503646887) (lf 837748700628860944) (lf 15503646887) (lf 15503646887)) (node (lf 69823216672799) (lf 900822188377571386) (lf 69823216672799) (lf 69823216672799)) (node (lf 778271) (lf 1153055654153191432) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 7010510435711887654948) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 8781442902787499622436) (lf 1138821)) (node (lf 7046832169) (lf 927820693310636048) (lf 7046832169) (lf 7046832169)) (node (lf 140200551833759) (lf 139650460008506) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 11408850956) (lf 876645) (lf 876645))) (node (node (lf 110510650499205) (lf 3359063) (lf 8707718980185845383210) (lf 110510650499205)) (node (lf 1062952877965025450) (lf 954846689524023320) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 128106595131529) (lf 8855446074954330406990) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 1099008059235991564) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10035389090457605750796) (lf 864780748853870616) (lf 1153029269363392572) (lf 10035389090457605750796)) (node (lf 133603213631667) (lf 927828389892030494) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595529) (lf 1004400585250062384) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 6936768486617095995412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684845205) (lf 139648916504700) (lf 12684845205) (lf 12684845205)) (node (lf 94902964506261946789871642) (lf 11543347244) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272277) (lf 129751499767816) (lf 15101272277) (lf 15101272277)) (node (lf 1144052310303654074) (lf 103366038880306) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 1153025969217847332) (lf 1409359877)) (node (lf 10994736881380184383522) (lf 131951059927056) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 140750441922736) (lf 113262583201856) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990819) (lf 846766893925957644) (lf 1990819) (lf 1990819))) (node (node (lf 2885804043) (lf 3342691) (lf 7674692308155511570480) (lf 2885804043)) (node (lf 12819193999) (lf 7084306415907579953182) (lf 12819193999) (lf 12819193999)) (node (lf 42336231399437) (lf 139654083887216) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662989) (lf 8707601871202370748430) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 1153029269497610302) (lf 12013723795)) (node (lf 7852154917) (lf 131951999451166) (lf 7852154917) (lf 7852154917)) (node (lf 942163) (lf 1062965523153518652) (lf 942163) (lf 942163)) (node (lf 132507057856721) (lf 1153035863748902932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999903581552459918) (lf 7084261372214724771856) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224218816401005428890) (lf 9371783759039157452854) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810643) (lf 6936723444023752441864) (lf 1810643) (lf 1810643)) (node (lf 141304358985967) (lf 127556100358206) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 6936768496512700645414) (lf 2617319431)) (node (lf 26941055131661) (lf 6862945483724127797272) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111478853765) (lf 1144019866925105216) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 846773490995822604) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3457393) (lf 9002947953457562779696) (lf 1171471)) (node (lf 62126769446957) (lf 774706005648179230) (lf 62126769446957) (lf 62126769446957)) (node (lf 100949364644900102929432590) (lf 129756532932620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307833233580) (lf 1153029266276384782) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671562903) (lf 102265521143866) (lf 8781695128555888640080) (lf 10671562903)) (node (lf 34638307680295) (lf 8265006128515753967656) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 140753327874156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 17181212708) (lf 16846332147) (lf 16846332147))) (node (node (lf 1026915284316102818) (lf 8855211853688846254096) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953559213) (lf 1008906380411404342) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 8707709954294892953608) (lf 6510321749) (lf 6510321749)) (node (lf 141304291655872) (lf 130857453863016) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 1153049059096592422) (lf 40133852274697)) (node (lf 59926403915789) (lf 7084387477402337886232) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 1008919572671742028) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 1062952873400696844) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671480967) (lf 3408255) (lf 8707718984583891894322) (lf 10671480967)) (node (lf 12953460881) (lf 837756400431480862) (lf 12953460881) (lf 12953460881)) (node (lf 62127843434569) (lf 15839420524) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 129752305074196) (lf 16175194319) (lf 16175194319))) (node (node (lf 118757524684948) (lf 13826023502) (lf 118757524684948) (lf 118757524684948)) (node (lf 450585) (lf 1144006672785571880) (lf 450585) (lf 450585)) (node (lf 1777815) (lf 6567680476157833232392) (lf 1777815) (lf 1777815)) (node (lf 8523800631) (lf 114360618450986) (lf 8523800631) (lf 8523800631))) (node (node (lf 26940786663461) (lf 102264245534736) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405471) (lf 1080966172667117626) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 846754799297871884) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 8781397866791225835556) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8707664933691781955620) (lf 1138823)) (node (lf 92919941079177) (lf 79173159321616) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592317) (lf 8265042170506912530496) (lf 4362592317) (lf 4362592317)) (node (lf 1925349) (lf 12751192076) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3391835) (lf 9003074050948594499626) (lf 110511187435657)) (node (lf 12819243179) (lf 83571205832728) (lf 12819243179) (lf 12819243179)) (node (lf 7969930299079227113608) (lf 131955220676686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 90169483231246) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559503) (lf 13087473688) (lf 9002947960054632546364) (lf 114910844559503)) (node (lf 1089973376620322978) (lf 86869740716062) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595473) (lf 1098994319367241776) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312604388730732592) (lf 6936777493816350752788) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 120958896783508) (lf 6862873421732043227152) (lf 120958896783508) (lf 120958896783508)) (node (lf 105016045559987) (lf 927836089560449068) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272217) (lf 6125057697579801018376) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675216444) (lf 134152364916786) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 8707800041680603316260) (lf 4630618117)) (node (lf 12550774955) (lf 139647641436176) (lf 12550774955) (lf 12550774955)) (node (lf 1614019) (lf 8855392024062220468288) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1044925280483049484) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3309929) (lf 9002857881465015205936) (lf 11476885643)) (node (lf 16040386703) (lf 7822176178857304195102) (lf 16040386703) (lf 16040386703)) (node (lf 51132458639373) (lf 14161084424) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792429645) (lf 1153014972625010702) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268876947) (lf 13087637548) (lf 1153049060707205182) (lf 10268876947)) (node (lf 958525) (lf 139648580960286) (lf 958525) (lf 958525)) (node (lf 1990867) (lf 1071972722542493758) (lf 1990867) (lf 1990867)) (node (lf 132507057660081) (lf 91270471270436) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 319523) (lf 8264852992934283558928) (lf 319523) (lf 319523)) (node (lf 35738222026797) (lf 105565330604086) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827027) (lf 8781397851398063046664) (lf 1827027) (lf 1827027)) (node (lf 141304358887615) (lf 17181425726) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 1153018272770555942) (lf 11208302727)) (node (lf 59926403964965) (lf 756688308603781144) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026930679425286276) (lf 13422395464) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 1062946276330831884) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961376916589078724614) (lf 3449251) (lf 1153049059767681072) (lf 9961376916589078724614)) (node (lf 62125695639569) (lf 7600878300367170224158) (lf 62125695639569) (lf 62125695639569)) (node (lf 131405666967695) (lf 950350790772703252) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856897103) (lf 8781713106670514438158) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12282159251) (lf 105564056027200) (lf 1153051260938453072) (lf 12282159251)) (node (lf 100617327796375) (lf 109962437656616) (lf 100617327796375) (lf 100617327796375)) (node (lf 729111) (lf 9126903816) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 103365233573926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10846928731713944436742) (lf 6863008529720864587792) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 35738356244511) (lf 864793388137316410) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 8560145008904202862600) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 134156257230956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 8707655929791062081578) (lf 79791760605864921497911300)) (node (lf 103915728511147) (lf 7379562404179991855128) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729796874249) (lf 1144027563506122828) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 936853181466918924) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 1153051258925187122) (lf 7600770206283894702214)) (node (lf 97318390276241) (lf 7822284265248361283614) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843434513) (lf 1004399484933111844) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718415) (lf 6272631656766815633428) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269787) (lf 116561319788628) (lf 1269787) (lf 1269787)) (node (lf 532521) (lf 100067101294636) (lf 532521) (lf 532521)) (node (lf 1826967) (lf 6272559592575707807752) (lf 1826967) (lf 1826967)) (node (lf 17114783927) (lf 134151828045866) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288670247) (lf 7600923328666862616592) (lf 3288670247) (lf 3288670247)) (node (lf 140200686117047) (lf 8265069188806141919290) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348696) (lf 9932275724) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293453) (lf 7674611236765148987428) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 7674692301558441803812) (lf 1204363)) (node (lf 128104447385737) (lf 113259361976336) (lf 128104447385737) (lf 128104447385737)) (node (lf 1441187619047702576) (lf 1008911876090331200) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 15838576652) (lf 1925351) (lf 1925351))) (node (node (lf 7379382255801213173892) (lf 3408225) (lf 7010564485504485965872) (lf 7379382255801213173892)) (node (lf 11879637135) (lf 954846692208443416) (lf 11879637135) (lf 11879637135)) (node (lf 8560262142083443753096) (lf 131955623329876) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 129751902421006) (lf 16846266603) (lf 16846266603))) (node (node (lf 936845489248256136) (lf 878301993499017246) (lf 9003056046445689634876) (lf 936845489248256136)) (node (lf 499763) (lf 113260301500446) (lf 499763) (lf 499763)) (node (lf 132506252353681) (lf 1044951123972915250) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107185) (lf 7010609506107596963860) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 7600743184681767469072) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 131952938975276) (lf 103916399583387) (lf 103916399583387)) (node (lf 761883) (lf 7010501413119470108680) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 114361826410556) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 8707908128071660404772) (lf 11074084997)) (node (lf 129205167038635) (lf 7084261376612771282968) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734412161093) (lf 123158187999296) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 140748494503948) (lf 7852564549) (lf 7852564549))) (node (node (lf 42332338626571) (lf 3244397) (lf 1153025970023153712) (lf 42332338626571)) (node (lf 1071953479747289230) (lf 756691607138664478) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344827885064449117683724) (lf 1728524) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824868412175078228012) (lf 7231970431693979353102) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108257235077) (lf 13087719478) (lf 1153055657777070142) (lf 117108257235077)) (node (lf 4093943829) (lf 9371765736944066543656) (lf 4093943829) (lf 4093943829)) (node (lf 102762974726248130400632900) (lf 1062965523690389572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419117745) (lf 103365099356196) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1400995) (lf 9371657637358869921808) (lf 1400995) (lf 1400995)) (node (lf 68723570860077) (lf 8265042165009354391606) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728715) (lf 6936768480020026228744) (lf 1728715) (lf 1728715)) (node (lf 9445881518900173848766) (lf 134153572876356) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 8707709970787567370278) (lf 13355835527)) (node (lf 33538393350181) (lf 7600833261072361553944) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302198343) (lf 116561655005256) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 936846584397053964) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 3391869) (lf 1153052358302613552) (lf 87420906365063)) (node (lf 11216124826914660876304) (lf 9371765731446508404766) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125265038) (lf 1062965520469164052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541573222) (lf 93468420816916) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 6715326495144419672198) (lf 13423108168) (lf 1153051262549065832) (lf 6715326495144419672198)) (node (lf 855784546461073558) (lf 113260972589096) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778263) (lf 855758700151930888) (lf 778263) (lf 778263)) (node (lf 8389566549) (lf 129753513033766) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282306727) (lf 8264961079325340647440) (lf 12282306727) (lf 12282306727)) (node (lf 69823350956063) (lf 105565599039546) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810645) (lf 1153035862943596552) (lf 1810645) (lf 1810645)) (node (lf 3326211) (lf 17181868148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 84122371432583) (lf 3490127) (lf 8707664936990316838954) (lf 84122371432583)) (node (lf 130304812884139) (lf 8265006119719660945432) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754527527676485861384) (lf 123153624596556) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404841) (lf 140750239547404) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44531361898509) (lf 10939924496) (lf 8707718990081450033212) (lf 44531361898509)) (node (lf 132503030833297) (lf 864777998195752990) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 1062972118612672548) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 7674584206371291693076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269907) (lf 123156242071648) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 8855274919476792344620) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 93467615510536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523849851) (lf 104465416306736) (lf 8523849851) (lf 8523849851))) (node (node (lf 7046766631) (lf 864770301614358544) (lf 7046766631) (lf 7046766631)) (node (lf 12819325111) (lf 954865383906115642) (lf 12819325111) (lf 12819325111)) (node (lf 141302345474257) (lf 801722100888010764) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326223) (lf 1153014974101405732) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548871) (lf 3408153) (lf 7674638258362913259556) (lf 548871)) (node (lf 2751766537) (lf 8855337954478412857360) (lf 2751766537) (lf 2751766537)) (node (lf 140200551866527) (lf 1080966173472718906) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214564942032) (lf 140747420631052) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110512261111943) (lf 3473749) (lf 8707709972986590625834) (lf 110512261111943)) (node (lf 846773498580123812) (lf 8265042148516679974936) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119311039013061) (lf 8265096221399022469198) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110461640) (lf 1062977062656868364) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361882121) (lf 774708756306296856) (lf 8707746011679214305340) (lf 44531361882121)) (node (lf 8855301943827363070096) (lf 8855337962174994251806) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62127843385361) (lf 950362886608748582) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 8707628896098669903892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550660251) (lf 1335420) (lf 12550660251) (lf 12550660251)) (node (lf 33539064487963) (lf 109962706092076) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288969) (lf 107761266884616) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 130853695766576) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 1153024869706203172) (lf 7158066364012550996100)) (node (lf 1044931881915941000) (lf 123154966773776) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 106115624304816) (lf 7822347334334842257472) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925315) (lf 765702099425329164) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3539297) (lf 1153019372953288752) (lf 1138699)) (node (lf 12819194023) (lf 10201563160) (lf 12819194023) (lf 12819194023)) (node (lf 13893197963) (lf 15033401440) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 6936714440123032567822) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 837761900606865448) (lf 1153052359107919932) (lf 10134659219)) (node (lf 4094058517) (lf 123155906297886) (lf 4094058517) (lf 4094058517)) (node (lf 8855446076609906933904) (lf 140751649783858) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419363505) (lf 1153024868632461332) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86441664369572064459407374) (lf 6346391609265000529936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029098) (lf 7084387493895012302902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 614427) (lf 1153011673687425032) (lf 614427) (lf 614427)) (node (lf 14093884494345342271550) (lf 17181409340) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 882795696851320965) (lf 3522875) (lf 1153055656032239652) (lf 882795696851320965)) (node (lf 1417261) (lf 86871619387416) (lf 1417261) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 9372026958916594040896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1062942977795899404) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270329483274) (lf 3342703) (lf 8560226095687728234544) (lf 9887797121270329483274)) (node (lf 35737416605737) (lf 7600833264370896437278) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929465414) (lf 116011093688332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152620) (lf 7674701296663068655630) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3691192343) (lf 954870335869190202) (lf 1153052359644790852) (lf 3691192343)) (node (lf 4228309043) (lf 864783492532666408) (lf 4228309043) (lf 4228309043)) (node (lf 9003002018649834406084) (lf 1062977062656868435) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818463007429755056) (lf 129753378816036) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 95119098552453) (lf 6862963493724590800912) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557187757) (lf 113261912113206) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056347) (lf 7231970428395444469768) (lf 2056347) (lf 2056347)) (node (lf 141303419248833) (lf 134154378182736) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 1153029267886997542) (lf 13745036271623)) (node (lf 59926672416781) (lf 7600878297068635340824) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893165191) (lf 13422788680) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 882808885621522444) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 3539325) (lf 8707709977384637136946) (lf 10671480971)) (node (lf 12953460905) (lf 8264979101420431556638) (lf 12953460905) (lf 12953460905)) (node (lf 62127843434573) (lf 14161510460) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 107762072190996) (lf 16175194343) (lf 16175194343))) (node (node (lf 119307280490633) (lf 131954482479180) (lf 1153055660998295662) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 9372026945722454507560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 78074452492296) (lf 1777875) (lf 1777875)) (node (lf 134706416615636) (lf 103365502009386) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 127005875298439) (lf 7600896307069098344464) (lf 127005875298439) (lf 127005875298439)) (node (lf 11732696719620923932726) (lf 9371846811632964010042) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1843423) (lf 9529573388) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 7674593222366639472676) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 9002803831672416895012) (lf 1204357)) (node (lf 57727649128457) (lf 1008885487811264528) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114325151) (lf 900825483691229248) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 11811553292) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3424599) (lf 1153029268155433002) (lf 92919001325701)) (node (lf 1062952877763674276) (lf 1008889885857775640) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668971721) (lf 123159127523406) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080992019110232232) (lf 140753326931980) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10035389090457605750792) (lf 10200834072) (lf 8560226102284798001212) (lf 10035389090457605750792)) (node (lf 133602945163411) (lf 1008893184392658974) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858284177) (lf 846773492539424816) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488510992464) (lf 8707655917696434176020) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14832607381) (lf 139651063988348) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124558541550665770) (lf 1144008871808434220) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 130851011411976) (lf 14564368585) (lf 14564368585)) (node (lf 68727329366077) (lf 104465550524466) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 8781532974780047196196) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 1080943083728535568) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 140750441906352) (lf 927847084676726848) (lf 140750441906352) (lf 140750441906352)) (node (lf 8929278100447367282850) (lf 855774093314916364) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3178857) (lf 8560136023695180660784) (lf 10403045515)) (node (lf 16040583339) (lf 7379454321087469649950) (lf 16040583339) (lf 16040583339)) (node (lf 59928820162629) (lf 17046683772) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 8781388847497343172622) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 107213927055404) (lf 8707800055974254477374) (lf 1220629)) (node (lf 7852154901) (lf 1080950780309930014) (lf 7852154901) (lf 7852154901)) (node (lf 679955) (lf 1098994320172548156) (lf 679955) (lf 679955)) (node (lf 132507057856689) (lf 9003074038853966594068) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 999903581552427150) (lf 7379409277394614468624) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9224227823600260169882) (lf 864791189114060854) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 7010510420318724866056) (lf 1810635) (lf 1810635)) (node (lf 141304358985919) (lf 129755123646526) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 7674638259462424887334) (lf 2617368583)) (node (lf 59926672416811) (lf 7084306412609045069848) (lf 59926672416811) (lf 59926672416811)) (node (lf 125907571875973) (lf 927851479636213832) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 882802288551657484) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 3482023) (lf 1153035865627951152) (lf 43432789811215)) (node (lf 62125695672337) (lf 9371720695450234617886) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644899552838074382) (lf 134154579509260) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957302001836) (lf 8707800029585975410702) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 10268893319) (lf 107214866972730) (lf 1153049061915164752) (lf 10268893319)) (node (lf 105015642841255) (lf 105564391079976) (lf 105015642841255) (lf 105015642841255)) (node (lf 729171) (lf 140753864646772) (lf 729171) (lf 729171)) (node (lf 16443662515) (lf 93469628776486) (lf 16443662515) (lf 16443662515))) (node (node (lf 8412490009117514285188) (lf 94567664025616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105565801365676) (lf 131953610063926) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321741) (lf 8781496930589865377800) (lf 6510321741) (lf 6510321741)) (node (lf 1157564758318907584) (lf 134155988795496) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 40134926016521) (lf 3457357) (lf 1153051258119880742) (lf 40134926016521)) (node (lf 59927477723149) (lf 102264782405656) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 1080977167783411788) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 1071960072789655564) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 113810124955783) (lf 3441023) (lf 1153025970157371442) (lf 113810124955783)) (node (lf 16174817457) (lf 9371783745845017919518) (lf 16174817457) (lf 16174817457)) (node (lf 44535523123217) (lf 2097235) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718443) (lf 130851816718356) (lf 17114718443) (lf 17114718443))) (node (node (lf 972861642219094152) (lf 113260637421646) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362526761) (lf 6863008545114027376684) (lf 4362526761) (lf 4362526761)) (node (lf 1728711) (lf 6936615357632695353352) (lf 1728711) (lf 1728711)) (node (lf 17114783987) (lf 127554758180906) (lf 17114783987) (lf 17114783987))) (node (node (lf 2751782949) (lf 837748703850086416) (lf 2751782949) (lf 2751782949)) (node (lf 140200686117051) (lf 12482871354) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 855761998686830604) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 6494019616045590200356) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 9002812838871671652388) (lf 1204359)) (node (lf 128104447402149) (lf 1143993478645645328) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356260913) (lf 8855337980866691924032) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990885) (lf 13153894412) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3490139) (lf 1153051258388316202) (lf 110512261177481)) (node (lf 11879669903) (lf 113259898847256) (lf 11879669903) (lf 11879669903)) (node (lf 8560226109437932765320) (lf 13825441870) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 96766553096206) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559497) (lf 89620399226904) (lf 1153035866433257532) (lf 114910844559497)) (node (lf 1089971177395601554) (lf 1144001175227039774) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353737) (lf 140751649767472) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 8707664924895688933396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14765490330) (lf 7084234350616960499728) (lf 14765490330) (lf 14765490330)) (node (lf 105016045559979) (lf 9371873825534146887724) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564270233) (lf 6272631650169745866760) (lf 14564270233) (lf 14564270233)) (node (lf 14020088513050138345532) (lf 17181327410) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 8781587017975575740452) (lf 4630683653)) (node (lf 11611234443) (lf 6198817661073102192664) (lf 11611234443) (lf 11611234443)) (node (lf 1630403) (lf 116561118134336) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1062939679260966924) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3342697) (lf 1153024870511509552) (lf 13624500363)) (node (lf 16040583311) (lf 8264898036627138740254) (lf 16040583311) (lf 16040583311)) (node (lf 59928551661581) (lf 950357387037261832) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 6936768483318561112078) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295408787) (lf 107213927448620) (lf 9003074061943710777406) (lf 14295408787)) (node (lf 303125) (lf 94569274638376) (lf 303125) (lf 303125)) (node (lf 1728659) (lf 936856480203276356) (lf 1728659) (lf 1728659)) (node (lf 141303419314385) (lf 93469494558756) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 352291) (lf 8855148803294062952464) (lf 352291) (lf 352291)) (node (lf 68723839311931) (lf 864791192335286326) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827019) (lf 6936741458422261956616) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 114362363281476) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 7231970444888118886438) (lf 13355786375)) (node (lf 33538124898317) (lf 9371702677753190219800) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412670170696942895236) (lf 8265069196502723313736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 1071953475719790604) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961593089371192508422) (lf 3187075) (lf 8781713125362212110384) (lf 9961593089371192508422)) (node (lf 62126769446929) (lf 8264961087021922041886) (lf 62126769446929) (lf 62126769446929)) (node (lf 8781650092566125297862) (lf 950356288330924052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 1153051256509267982) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546503) (lf 107215269625920) (lf 1153052360450097232) (lf 10671546503)) (node (lf 135801968418983) (lf 9371846801737359360040) (lf 135801968418983) (lf 135801968418983)) (node (lf 680007) (lf 738665108095467528) (lf 680007) (lf 680007)) (node (lf 2007157) (lf 107763280150566) (lf 2007157) (lf 2007157))) (node (node (lf 10847144912192706764834) (lf 7084369458605781860368) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 69823350956091) (lf 7600923351756606799930) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369933) (lf 1153025967338799112) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 17181802604) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605869319544422404) (lf 3408207) (lf 9002803834970951778346) (lf 79791760605869319544422404)) (node (lf 130304007577771) (lf 864774696439644184) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877828) (lf 14227767372) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960348811304) (lf 1044939574134423564) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1187857) (lf 1597475) (lf 1153055656971763762) (lf 1187857)) (node (lf 132503030833321) (lf 8265006123018195828766) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750395977) (lf 950357388916310052) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 6493992585651732906004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3959676955) (lf 1144030864524427348) (lf 3959676955) (lf 3959676955)) (node (lf 532505) (lf 7379535393577343860780) (lf 532505) (lf 532505)) (node (lf 2023623) (lf 1153002877594271752) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 17181261866) (lf 16577781943) (lf 16577781943))) (node (node (lf 26940786663433) (lf 8265006115321614434320) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575583) (lf 113262180548666) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 738671705165299724) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326221) (lf 8560054952304818077732) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 8560136017098110894116) (lf 1335435)) (node (lf 792726454291169416) (lf 927820696397660176) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115691421873) (lf 1080969471202000960) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990887) (lf 15972810764) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3440993) (lf 7231925414389403238448) (lf 7379454313395251101828)) (node (lf 16040468647) (lf 8855446045267516456984) (lf 16040468647) (lf 16040468647)) (node (lf 1663051) (lf 14228095060) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 130851414065166) (lf 15906726091) (lf 15906726091))) (node (node (lf 114361021636750) (lf 837759151492251678) (lf 1153049060572987452) (lf 114361021636750)) (node (lf 417829) (lf 927828392979054622) (lf 417829) (lf 417829)) (node (lf 1080987069898670280) (lf 1062965522482430002) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363561) (lf 7231970434992514236436) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960965571011592206) (lf 8264825971336519286800) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001394393259) (lf 1080958476891324460) (lf 138001394393259) (lf 138001394393259)) (node (lf 680011) (lf 7231862342004387381256) (lf 680011) (lf 680011)) (node (lf 69826975227967) (lf 127555966140476) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 13221568645) (lf 3326257) (lf 8781695104366632828964) (lf 13221568645)) (node (lf 12550758539) (lf 7379409281792660979736) (lf 12550758539) (lf 12550758539)) (node (lf 55530505183301) (lf 1008911877969543232) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778560549) (lf 846767993437601804) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626565) (lf 3309933) (lf 7674728336952530599984) (lf 42332338626565)) (node (lf 1071961176731369614) (lf 9371702681051725103134) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100344827939109294114947084) (lf 116009482878988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623227781164) (lf 7674692289463813898254) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14295408773) (lf 100066497888310) (lf 8707800059272789360708) (lf 14295408773)) (node (lf 7852236837) (lf 7084387486198430908456) (lf 7852236837) (lf 7852236837)) (node (lf 102762089264516544363790356) (lf 1098994320709419076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014896) (lf 104464611000356) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1466531) (lf 7084306408210998558736) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 109963377180726) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 8560081958509419560968) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 17181474884) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 8781496947082539794470) (lf 11208417415)) (node (lf 26941055082509) (lf 94568200896536) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893181639) (lf 954873080487510088) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 1062947375842476044) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956871) (lf 3416479) (lf 1153055656837546032) (lf 9731956871)) (node (lf 11879686313) (lf 7084387480700872769566) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 140751649538068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 96766955749396) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1253401) (lf 13423370312) (lf 1153052362060709992) (lf 1253401)) (node (lf 1107989974220161190) (lf 927833890537193512) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974919) (lf 882780298318807048) (lf 974919) (lf 974919)) (node (lf 134706416615636) (lf 134151559610406) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 11342766215) (lf 100065222246416) (lf 11342766215) (lf 11342766215)) (node (lf 34638576148511) (lf 864793391358541882) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 8781695088973470040072) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 6272640672762163413028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454791) (lf 3539279) (lf 1153019372550635562) (lf 92918464454791)) (node (lf 103915728511141) (lf 105563317338136) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614661) (lf 1144037459110920268) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 1062957271447273484) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854089) (lf 13087408144) (lf 9002866895261339729980) (lf 26939175854089)) (node (lf 106114751733905) (lf 9371810767442782191646) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750395921) (lf 1098994318561935396) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946225) (lf 8707601874500905631764) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269899) (lf 16107462768) (lf 1269899) (lf 1269899)) (node (lf 34638710399027) (lf 102266124582956) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777753) (lf 96766150443016) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 107763951239216) (lf 8389615675) (lf 8389615675))) (node (node (lf 57727112241161) (lf 9371810759746200797200) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911309471) (lf 123157785346106) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345441489) (lf 846758097832804364) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375377) (lf 6567833613938326896676) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p31589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5642049176a58f01b46bf52c581ce009a961c51509b94b063be927aa57f01b40b15295887a3eda451c5ed07da45f2406c84f10a623ac452880d11464a540d05275a4ea051445381a1102f215c40b52bd9f4a0ce479e52bb913e202646a8808a573176c2a552b7827e039c0768137004d237646f88dd0f2d4ad6427885311d6229440688a3034216742fa52b18bda4ac2959c5051f914ac6201917ca55f17b4367c4030d9d4ab62f583fb0356171c3dc52ab8bd60fec8bb528b8f0a1e0c31747558a6a1e0c3aa4815902a4a2c20e52a98bd61e1c20387be8a9714c42a552a78292498a952c5d10bbe213c44d88db083a17dc3858796a547106c7be52a182b245da2a3c5310a8d4a7e45288a2a53b04ac189529b828a498a94cc5eb081e1bac3de40a588c615f2051c0a30016029294bc787079d4a562aa85f48de71bbc379862ea5271dfc1db8794a4b70f0492d52518bc649421f9c5ed07e605640d5529187761e52928c5f5113623ac40688e924a149c62f1927081bb055c06e528f830a03640d4528d8bb60652945c8a510a5494e1e092489107494c44152898efa45e493d928791364a1647588e8a507178c3b683db0f454a0644d9178a4ff04ec0ca527d8666058a93dc5e30eda0f943d15279848218ba93bc3ff02b245f293ac5890be949ce1ee85e524e31744924925711ba154c46f889d0be949be0bb877f0bca052418583df0722210c46f880f034149b63b683db24ad49ae09c8135004d49a622f849aa4cf46443ca526591be2372931c5e507aa05dc0d05261911222944728794a4bf11f492ec88310cb237c432525b8f2a46448bc488591aa221292cc52b0b0215048c99178a4af178c3be92490f46495646e925391be23b2403c88311be201a928c1a10ac61e8a927c4050f7149360a6816ca323464446e524b914a2052924c77d0f291b3e0a6917c838b179c367403980720712923c58f0bba1522410c0751042235c3f246678cce19942be52458f0e490e3ba87b8a46748cc3a780250c5d01860dd866700c1489e320868883af0d2c32c81d6918b1924366484b816a1722418c84b118a20c23a8c1bf0ea20d5c91381e8a48310941e7482b837e20aa91fc699247b02b411741d7836607bc0eb523b828248e62ee8196a46f197c24a4449886612dc2245235a3c22062919c1bf0e9e0c5a918c1bf0ea60c5a42fc89910bd48be9018818a45b19243b0522b8d2e1af235cc6fb0d7148a6219853b088d489e00b831aa2d71a648b546b98d2a1ae2912c0a901f6030a911c6f90d89488632191f4a43f163c2be406180c207a28cec043233922ce46988b2a43b062c0c48026a4371c64363521988360b6a3f8c8d90fe1485e41787d923811f563ea8008a42b208446b883905b1484e32686c6a4231954907c7030ce122f646988bca2db10cc31e853b0891202e0dc916c8fc71f8c40541d18372191c0e8520d8c9a482e0dc81d080bb01742be4459886a1162904c0610af9481e34b87d7836e1f5a902c651039b06e40e651c98fde030a3ebc0ab096e1f5a8e1c1b9239123060dc91c2905704ac8e847d78d7622e43eb882b045d1f7e3ef88c0a407235c41048258372011432981d08fb31f6441248ad8c221f7c45652018d2e08b28ffc6c50d3b1a7434f85c8a3fb063c2e451fb85b647e641088d71071079e317802703ce18bc013877702b60d928fbc01d04760c620e9c1b90ca21d3c0e9800f062d47d63a78760a3e702ac126822aa3e3208c416c8d9105947be39986c6a3db06e40e951eba3c21fba8f4c435008a194c22a51e7886a01143298456a3cb06d40eb51e38372191c0e651e191ae20aa8efc56d06c947768cb8198a3b71af406488bf917e1fd644c87f4a3b3163c8ebc5dd0a9547563f991d391a621728e8c74f0631473e055825b0191072e0dc81ca903b234c40e51cd8d4e02dc12251cb82561d3c1cc8318a39319443a78319001e074a8e3c7ef019122a63ec88a90c21471641588d71171470e1898315001e185c0e946cf8bb2163430146cb8d96185436751c1836e013c0ec51bf91d620328dec5651022235444751bb8e9e1d928dcc1bf02fa060418c51b794461d7451951b5809a195c0ec51b3983246c61bb8a88a35f02dc2e451ad8c861d7a8d5c0b30b9146a617e811e90d3233c43446918bce164c28c860281bb03748d2468f8d22184c34751a78bce14c42c6857c9b4307e40f68da0a34b05ec0d451a38bd246328d0c3ad233f1e2c3c4862e893b06140134497893a15a424b519d886a15143278458a33706e432981d2a333165c0b7519782fa05fc01351958b2e05c28c9c89d0cf3237c44146778cf2182c33b519191be227225dc4a10975463e25384de90fb17ac2be87ab0b911f863f0887c8abb158c2ae87a2a31b117c26e518b88be179c28584d8a3131e1c3dd51879af60d246c051858f0e1d4c18c51838bca05dc3c081a3074f1e8c0b9c815114a23ca0b4c1730ada05a21cec39d016a09121d2c3a70b8e0e928c0c6550d321b7a0c1c153030606c28bfc6430d0d45f60c381aaa2f70f648b851198e021bf488c51798bbe16042e685f4a2ef05ec0d55175a2ea0ddc1b68bb4a2eb29fc8b9c36914d145c60a481a0a2df18a430a916d8082074a8b5c1b7070208b28b4c12b062d38c60d981c49abf38c4019802f1abd38c6718802b1b3d) (ReplayFast.packedGroup 6 0x1d742a0537d8eea10343df534782ee4d1a9bdc539087a4d948a2537990f6204a052c05901494dde2d287a0a6eb16a43d152e9a37e4a149749170a6e71dd420587b8a36b16348da53718c5e129437084d6a6df225c458536d807602729b5c81110f223aa96cc58525b14d861f2936124f54da622f84d8a6cf11742645365807e114a9b1c6490d8d1a462ed8690a307056c8c1536191e6492c0d2535f81ca136a8c9d1930a794a1e94385f4a6bb10f429f84b910de221a9adc53f0cf222742f9525d8ba610f492e853ea6b3131c38787e18fc223429abc64322fe219630f876088ef11dc43284b8a5eb176c97a535582a6009a9a9c77d0f454d463578710a69f15b48d2534d887a3eea9a5c5dd0a92152c3b4c64f08a91d8e3b486170ec54d262ed8602a68f1e041ef83a6a68b169c26453438be6464c2a047db8fb61842996c64508a94b0e4038162a56b0774160525b83ba0d9292cc6a30489466e022919aa48346fc44d85f8a47b1284263523380861152903c1dd06b9480636b84c6a3ef00ec01f8548a3e7015c2be51b58bb218028c1c155004d368627386af0972131c43a886a91d7178499648df8ba2496a46cc5df256920362ef880c91af173492c48d5837e48ca469c25b240d233e1f19182918f17a496140398c7e00e235cc6330d71230e0da923c889318e422448bb8506490245bc1f71b4122ae00f91f6914b07fc8da4899836e47ca42bc1b72401068e2f281a283ab06d40ea45f98bbe17e20ecc1b503b108be0db822e845706dc1154231836e08c2116c1b7045908ce0db8232888b10cc22244478866111a264c5e10991150629585408a7b14ac29e45f78bbe17da3d1c5e30f45069e2f281a6833f17940cf41a58bca06923d2c5e30f491e862f187a08f53178c3d444cf8bc2133a266c5e10999131e2f084c689971784265484790ae211a2d5c8a50b551f7645287dc8fd3234c3f4485b91b2216a40dc8d91035225e46c88ba90df233c4374801919e20022b2c8d50ac9223e46f888e90db237c436483791be20da448c8eb112121064758840909b21344634895909a22da430c84d10c11fee44c87fa8fd722643f547d591ae1f52449c8d711851fe646b87f88c2322ac30845ab912e16aa448c8930b55223e44a85aa8acb223c2b247dd91221592004c7dd00114c163c0817726094d0632b81db836a076a2f8c5df0be14cfe3218760a67b05240d0c5e503414cee2c485f38bbe17ca99cc01d06314cde0bd814d03551e9e2f187a6a2f717948bd53138a1a4c4a94ec1bf2539491e29892468ea319943a8516d806e45b291fc1b7247d03762f680dca34b17b48d253358ca246ea8e8c1bf23a146262f59188a31f17a48c75185837e4612228c43508a1115e21a8456873b06f41ce41cf8372073a0f4c1bb03d1181e2f386068c0b179c30246038bce180a300c5e70c011536298854c8a9314c42a444a9887212a2229c43508a5115621a845489b317a426c46098bce1822234c43708d109160de824489b717a426d44d78bd2135a26ec5e909b9137e2f484de8f7f17ac3df47b78bd61eda3ddc5eb0f750c660df8318863706fc18d4317837e0c5a189c1bf06250c560df8314a2d306fc8b441af8bda06ba0d4c5ed035145f62f6917c835717b40d547b98bd61ee23dec5eb0f794c0e1ff93028eab1dbc3aa51cd837a47320c1c5ed0305052e013926b029605aa970c5db25c14cce2ed85e70b26145c3015331825e064a997c17b02b210240d8c5ed03614b262f692c8a2ef17b48bb532d833e169c264532b802e0502994c0e1264f061c20181ad8bda06b2950c5eb081a4a82992c61f0d114c8e2f4845f0af94a3e421880e917b17b4947485d917a2172990c8e510e32294438531f9112239225dc45d097611e4432c86510d94c76323868aa49f17ac3c3924ea4bb497423b531b829a4b722fac5df0be94c662bc849aa62f17940a281a0a62b213c20e486791aa219a989c6ed23194c46070812091d323ac2f188e90f454c3e3c085e307c21db43d15251a4a215542a983a6a5c3179c97052438bda1034921486390ea218a8c6c5ed01e6463229fc52b0a7d4c3622e847a8fb7002444c87daa4eb179493a51718bca0f948b852fb8bd64bea985c2111b4d222645288889007215c4014db59bbe36940f98db490eb23ac43a53098cb61bda367c5e70d9d233646788cca60f4994428530587c60e9e2f183a6a60717b40ac818703614c062bc857706c149163ba85eb080249143c387bf25c71bac3e9435f8bbe17443be92e286bb0d742bd835e874f0e9c0d052ff827605442c8816ca5fb16c42d983a8a4ef17b493b52fb8802491297cc09523294bde2f387c725c14bd68cb8192a5e7022403e802681b317b40bd81a901ba0364089926b02d5476629891d8a5e30fe421352ef829a4bb62cb816c9087237c42152eb8a5610f429e527f8bba49fa377c6ef0ee52236475888d0ac91dce3b787730c5d475e29891d6a5d316a493d52e78bce145c2c9860090ab215c42a52e591e221ee467887aa5c71e8c94385f4a5c3147430352df820a3e2a96ec5ed080e45f296dc5e725914b660998162a4f3467c93c52d78676058a96ac3e90792109a969c17b07e517c62c385030be14b4629a85c8a4f30ff41d483ab061a49e2967c505259b01b46c452cb807601f48cb8196a593)) (q (ReplayFast.packedGroup 6 0xe241bf9084a11743ec1c2908aaa1b39cc1299088aa1738341288e08a01f09b47f94ffb9ff6410c127900e9c7738ec8218267201d54268088e3d04ce4112a83cfd704b63ddaa82c3891eed540e18f8f4caa03023c0418026a9ff07fc7f054fd863e3cfaa7dc21903955296a528ad8a9f353e480b833b1df153e619c83371e3153dea7b8e2b0492392aa7bc253049a3ffa7f8ce4320e2097c7f854f58c9a0732a79c5d90b1a18124d0c9a109fe142454849a1934213f44cd54f1899653be2cc85f2a9db15ac94c543f8d0a50faa75c5cf0be553a62e784fd0be5539e07f8ea2a9cb06ec0dc8222a9c701042a654e1808201142a454df8bba151aa0dd41b0be953760c08198a8b3516444e54db8bba520aa6cc5d10be5535e0c08196a9ab169426354d3835e17142bc84dea7cb128436b84bf27ca1e82a5fc74f24594b160a994bf22ee05ec0d6813f02ae4b12a68c7610c9e1522a67c5b10b660eaaa66c2350511532e34f84a88337177409f819aa99301fca63c0df023153160bd8196a7330eac9cc83a4a473465c91c449d82a606bc0d681570939530e3b987bca983036c06f8026a97f17740bd8192a97b05fc0be808b00fe009a0c8c1910b66066aa5dc77f0f2952e61678f848f774a2c377c7b90dde1eeaa5bc5251f9152d62c485f4a967038c08f54b18ce6207e44a881ea95f061c0d654ad8ada15e424c522f8c6e38c491781d8a957054c18954a98c4a1d92a40d4a929020cac1938f3ca9533b847c6833d1e750d7e3b6835ea4df0eec937528fa51e0e42a53c75d11ad52961858aeaa947146c091509b8492426a0a9c15322ed52860bd8194a93f097c1368f0ea93b19cc03a949b8fd622d2a4cc4d50a49525e25084caa92b08d41d254938dae1e9a0c4c189062d516e0a3945aa6ab055c9aa520189f2128422e9200a92303840d6548f8eba2f42956c7c5255952361fb80e1035d4ab6a4686050ad615b4956548d8b6616c41fd938907f61ee2a45c6eb0e7d513e1e3944ea9131abc3bf8796a90f03cc0d65425a84a069aa42c17d0329520e0c083c90329520677183251db516ae2d588e4a72311749c85261a4c2150240ec81d0fe551fe2c285d50eba4dfc44288e1252151f635b8796a8ef51dca3f947d20e609a4720547f8492097c12e8e44a8fb09441298e4ca8ef51dc8008e2904ae3fbaa3bd4771c4e098c7f9547b8492098412e9086a8f3094412a90b0a8ef09341258e2ca657002c9955475808251ce32891eca8e3003400e8140a8df010c22c546d8eda29a29c8c06d2721197e2cd85f48907123c241857c8cbb197c32e857ca8d717342a054699536162464d54678ca21d92a2cc86d097d515ea29945891d323a42f95453a8a60ca4a2b54599f4a51647ca546582560502a31c43d0a7d518698f9248a8bf10f4895488391064b02a2ec5d50bae31daa2dc14515b151661928f4aa8af0cfc79d5453a8a63e32a2ac5110c0d514e1968f3ca8a3176c302544f87d6513611a83aa847b08f4317544b887a3ef2a24c5930c09511e2398fbea88b0b6ca21c82d107551066f38d67020a3a5aa1fc45f0a1a126aa1ec5090bed50ee0c093f8a873113409f9246a86f506424954358fbe1aea8e2c6bb238a08ba474c8e9113550ce932880ea863003404e535d8b064d72a17c4ad112150b60588026a85718f43ed52138d42484aa14c5110dda1d12a13c775282950969bc84cca8471bac3dd54218b5e1802a0fd39d02ee0f8c3c08811901e2044421880924fb058c93e8321072150768bc941ba5d2226aa0cc03f08b1505e21c85c8a82b1bac3de54138dd64622a08c06f021d503e9288b6ea81b17342f9540b8dd2135aa04c56909ad501e3ae9290a80b0fe437a87bca8074a2c3db5401a2f24ffe1ef933d82ee226c8df933ca4a305dc1f1878124a14ff6173868383ba088233fc67f0d0618ba948c77f25211846308885f08894fee15284d6a7f31e1c1d453f785ce2cda9fad1d508894e9606793a509954fce12083aaa7e3033c0cf539d82ee4e729f7c18501d206a2234c4690af94fb621e9144a68f05249a353eb8a824d7444285a511c21e429f4c8db0f214f9e0679366a7cb21c447953e38efe22429d7d3af033d4f861c88847908e239a9efd29f0be94f763a68760a7b747dc9a5c13b0b224d2a9ecc7870f7d4f5e0a88170a7ab117c26b53d38106053c0b553d18b4a12fa9e7c8e5279b4a7c2fb53cb894222429e4c56b0af605aa9e3c57b02d94f1606781a2a787117491e535b8b9a160427b843d26b54f0607380ed004d22f6049816881bb053445e80dd24d54efe0498170a77b1db49a953bb8d0a146c1818497044e010c9dcc65308b14ede0a691a4a76b05440b653b38af605c29d8c87b11414ebe2b084c8a75b0f7c9d5c17726794ea60a7814aa74f1b5c26684cb0ac24e962d3819ea7474a1443a877d0dae1e842af84cc81b3053406c53a180aa08820d5c40d03554e7e43d88f10f4d497e21e85d324be14fa9cec3e3262d4e6e37a87d0a7331d4c8b45397a63e1e423eec5e3028e1db43ee88f30f414e5637684d6a727131c97287a0a7230514067816310124daa9c7c181079d4e3607791a4a717176c0cb53898af606aa9c3c159081206aa9c2c45d019e4dac433847aa58704cc961937ea707010c0c9537f8baa04cc9bf538182b21dd42068360a6ff) (ReplayFast.packedGroup 6 0x247401355e5829e02140b555e38276064aaf0c08900fa4bd2aefc13b23ad52a630a94a8a6d303942879368abbb1dd43b78316abb7164c2858602ab4b1abc35b8ac8a8c7174ca314add87a60f5c56e54c985d25322aa4c1f92a9152262eb9488a5871614961536182924d8292fc58324bd49762c1925c91bf1d7446f556d87b655b2aa1c24d2a8543ee2e690faaaa71a84aa9555986765562a3cc24928f153ee2ed95a4871f193c1c752838efa4a0a9bfc03d29f506ae0ac81aa836716149bf4039836600e2224c0350891472e0df91ca9147053445155a38b1a568aaecc1512a79535636b94d50f4956ce1c888451086492c47695b2abaf20540d155d58be2140c45095d3919a1c5290fc531243d5746275845d098d573e8df85e50efe498c0bb855b1121368625085d71b4156ee21a862b0c321774add55cd894254faae3c2f92b8d572e1db9488a5471054951549182f65242ae4c17b2a81571e1e6828ca087047c08c80970a3d259e17c8290928f15ac1b1479b886a545c31586190ece251c1e682f9084e06441f5879a928f10d4a8b862b0c321d9c4a388bd05fe1e6c4a7c3c907d6109a4a3c619002647b431386cd086a545c3158767126a26244b989691252070c3ae86b7208524de497893712d61acc4c249458c4218643468db10d1124c60c6900e8f3724c409784352a2e1e6c4ba894f0772571a3cdc12f086a545c1e295cb128e259cae4875d0a822214470879b0d6e2512ae5c12f086a545c4b995c7ab92571c3bf8988ab9317544c455c792ce2624930c75d24c1259e2c0858312f6257c9998fec926324c41e689349263259c17680130c3247b49058931012610bc09187312b27189c30c86c492cf18ac012831928ad24c6009861905f20f3414682912416024cac98426925f24bc35786b7126124be4b386b1125d4fe61e4818107de4fe2ae2d2650f214f9627393e4aa2f1774a8b55c38b1a17642a355c1887210dc28980e509b13fb621a84370c4218642c985190926125404b86889b7f10f435b8e7e9b6b36fc6da81ff04163fb2adfc3f9085956f621a862b0c321644addc7610a8d56e63c685c8a29b160c4b9506ba296431c37f914ca07f53e418f8f009bbf08640e74dbf9bbe41ac0f8903e9b63146cad548b79b5636fc45b8fe9040636c2adbc435086e165c24c55b5a95a4652ad9c1772b630f8cad7c7a32b5b158c0d055a78382403c135950e87430e842e4509ba136404a9e2c5eb0a6610dc4b1c7752b4d256e1f193c492b3256427284f712b525664b184eb12b1545e2c89516ab5710d421b80950b2e1252ad4c51b013536fe6d58dbf201207c482845498bba1522ad3c1510af956962898606a72f17549cb8540a6a314049a855a38bb215221c7c54508ad0e361c785a90719568616795a08f271e4c2cd879aab431ac4388559f8bb6556aacec59b0b5249d2acdc3e507c62dba5a9cb53155a0f9459c55998c961162373c4fb18291b8e37386e30c5d565e0ee8362ab2b06fc0de83ac8d531aa431748a5836a2292685c1bd048a189c0134cd39a16094c6695593855a0462ac8c177262d563e2f585e70f995636323821d007a073aaa6c3dd07ae2b8a364c61d0d9116ee126954c8b7316ec2dc944cab17015402882bc9037206c57f4ba787c62e9a469c63911a5562602a81e8ab0f1a5c11755858076027aac1c04b00e94d1e3b69346ab031c0c16d557f88d6147aabec2ab06cd2b461ee83db07ae2b42abdc81d018555e63fa80c2aaef0f8c5a9557587ae2afaab6c3e507c22b7a41dc04d2ad9206e1ef8be085bb206c41d82dc83b701340ed55738d3208baab8c7030caa19caab7c04f2ad92d0e1ee8b42aadb19640ec556b8df254d2ab4c04f2acf195c0ec540d8b025032ab2d2850f49558e0ec95618ce6557e44a8828aabb014407a554b815a0b66aa582d8a46b48d4117555b8b2a1812aacc333066e4092aabc035088a47540625555805e38c2aa9c64d04f61b32a58c65529615536055954ca96318dca589551806638c2aa7c48b23d1553634c82dd2a97510c1175549809e195c16e91f903b1551e305860f0d75551643087ecaa8702ac117554187ee5242a9fc45d09d61322a9ec59502d954ee1768426aa730cdc1908ffeaa6f0cdc1909014989f13f42788503189d54d634d86c4aa673bcc19b8f4c8dcb014c0b280a088cb1b9423284d6aa63161c27585f2aa5f04a40578026aa5b161ca6c552b8b0e17e2a94c4f10dae54a43d085530abe17cc9d884c6aa5323c4479887b253e131c2a885f2a73f1b5c900876d273d549e2c88089027a05aaa92c13b2a4717740c955219c9a400413690b0aa3f00fc322848d08a954767e98f870e123f32a8dc27b29e95466550836d1795545e09d8548aa2b233445054ff88d61a1a6d5cdab040a07e41078d949b5753fc10581f31b555436a869515216d53fea7f8d98aa2b40441348e5aaa1b5434813825f1ce5543612e82631c793d6e6c58f5b03e23d12050c03b014109461288ffd1c9209a48444251aa1a095c1288e3caa1b5434813551382560c6aa88ce2304d23d32807d511201e391412a8e2ca01f096c80755119cda40841299086aa1f543c12b82691ff1543e72382511c6d4d0e00c801b0ee542a685493432056099480d534384ba098487e50a9a00642e413590a8a1f716049a1508ba116))) (q (q (ReplayFast.packedGroup 6 0x5c5606784a12e295cb61e58198ae571f3439297298eea10049ec57278c961142b8fc597027650e4af29517086a5c7ab92c2fd29455c8e1e58190ae430ff4b00571fa32e5492a3ec5d7078651f2877c5d725253ca620890ef1e520cac816570b8942033cb85571d893e223ab8dc7d90fe55c660ee8222821b1404060810d2df15c5e2c9850b0c015c560d293792e155c4e3ba840b2df546be3c391af07565c4635384a8ae1f033c25085d70bca05dc1ea877f03465bd4407855b111d5c3628881c4ae1713a426453e789f612849f357098bb65862b83c7c128271014a0952b98b1a4ae2b82c59308be142c24a4873a4ca1e4a086c10d100621cab81c0c11d1d50de3e092faa4d3142c22f8593286e49a2b80c7f10fcd2ff621e8bfcadff1dd420587beadfb1dd42059414ac0f0394b0356fb8f825052b7cc50101821acc25f56f78f825152b04c1dd05d65822b7ac5e50942033c2749615033e155c991c88f101d129e3ba85db0bce4c8c22f850b02b6460c3009197094e17243d684d6ade710ec3ab95c2ade3144c0e256ef82664982b76c77508161ef25f0c77d0efe2f82b75c7c125c10ef62eb83bc904322940268820add321442d488dcadcf1ee497187beadcb0ff416056e383ba0ba415c56e1894221d444885572479300eb708bd907ba300ab70c3d507c63102b6fc61b0c5a1d82b6ec7750dd607743df96738f0659ca432c61310c94f869f09290adb718643158760adb3199c0f456918c265a42b6bd67920791de6310862b0ef257f2adcc62b0c4e10e4adc56d58c32188434356d38872129c93556d18cba1a1a311c61b0c4606ec0dc868704415b3e0a88364a4b7054492d813503ba5b361b2835d0ee20c6292dc151278e496aa51c09529455b2e09d9517269600fc0b456c98276545c0b48099007e4d2ab63c2f3085d5b162458489044e4ee602293b8ad870f9485456c188a6010c0c856bf8146364ab5ec6150c3a1a22b5dc4910d1d5ae604b8224ad6f0104b2f56b587f21f22b59c6150c2e1e32b58c12b06315abe2c692b90ed2568ab56c48b23ee1152b55c6b32d530b3c0608e54929f0bb44a756a7a39a1722b52c6a104895a8e03f81e3043d59a60dc81bd050d13061e686ca897b12f42cc84c0a2ff15ac2b683628cc3089c10f866122fd5936b34964caba7574c471469f8d3e192c2e4878b0d894cb6244932cad4346142e4569f8ca6202ab4ec2e7085d5a6e0c0878707551a7e325869f0d895a661738426ad2f0f343658fd4ad2b1a8436256938c821a1cb48c61d0d895a3e0208140a9cf364ca738f8a85f71f1c17d842ead1b1dfc930568b87763e92b1ac2e12c695a262b5856d06c11d363a6878cad0f077c11156858c2a18943b05683819e1322b40d667245959fe3a6878d0c2a4f72b3ec051013559ee77681611b1959e610090d0acef077c112567585021b2ab39c35d06ca055418c5671859e43629f8c14527e159be3bf877d181154dea9b8eff063e3c5a9f4c77f27c64fa2b36c77f0efa300ab35c74f2c5159a6324864b0a99599e30b86250d895996177842ea7c717949f1566380a2036cb08566189ca53aa9ddc0972775597e32691ecacbb039408f565b85de4b52b2cc6b7078a1e4ab2bc65124155956398811eab7f1f0cadf56538bba588e8ec9622aca319243af564f88ce137ab26d1d908aa1532b25c5dd0b91592611a82beac8f0c14213535f8a2a1bb49af521f8bd2117c90f56458bba5346a6891d6ac8702c4160564181e2009ab1fc4f709fe2662b1ec33d20754e869d08226ac770f340c84967879a259ab1cd19125210ef63bf83bcac6f1b0431751df8ad6477a9d0d3a1013958d61f88426877b0ef4a3e542787ea1f0ca1356338d6e030425f55e98a1a57a2b18c78109fe23a2b17c4e5185558b62ee85912c3558ae325946ea32713dc21e91930be558a63288760ac4f1bd43df85c32c4b136c26f845f0a5146be2f58787235e0eaa214c2e10851588e8f4854c940f13dc50356218eae577e2c895deac3f0fc4a9d561d85fe4b52b0dc13b269647dc0b5561983020f2c0cb4bad828a4c1256ec3d907aa2eb2568cad115ba2bbab0bd307083949a62c9850b24d1585625080cf033e4de4264561385a60b3459b53d18b364f42b08c137027e009ab07c6af0f25583635986b7180d42fe25b90beac1721c446856098dd6102c16056078a221bb4301856909b95816805947920e9580e20287872c0306041e5944ca1cf05fc0cb508da1ce4234876838521f9439e873908706fe41f2873c3890702439aaffc2450c2a47b2afec4370a6615f2afdc6b30e21489e30d86230d0e5392364d2270c821b229d4c29f05361efa83bc56d27513fee7fd907704c2092484a5077a1b2095483b55f99cb214ec6fd53c78ad64f1aafbc14f00c557d62d885c7032557ce0bf84a7017157c67018df704c237eaaf7c5710a6a0c641b1494782a2251c0b855b785e2047c39282be9e1b42ac85a853b1e19251604a89452b6d2b761ea8adcabdb126c24a864508b1493e202924f25c64f62af5c50109fa139c50c46ad91da210c1c8407b8a56174c447407980f2000403d443f89f21ab421f84b8abd31bb49ea49439286250493555e78dae1e9c9729496a7c705dc9f15527aa2e577ca938768a77f05449df518f88161dd40a8925a923b03ac8c7491b9236) (ReplayFast.packedGroup 6 0x4994a4454598942139435794590bed199e333980aaa8b18d423980792a8a1112c12c22b23e24792c11d20d051a072ac10c8e5253e5032baac1b92eaa482ac0fc74f06294cc69989462b03b05dc0a483df034d606e31a88a5088a216c4115521aa420ab4143552180824834156828c9c5b548471651af8f0e17ac8d757a980de13ec6c45643ac8609122bac16902e204e42b98575029e5ea2c0cc5ed02f6505ac0bc1390321605643a92850995604e3e294f2b02309e41cc980106320074aff580f807a0742c06c2052aa1602e79c820d1e8906b60bd81acaa43602ca90825d04be39b2a90d80b1caa09a4a90580b84d609b41308e4c9c5b602c7168e2904de5482716c2651c59602e8058e3704c64082333c20104123e0a234c66708d160262099174b00f0b841e38426b00b173c27f85f6a79717842e793cab0073ccc19b9046afbb14c429a8766a5cb05ec8dec3c9032d13363ba87be89971334265855f26ed1f6e2bc81a88f47190434645a18b421e8c47788f30aca492c2d181a68b4316a42d091bd034d069627993a511365f743ed41a3834a068c2b085630b4e16a426792e50f516006007800d073209e412297ff8c4a0c628e3c4b7238d5ff60c0923aaff700ac31984b72ff311cc22257f78dae3f4abfac75d2fe749842a99256afe31f1421557ef82ee0f540d157d987ba5f6287dc75d21f55f6694291bf2fb12fe65fc83e307aa30c25fccbd707ba2fe29d2c875237e4e92a78c81329e25fb643d855109991f6e2fb85f90b321f6abebc5d10bed5ede2799241af6e226cbeb4adda4825642568cadd15a1508e1fc9422a8d71604a3554638b06518aaf2c5972bc94dee235937aa38f00d48e35239833648e225dc4e30975572e2eb95caafd70b3c5bf56398ba258e4ba057e9a5ae4922bf3c5d12fcb2274be4d2652f915f8e3ae9248ab6305dc94291bf0f0256c2bf0d4b5113a19e40d957df8eba2feabddc1492f755f5e06784f32fae17e42ce85990aa2068c9bc96828fb715543ed57dd8b3a17da3edc0cf0fb6132aba8d751114d5f4e97497d2afb713ccbdb57d9834606942d4855cafaf13cc2fb97b7113553be1b68bb691d7226ca77887511d556b620293d88f4f46fc94287a50f4e16a4ad6465f87ba213c42988d9250a4a7c32f855cabab19b4aea57b9878a5ee2716c2671c595f562e8858124c15f4e44d85f6afa300940098140af9f04acb4757cd8c8e202a95dd2bb02c55f2e1ca8364af931e4419a8796af8f1df43cb57c59be2041475c57c3995e5ef45e857938a6e14d418b563dac7a445abc3c3c32f0d53563d3855f29a94c5e94f97409857201440491bf113e4c5a60bd7931856305abc9c5032f255f062e885cd193d508e3e19422af7f4a7c9259317a96a167498b57bd8b1205141f2876d283656742ce83a6af771db41d357b98d621e5a9e6d3cd11e55ede43a91bf019e4d160d281a30ac24d12bdac14503495ece2c49740a95b02642cb94ad02dd12fe35b84beaf631644b2254178a66505abd7c25720f15eb62e88796af5714242fc57a9a32e1722bd3c4f318215e967fe904504b638f25efc3b917bd1d9630c862b0ec95e8e2e89248ae5b0604b9657a18efe5e7e2e897412e9b46443cb43b5876a5d320f2c1e505754e9e06793a6ac8303acb2040638aee018abcec85b11614e9606793a4af370b3cafd53a5a74a15842665799880a1bbaa77c813237e21ec44d94ef09914b462f4846525a15e5e09990faa5a318bc8cf92d0a75f033c9d75795833e4e942ce887511364ceaa78c813237e21ec44d94f09857140c615579389e23042bc8c5c50325533617194cc82e705cc0d3578f827605a2bc6c2e32ee958be27e962ea76715ac9d9578b89f2480436b84a108ba21e49c985a10ac94ad606692b4985713ac615559583025652b72c1dd2dc90e3e021838e83c7078c03157898fa23e9abc3c2cd08395e161368f84af07203420e5781844a087c34091ecaeff3e2c20d8fa6aefb21344144b4387aa2d0ab24c3fd2c914f7e9ef8852aef701040e557799b263d340f88f60adef05241ec81a4827b165c09e96f6aeef06fc0dd8366aeeb046409180cd09c21322a8ac2a52dfd2b761ee8adc8e2754543894be787aa0f745f3577383ee20ea20ac41508323deabb8d61123b14a8e9518f98aedf06fc0de83a4aedb0104b2b576bae3e5b2abb4c09302455d9e2ca851d26915d9622e84e308f146262029188aec7192c32485468fb721fc40b819e888311043ed4ffb8d8e3feabb0c0930606048abafc5d524c15d762e28196908f211c3cb575ba9820462b77c5d52ddd5d66b7387cca4eb174493a57578e721f4a5fec7330d952f965f28bfd17e15d5630c8026adcf1dd420596e6aea71e1cb9f487390e62272ba8c85508392dce35b86af16e5256e0bb895aae9f0f0cba6c2cb08395d2e2d1917aae9312e4b798790adef11348fb94e1008d205640a81a08dd35bdc37485110b5e16c426b85770f6d4f0e27193c2ae8f07743ba840b06c95d161db877f2c2e1e52ba1c51903895d062e885f4ae574becb9587d2ae7f1bacb7f573d8dea5bfa9e8c6b701824f44a3e573b87b210147da57398bae1e5c2d284b8ae6f17bc9225735a48a1f32b99c2f504460464154828aae63580c1834ba787ca2e9a8d7d1af0b915cbe1fe81dd05d60b02a1fc099287d)) (q (ReplayFast.packedGroup 6 0x25fc5168091054e064c09a8197252e505ca60811901262d92153c139032502461238181079e605c0be818102fe024409ec17f02fa4bccbad4091848e006c30c86272b7a1d94c368d0b23da3fea047c08f306a2d92047c2d305a228b2041c14f010605c2039c09100e604f43b18461012201cc09e87631f126054acf87c1054e01cc04880932da604d404c8623011e020c8cb81650b2a176c3d58ce30bd6172443e87af230a4c023d5c5eb09a65e4cb5044d386463de2153d59f0f820244039813d0132023c04185db03260a9c31192f4854f1d8c31591b930da3c4419090a4827b02649ed40738122567c3e287c10b2a176c03995bb0276577cb2293d303260644b40862d0302465c1e794e1027a0a2c9ab8223054e0aac26940738122567c3e2859500e64efcc3e865d8cba61ba33fc75d18ed1976c3d875d06d22f22062c6452e6502960c0819280e702443b181eb2b3e1f040af80a51d2e2d848db8e591b8602a4015804b00e61f9c3f880c3018a091c3658a2d0d664362269d3c92bea1efa052c7631f126054052959f0f82148c3d5865d0c8a191c07880910b2a567c3e080a5302a148c26a867f19c6134c26892270bb6011c09c952f0f6221f2023c04725e9197604885952b3e1f0405298150a46135433f8ce309a6489c2f586870cba05a43d8c14f123a49aa3d5c0a5302a567c3e0852309aa02442ca8f8730d219fc26992270bb63e0c37d8f850d965c9c3d581c7050a06440cb80f12a5d1eae111805b123a49ac023814a8cff1d8c230d86d1f110296c1d98150d22142c3d88e97014a006c01080f4814b0244c1d8691302a142c3d88e9719c6176c23080a489070da44ef4461829e17ac07a91ab003e1e143c1867f2d8a56d2052c59501221a4467198150a1660ec3b1959f0f8a176c2f5816b027204d43d88e97014a170c2e387ab0f0e46140cb887d09060f3c23094e5251607249a1cf891ef20cb479c47b18ec62d848db8f88814b338c2f591ab002a0064052846303be1dbc3d987b12bba0aecb88887d03020634c3f93430cfe590c0e48222b0ff1d8c30a823923da515a8d5c0f5015e46aac3ec7631f1161ee1b48bd0ab0b2ccc3ae8b2496c3383c07c8d7e81230244acf87c502d204ec5b04665a3aa0322048c5db0cca04bc0c985950cca6054ac28091010a12142e0817f030205f4baa8963062654e24b1c5eb12c561e60a791f28ccb1994ac2d58527b7176c2ca93daab0b567c3e28b618ec63e24c37837516c21d745b44665b02a567c3e28595090a122ca8b87630cca3e242e085eb30de3b7c0b2818d30f119962ca9815090a5614acf85db032605943325879882a1ecc2be46658bd6338c43e857d0b861ecc3ba87b10cc95616c0a959f0b2a176c02881132b0a121428580af03260594c3c80f50166338c43e587982ca61de2079176ab0b0144ac28ede815f02bc0bd80f4b0eb12dcaab5871b0e23ce2c39c25b1fdd61c67b182531c1d19963df82c10cca5622c37cc490eba30dac36c9730eba2622c35c1bb037a0af2c34ccab0eba3272b69c0990106188cb698522a8f316549df5119a8f2446488786fb222151e6889911b0e0e4482800d00128f651e48395001a00240841278ff2b0cf086c8f146e18dc24f52c32c45d09de033ca12579daf3a19d2c31c27f26fd61861cc8318b0bf18ec1369550b0bb1b5c27a877d26a22324c2dc875250a48f42af87a0b0b3176ca62585787da10aac2ac4fd0bed4c5e98b88e4b0a70fdc2135851a32253aaad9c78102ee0f8cad9584f8f020f8435653df85c210ba356c30b0d5a4c3a2abd3df0839133e4078813111e21ec2ab84cea7c31dfc9f0584d8efe0c2c1dd93e0b077103c99b58158b2a4d229bac2a1056e1d12406d8151135197e427865f101a4a142a9937487ff0ffc99b56af82b245dab0bc40930754a8e1fb9336a42f053c0429194a1d30f743d39314a04b585cae550178bb247dcb574f6989ca53ac9e5889a8c2310cc3084415882a4a8a78cc3eb04893c5690b88c28d5314cc29a85bd0b7e1aa277ccef91dc60cec7d24ef986660cd47784ef3895e11bc222437f86823e641bf83891ecd1b9e7798f4c86830dfc1c28f68846302ac0f4c6970461018603081e900be15f219ec6e713ed0ca660a84ef1851027e00a800d013d0c9e193833d1e2a0cfc1928f18864f0ca41939025065e404a193c3270682405a194cef91df60ca47804f15867a3c541968f24867b0d0c19e832b21d1543e07e8e0ea01f403ca87826f04b2389ab3ed67d00a24cdc07a584b815a48fc06b87fb106561264148835308f0764002822eb08b3e9c7da841f1f15610e2c98600ad7f03dc03696bea8ab1f1ca2a548787ee521ab46c5d52d1961061f2939eb07f04bcaec53318cf24cc2c1ec3d70f4960ee0ac80f3035d60e629c843d2d82361ab56d5df2a2e193c09d85dd0b2205a4b5681c4aa4f1644b8f9526b06f102499b54db8276536ac1ac2d71385579e27395e6aa0b3ed4a828f969de73bcc1958f969e3760d478d8f03064e406278dc33d064a3c6ac1ad0271e4e0cac87558339ba211cc8865831894a137ac17c7030e12458ac16c313253a04b40b5582b827204d4a60580787d6601a55cc4a10a5616aa558cabd15721abc55854cd89e213f458643c7878e5332c14c1b90376087ac13c8252416191c24c580b90ee) (q (ReplayFast.packedGroup 6 0x3e1c3b08e0f04a63ce4123965f1f12383c1298f39048e193440596530df23b7c0058045007a3dfc6bf853b144603045b0810722da3a5c7c08859015e1cb444984c323023e0ab2cc46b0139586eaf195e0ac27584c7b2439b87361d4c18c56139dba0cbc7ba55fd86763e22af2cf79065e3e22af1d5e304ce096c7b155e39ee209347c255e19c1e38741278e0ca6971614b7748f58ada4c023d3c3dd0f4d156e9a58452874f156c2ac83a68997205c47a881310f6033c36b84caa843164c285942127a91576476880f0f021574931534590ee203c9a255d7a6da064a9e2d3c528c5538e02294e2aba33df42128f98aabf06ac2e3937ca9cb0384997548f87ba56c41db9314a7d70bfc0498118a7b71e5c92a87a4a7a71284b19480d901a5032926c13b0b2249329e4c5ed25921de29bbd3772ba14f16440887527854e3e0c385c8a71b0b142135379807a05a2980c0e123494bd60a691a505424cda930c5d50b064982977c43d246b1adc7dd5227ab3e011c3e551aba522236c47291bf253e498c2aa9740a14b05dc93a50778f8a10b27fdc3c930b13ec683b81709e7f5c7c9a54dc3837e06ec1ae4d5f8c6a5fe2671c1870f0e101c1d54b738cb21a64c2348c3a40647848e0860f11852bb60ec955f0ce125fe0188d5e9177190436241b1881e03cc3df85c30b8e137c2bc81b090fb02648ca4851a7820ab40a94847829e4e323d8d1cd0d42212c122413d876e0f0c5bf40e987b20f545d44091863e43ca023c0e90f6204f4023959f0f8a0244acf96ad0ec60f047d283cf06ea091c7d288bb04ea09fc7ea8f751e96388434b985f015648d2048c0e90f6204f404880472b3e1f143e097310302580c8c786cb2a4a1d8c7ea836916e62f0a3d8d59f0f8204f407487b130762cca3d8c7b118160f541b48bd108163ecc97f87628f63320c65581812c061b2ca928ba10ec61acc7ea413d812203a4023959f0f8a1f043ab95df30d204f498d97312b0a1ec464f960319061b2c5d08405231e1acca4783d91f5d1ec6023959f0f8a02443e0973103021d5caef80e90eba31dc357938b07961b2c202918f1f5e0f645e4413d8eae577c09e80e90eae577c3d583b3012246dcacf87c130d2011c16298150f620f540bb850b083a205442881490cf249944238c8318ce327c5e89463087a463c20583431f52209479f48478eba572c63b47b18f620ecc3d547b18f560f540bb95d7019e325c3ae8c888f575f7c60546239f5e1bec7d8455187660f04576453d8d2e02ac06491eb045d12fe29a8318827b60ecac240918b2a567c3e08091302a138402380e9022e1a440b88151027a0da45e1413d82a205a40978369179e2efc5e48bd10d5e175ca31935d110a169447083c10f2d03a6023981509c2567c3e287c10b2a176c07481150d224edc09e40e9b02a1384acf87c50f82176c06280e90a1612fc29e89fb1842310c6248c2d186e517435784a10a5611dc5c1972d17ba4fa49778afa8a7b57942ca95bb2872591431692f4897f138409d812f018a27ec6108c49185a30dca2e84a108ee2e0c25f92912c062f7225fc4a111b6239443a88890a821544b41983b15f511deb2c80c1264212fa074c5952b3e1f14c0a84e10f82176c291895101d204f60628c211886312460c8afb0d5e175c09e814b186e586caf1815102ea06045da8bdd08c30f7cc26414b8bae160c21e853d110e22140c8886f11c20ec4b9c413d8bae04bc09d8c370b064faa077c66d1f9d03163ab95df30dd01ce0a681a8808f567c3e2804700e625440774073818a011c03998152b3e1f143e0850b307627ec57d8c43189230b416782d5019e2e0c5a79603231e2f745da877f077605dcc0e83df06164a3a077c0c5008e01ccacf87c50f8216542ed98150a4603a44fd8c2115f6310c62482cf05aa1abc2eb8b83169e580c8c78bdd176a1dfc1dd817707be0c2c423839081d317ac0bd9337029a06a407487b301de57f49358192818b011c039959f0f8a1f046218691302a144c2708c211892306461686af0bae128422e8091186e160c21e84770e063682048c691011f04ec9ed8168808f567c3e08091008e186c0dc81bd0c521b141458932808f01cc02380c52b3e1f0404782d7231e120a062c0912b3e1f04c1d8b9d00e6567c3e0808f2c06463c6028b2d179e49bc65540478122567c3e085950bb66054348851308c2011c5ce96190296260403e981502260224049959f0b2a17acaf0813d02ca49ac11b80b90b7a03142f5877508161eaa0a5c1190c46037c06d8169278a49aa023c5950bb6567c3e280730122011c49a96130126532408c80db029649ac153938f0321011e2ca85eb008e1dd49e2840b0f560464c1581688f5705442ed9619302a144c34885950112044c03e95e1027a04d493596cd046e11a42de80b8808f01cc16985950bb6567c3e0981508c217ac02380930112044c03e8929027a4bd40b2926b046e02e42de80c5adb20af43da82b8808f046406f80db008e05a4494926a808f176cb0c86910b2a1eac023814b30da248c4a5893d13120f4ca2e81773099011e34880130272071c02384512e4e03123d5d5df26965384b4093572e65188e5968119019a32046028c9518ca2f3cc0e84a108ba4de4bba44618bd605ec99b80d90f5e505a048c073058e0b2c16682472b3e1f143e085db0bd6) (ReplayFast.packedGroup 6 0x2b1416b86d7029a4cdc8d282a1056e3e1a4add81509c2256c5c589c927662e224add81509c2256c5be89cd17225c3c5cf495b92b6271cad888db2b9627424adc2d727662deca478b9489974f94c0a84e10bb6576c348959f26c2273ca838acb258a2e4c265895b16fd5586a7e8f8eaa0f4cdc21094c4a7cb06042ed93e5237a2e0a9f2c41325594ece1ee9298a713139c357877d2f8e1b5c9bfd85b11b54d869998b9ca58b011c5d145ab8b56522295fc17b079e065a956d333244d06a60a680e103514a6636b84cb019e068a925c0f3264d3fee52f8ffb241148a615282a3035948261bb8b829ff72e1c5c692090bb64ccc34895db17422e742eb92d3255a1abc5d189cf16ea2e4c3be985d1ff61db45bf93e507c203ecaf3520995962e3452f85930bb61a4499994512bb6180c3e28ba3139e2e845ce8b9309c21df406784cb30ba4d849ce82c516ea470696a8b7e8b47168c2b2516d8b164afa827d4e128e53f9e00c801f01ea61aa234d20908d1385e2ea8e169ed70fc42164f5f9ebe401c0fa8fe69ebf07bc100904e9e9f04bc0c84f3785de56fa6afc0311abd3b9e17f96b89c2f160c2a04e0d8cf251aa25dc43d0975224e02184528ff70fdc962416187f6508c94c85c72711049692593ac81ab187c3464077809e470406a87fb104d00a609280291125019e1908f3a805300a4033825b0faa385a016c161005a01da3fec6fd0cb2131406b86df109a1ff2014c1250052224e033825b1c1100a6014806704b6224c70d4ddfa7665b3a449c06704b61aac12398672bc121661be831a8053377c033825b049e049401484731c12383cc318d548cdf16442a3403786763d2a014c06704b6093c70780671bbe224c706863904b61aac12380290396618c71080411aaa37d401b885910be480c45a88a51c160a7c70f86fb0caa19ba706c06704b604947044aed83fe3832449c06704b6049444980311c122bb412d82191aa92bb612d824f1c1d224e033825b049e383c449865700ce096c57681251126195c32a8f369127019c12d824f1c1e3b9c033825b11262bb61098e0a912704944498ee71d2a0a7479a489383d62bb4033825b024a47047a788b50fd6224c70582131c11224e0f58067049e049479c8f511126085407b95831afd3d3e0f586390ce93cde79a829f1e912bb631c882315da20a2773c1eb1c1a019c12d824f024a355470782191c11383632b8473006218e4c0d88a50d6655826efc6ab0d9100de01b92288fab091c8cd4067824a3cdc123806723363daa033c6ab024a3cdc3ea8ddf1afa10ec0148f751dce019c7064ee786763b726efc6ab2c351f5635587d52c352ff612387ed807a072a3eac1251e6e10ce123937e83b70a84b3e41d383e6195c0279562824b09541368e0c8053091c902947528e607ac0148045007a2ff4af18ddf30ce084c3f68f711dda3eecbad8fcb2cf63d740db80ab0866195c02680770fca480c3ea81db024a0d140e98f928fdb096c76e8f6b1ede3d3c23997fb02c2013443087ed00ed2ff60f582471bea578470e8e171aaa619c10986391c36382c2398657009a058403b87e70fda2bb642d8895088a1acc33946c9ada6384c70682591c39150e32b8aec80135a0c12380090d92094c2a1400980125a0c1238bfd26fe377e6c6825b1af92ff60049683048e19345468bfd1b252a3601e8dde8d935a0c79b824704b62a3234ec6250c920f3c3b385dd03021a72004d683048e0024364825b04a62a367a38bfd1e991b260049683048e3cdc2a1c26d1ee22ff47bb413182623cdc1348f668263095c1298f3c80cf091c40586310c9a5dd2004c2470a86541c00493b91ed61934032880b2e4e3b740b48f750a76058454d4009848e541c326854327720194b4f800910163b9c0b4816100cd002612396832a0e150cb5b824702624ee403280091dd611cc3658735092e3ba42588c5482631cbc10d86c880cf2a4c06089a2801300ac123800902c2619ca7a8fcf03d6084c2398f5f009a01dc3f292031149002621980ab036e00ac032853b144603048b6886102d22a3403381310011541eb4185430ec65ccc31886532a0e5dd61239867005601040e581eb04265dd412d8fcb1f765d6c7ae8657009a19d445888b510b61fac22280c100e95dd67b88f6f1ed63d3cbfd84730cae5e72a83c0652a0d5cce1238065101647b40229507aa0e096c76e833b1ee9541e0b48fd52cf63eec776853b1535150eb4182470a8651d4b4f96d32a0e10941e780a58bba0292b4fc651048e5c7a2a1d683048e5ccc50985dd2ca65a7cb5b98670b1e150c504975b04b612dc7b5575b9f9611cc7dd5733848e0304b99569fac465a7c2a357338bba588c40586530a8e545c2c78a9300da3152b98cf6f04ae3e7ab69d6d31ee2095c7d056d384de096c7b35683848e586c44996c50c9a5a0c4058045007a5b4c1268edd1ed635f408297271eea14ecb298a22ae4f1934b8f56d391265b14b0d864d048e5b4c710971fad0a1b32b69c8932d8a091cb0d864d10160cec6fa56c5ad8a38341248e08ad8b097c1268f36ad43092c7065683848e597cb0d4893ac36091c7b18e0f04a63ce44499683008a597ab41c24704a63ce4326880b1dbe1b34b428f891efe14ec2ee8a23018231da8c0c6250d99224e70782531e72091c326880b03261b2c36686250d36))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec4a58161033a0f240c0938a82c3067403d894b02c224544a9946b0ef62624a2c93e512e5067603d894b033a248c16480cd264d0b260ce892302c225b403d894b131224544bd88ff09e60b242e8933b11360c6c4c593a313020ddc4a982ef0792614a18dc8ff122a25ec2e8933b113a499443692a90af6580c955893512d24f444a942c98da226242e8933b113621d4a4b8968833b05844b6807b1296008400d819d01ea23fc48a897b06361b4406784f30592254c9208ea307b21f4c3e6975312790c6e0a280cf09e653c4bca42c991fe069447f89150636262c06786d713020fac17782bf046a24d416496e52f7a24f2164c91511fe004c00d8929013601ac1648d6a8637060427985eb0f0e505c4c485cb267625a444e84a110da58ccb01893482c323fc03d894b12da10d401281611246033c18d897b09e6545c4b9940d113646fc9d297db0da20f441af893d07ca5bdc4c589532b5a0f24aee943a86bf1b44b94898b0dae0f744c0965b12a50c6e4b688ff02c2248c067801b004203d4315861928b21d7cc368ea082c301ec4a581610d9e25ea0b0c07b1296058498d898a82c301ec4a588a312a605342f6879d02c224f43bc83db0afe0d7c4c4416180f60ffc4a5407b874e25b44c4876512f6174403d831b12464b4c49e95c911fe058427993cd13150c6e03d876512f626241d3896d02ee174418d891524a249d44c583df27650c6e21a951727622e944b9407b8eca25ec4c4877f11ee25b421a84310c4e18644c089690d8a01ec0bb831b122a545c4b9852b0b023da218dc6af0ba21dfca5a81451136227469d95c480f726044c4877f0eca25ec4b685d112d21284a94898b0d5e186431386c50c560e9c1be85e1004a248c96989cd07f64aac18d89150ada1624add966112e62274932807b29120e0c1c390ec8ecb0e9c3b28ac713020e9ca2c89730bb626244b686270c4218644b486c50d5e4fb43e2898b0dee5fda9f6c9810d5e10d4a2493ed12bd4ecea13893ca76313cc27588ff1b62257a0b0c7c302c14eae2ed86050ad60fe4b7d4765a8b20df4315802506321d94be8986d270b3e541908ef095731f1caad49cda5460e9a4a2c597277e25124c7c58f29bd0e9e4c7897b12da0e9c2728968874f263c4bd83a729f225cc5d28988931f25b44a983a7131e24543489333008e23fc4c0898b27662734491498f92a60e9c4c788db237e4a6c49192c906e224f24c7c989076e4ccc4c0948912d116aea7493b127850e9e1d393aa8a671dfc2f084a10b550e9e1d389810a66254c4b6895f13165504478887b240225a2299c95f074e254c4b68533131e51644c085e11312248c4b989690efe175cae58177157145368228e8f04a6425a4c7c5db303203844c74533808e004c00d809d0a664b24207891511fe01b46c283d31279263e8d281ad0ada1ebca284533808e25b4a2c914d122a248c47f929b102620040a2817707aa13bc03680cf30ca4e14087870313010e9e4a9896d2756257c1d3898f27e2011c2998914a7e31f04a15498f8bb625b41be86270c561e34c0c896911fe2624b8789228a6711744b488ff1246138c9f843a7add614742f3837d0bc214cc4b484a10bb656e40e2898f02ea05ec4c58973074e248a9d5c95f12f625a44b685872cc2226c43a95cd019a46fc2e784a112a656f449e83d32b7e4eac49155bfa76e0dc448a55bdab7a4cbc49155bdab9e2622ad5c159035d569e1268e22a9f3163cadd54edab4651d4ae154598b1a56eaa15d4ed28a14fc60bb81452c29464e9698bce9f1f16048c943419f320d047c753cb82ee4fc281fd03f064653e269dc6af237e17443bf84f10bc205dc0cf80d101a64f2cb7094590a5a14bc69d86d30daa00d4a15558385da3daa15cc2b911d910a61fc8428aac704142dd51fd831a47f29e6d3cd261d4fa63ab93e8aa870514b7a51eba3d6561a1d3c5d3074d263e3c0877f131d55061eb94d4aa0f55042aa9741113622744209506aa8317441db877f07aa05dc931880f1086541e932839106464a4a1d3c3d70aba0e9c4475447a88e3f42a6ac7810dae1e92a46c78728d7179c2ed8181282d4f962c283c12ddd4f260c08410a76716540a693c8a6c31df446f53298bb256f281fd4f9064240fa98cc21d301d403ead3900e92b31384ad5895898130f54604531584fe4812962c6c32c6d20c61f3883104651ff634a87fca57f46542cb9318a503117421e8da0a4b30c7487a523d84f20e64aff4ffb8d2e550a5d2c5d13042501a5cfd7311c352e5e07d8d5485f70f3417d48639126064a264c45d087a1284bb2886309912e5694f97d68cc71d74a3542b9a4ca4a420c2d7410aa64d4a030c3f7068a17b407093292a82523417682b90b8206142b6857b00c218743318245057d0ae607093292a820bb415c82c1030a4962406c4f10dae20325c7c37114bd2e2e32b98249703103ca4846e98f821ba2567c59102765912566c7a725012b1e2ca87c728a11f863f0923c93a7155493149d1ab624c524e6c4f52765256e94288750dae13d4a6a44cb970e3fec02385db0d22576c9f284cb1706256c5c789d3172e2e044e6970f1749273602385db257e2b3a4adcffb170e132c5c193e50bb6576c348933312b627344e892bf159127465c185db2bb61a4495f89a7158e2b3416b985c939b2e0c5c589c91712) (ReplayFast.packedGroup 6 0x94c72a4853883a213c4298185a50a4a7c0c246bd8c7232f442e86bc858f0b2c16389c281d303a456c83d315d54bae18f8323208d0e761ce96a6a143392c1918e589acf428419190cc99d7570c91992b8997b18e401a844498b7316c081810b1acd316e6bf81011d2d2c2e7c08d89020a3862393c7bf0e4e1ee2505ca0b18b6033c5854cb589aa148a629c637041638c2627c57d189e17042d6811502224e0c29895ed25d5313e08a857d189e33aa410c1ff1041313e2be82f1197a04542d68111092a180c65a8ce908de12c46298c5101ca313a410c02b104154a60148e1d1ee2094c7a346898c8e086c34447bb80f61eec37b54c38c9a0a144055409a812180aa34d4690b02161455047858f061e1437994c2aa3b0dfc7c654f1a20253c487554f9837606f415d54f187124222296c52d1ef153a627e98512911525e9378bcea7db4fb46d654798d5e30eaa35d74d0be5519ebb1873f289319143218546a8770db45e8542b8b02327aa02c56b28094fb69f6905aa82f07741b350e58b225342845d08b21c9501e3ae8bc8a7e319343248efaa7db082c7f144bf8a6e12fa9e9c3d32e89490635795d32b9534e69208d391a854f362e085ad03254ece24593649a7b0ab43df4b8f99ba352429d8d3c94b32e3c52c53b18dfe1a5425b86baa74f07e4ab453a583f25c6cab45241896249029cfc71b2a69213634c95730e06195441a884d0db94e461069580a6ef55e4419536f8a6a14c4a33486190c21fdc0655215aee607dc90a535d82e205029a6c5c10b5a065a9a0c04103314cee39886c4a65311ac051501788e6405a8d6c5350a6246b2993c5c10b5a0662992c75d17314c3602580ff00e94bbe29a8537072a0c62975c53108a51ff607e87fca5bb5df436f4e6d849639b26fcc247049e202c6fc5073a5ba41cc72082591c9941ce137825b20e54b7672a907504ae42c271bce3704be099c1268ff89c6f389c71b82491c8d389e12782611c4d33ee12f826719f54aa68f4976d0a8d024619c8090a53316149cb40c9915e22c490187f1268200040645275878249c269cc4b71a71491e32497dca48312cc69e523d8a0a142462952358a62592a8f8c58325d545068a0850109fa28128a0ca010a123142792c37715453c062d784d69d0b3a14740914109664512742ce8522aa12c47474e85895e12dc7424efb9e02556477d83391e493c06aac8331066a3c0242bc1d523e2215a1d1c699015620ec8f8822e87430e8c1d047fd809e02a43fe5213abf2393a8fcd6c530e146f631986550d724dbc33947298e52526232fc3dd0cbd45c63c39798a02f00c4c0d5009806255125d3d753174d1b3e2eb86ce870f162c1c34fed8b1a405a7e6c3c930ad3bce31c8ef29f1f097cc064f698b9e3e3a54fc537153d3a8613d921292ff600491e46e180ca25fa252c4a50dc138163a5933e9bfb570403d4db1816e5c42253c593094d079e6e181e69ad7178cbc54d3b89ea4e9a086c2cf021934de2f096e0974f102cb6e4ac78a025e6a54fc5732bdd286e2e9935c939b1754a03496d87ba2e9a4acc1770ba20edcbc149458bba116249ac0ab0cc91afe31a84b708921c2442e86be91ef16543e9420184c2099c70441f5840207bc0fa81fd2011080647b82010412414247bcfe1041a3fa2462c6a1118922362728a1a8ff326844cf8a9f0a022a3a3bcc1bd001a0084058849c839b07340e58615001a09123b2d63f133e13ec54346d59c0a0c8c6fe46d38c765552367c4e927a517dea8e85ab8b561bfc3818fca8b573e1437d8f828b471fe43f7452f85b647e48f2452d863e3ce2220cfdb1d4613147e4443f8c2e4c92218d2dd0af64aa20d8c6f503610e9e1228028870f13bc9c843838b2651421afc4f525310c6e0608e828593101ca4841618eda05820cec6d70eda1e820b0c6d726ed034e336930c81a31ccc7e4407b82c201ec4a58969033a0b244bd89590b9e4abc49180d112be251449e85f711364ba44c58405128a24f46d892af12461e6c4a983d90fa63ed2068c2c912f6161c4b6845d033a05844ac896900f6252c2f0831b0f0e0344ba99423127a26244a9924f02925f5c3b5889b237e5d2c44640d180f6252c4b6816112d20674164831b080a1e1c4bd858708ba11ac2e78959094223dc2f084350862260428f94e90b56226c44e889f0da21b54369887510da5ca43df953f087e24f43b580d301a205242b2852d0a5e110469b431b92f6161c4c5831b13021b5c2d5431b85e2262c2c3845d08d612842f096611136227c8df88752a7e4f0c06686d1063624f40a4876d0b4645c218dc0130c421864b97964912521a340e78666859306744b4816100f6252c4b684350c42186416492af12be248c271835f13160c6c49e947912521a341c1851d038a4a544b94383931625b4313862113021bdc36b866d1f990d7e164895f12d210d431386192e0e26044c493290d8a1abc9a6897286370b244af83e5273e5d9c4c042c99b623fb20cec96912da01ec4a58161033a25ec48a85890592257cb30889d0cf2245421a89890636491c0d98972863710d4009862b004a18643b0898f02810b2616489730bba06048de891506ee254a164c989033a25ec4b4935b12d210f421a86270c3204bcb9189350d9a48d20cec969086a189c30c97090d222624a2c89350d9a257c977897282c3)) (q (ReplayFast.packedGroup 6 0x499cba046f38dea01ec3794b95812a04725b5d2430b8e06aa5b2c1e125152d7603684ef021d2b1e563960b2df123c6357859e91df1c247e04879ac4a14923eec5c30b8a0ea20b9c1770f020f8c0b946ad8e0242ba333c2f325e117662e8877f077651aa2d3d5b111365eac2aa855326090d6e1ad943c8b4313cc3b683db12b6524c36b889b11e25fb4bd5446989be01ea1e3cb9511c90e4e1f181770f020eec356435b85ae5d421acc6cf264251f20a3c35906b611a206cc0d93026176497b8cad2e865b2c2ec92f701b22a8c1bc8b650bb24bdc06c974306120bfc0a3876d179e0fc4341953b23d20f34a76414785fe03642ec92f72e863194551858b038a144c64a845d190212840a3877d0bc64bac6fe84e127261b443fd8b2d028a0e4c602836d07c62f3c2d083f125690e4e06c85d925ee5d0c9758dfd0ff62cb417f921b28f60f1cb0e83c907d62e74b618bce81b30364c099743028e3214357839317a60db4b658aa88727604cba18c690bb24bdc184921b0b1a0e4c5b5938f0cda40f4176967887275d0c2ec92f706124ff48f494ed079a587a184c5d90b1a4d5ca248cea81b3051cba192eb0bb24bdc90d8dfd038a144c2c6830901b20e4c62c8c71163a175c357859f178e57649eb93bf2552045cb5d8b5d0cda5b5a2cfc77d24f65f244764393838a5d0c18481470efa138436b886b18aa11741c98bc30eda06749c988ed0b4e166493297b9171a167c1dd94db17dd167e2c681c51bfa5d0c97580d916260f940a3877d0d5a601c5f74393838a13840a3886b2e8616342ec92f706120bb4aec93d7277e4aa4b5d866716b10c260a3877d038a1384ba1859f061221ac62a8a930fba2fbc1dd839329ca2c4a1c9c45d0dae05141f1817729aa509447688ef019a0fc44218867072653dc11496e316b11f762ec83c929ad0c262cf8147038a144c63883090fba253c5fb47dd8efa0eeca4488db250a1e941f194e516390c260a381c50a2631c4357859f0efa176497b974324360bb4a7283f1163a253c5fb83bb07c605dca4490b921fa236c3818841079a44cc5c993570611167e0a39743038a144c270859f152e0db45e3459f8efa1b5c4358bc318aa2a4c3b6845d0b164e4c2cf87dc90d71b5c3be85d70d5e1284c2d886b11b65d220a3c1c50a26176497b98132e86319c6578cab1906325ca4e8aa70b1621e45e8876d028d21e643c94e5166521e60e284e12e86319c2ec92f71956144c64b9813195e320c900887910ce2a9ca7b8b6910f623c4a6a961d181553561f194d4a9ef162c03880d2a93b176497b8cab302632bc64181c50a26325cba18c6725d637f42c680d91666610497f8bd09ad736c42e44147828e35aa1e3d47b0bb24bdcba1921b078d51ee2ec974323d25864a76538fa9c24aa4b2b9622a5d7186cb6f8ceaa4371634b40976319d547c62ca9074a03318a430d921a94a717b418b83132f261d4c9c74327837e06e419348c786ee0dd452940e38dda038c28a84db118e1f6e2e287daa02b437c82382031bc9024680a8e2b04c2024280ac31f064638ea7ffd2eb20320ce487b4e2b9c563ffc133901481ab185c06a4ff1a9ee3fc2844c04d0cae5272843c5690ad619a2723ce47216e5ebc72d415d825a0572800c4731041391e723908904c63922371c6e305753fe621b843909ae01ea7f7d001210e3fbc12582651ff13fbe80582591fdd421e800947b04d65812839c437087201ec28a93949cdb174c8f846e38dda01ec3714e47849a092c7394e45a0e63914723824d1cd9391e722908704c6391a722c26504ce093c722449da7821272720d6cd06ca04ac9e3430987260e441848e40aad3072cbbd80889c6f00a47b842019c6e08047a3825f1c3938de79c97851c1d217671b885c9e230934785cf0b06463c42876c03d042a072a838c26720e137ee6fd824d04b63c3a6fdcdfb049e380a84ec80b0c2e5ac283cd339300247b2720d09d049e3482714d04f0a8d34868768323226d0926124825f1c91343683c901090bb2174686826d30e5343671482551c8133f667e8cc11a1a098418f8d209a1b0c7c6864cfdaad233d667e826719e955a618f826d1a414a3e3c0817707c64a3c9ce5539aa720cdc18f8f0aaa7354e477b5079a0f2094c72d4cf7864633daaadce3d202209347fe4f03b0060ce419d8f02a673185430b9339048955662b9857106c1427685d83232139555610b91e28c4b0c541898625003a0912aa2c4a114355506aa0826104ce355aaa0cda304be3582a9fc2c5021603fcbe25509858a5424130825f1d1d547611b828aa57b1934362523183020eaa557c06d155d43fe28487149f1b1e0c3a587be9ecb53ccacf81409dc73b8c7b290e1105643fa7b2cf651dc73b8c7c6923106620cd479d976d1f293b8e18f8323063a0c847d28f3d2eda3b8a918cf8d06663b825b6c8c90e212d9e1d2923107552d6e5ad8b670d5e2db287fd0ff1e7a0cdc77150ff86620ccc76d50e1a57a0cd41988f4a9ecb0dfc77c91d1001e595a1bfc0412d62185c905434186820dfca8e83811ec93c7680d90e106720cdc87f882b1e39438680d831f21c154063ae8fdca79f176c3034089811205a262dc7cb0c0d1ea62e895cb09fa4f3a26ccc5b161505ce26b84d90da203340b987a8a70754040b45075829a05aa72ac787075d217671b900b20ea) (ReplayFast.packedGroup 6 0x23d628e88f526914c4628e9310a58f0b2c96356dd80b205aab6bc1812a4915062ea85409bd7041c6f556d18f821f1c39e96d1302a31240e28c3718961df41d8934b14fd5b4e30185791e015b4639e981505d6231ab67c5db22ee15b4301534f8bb64d3c30156cb98d213ec64256bfad7e1372b62c9fb183213ec61056c380523632b5fc4db0ad216bc3014b57a9262d5a6e4c4fd13e51a36235868c88eb11d46e4461d8c261872a33c56b28cd5ae64468a248c3b1874366567dacfa13dc2728c10ad4f13a427f8c28ad3f04b41894dc9a21e372423991029ce35a7c73896a6a79305ec9e4569fad3e37b2b53ceb701fa42b2b4fce4d020639a2a18c015286139c608480fb1d7d37fe6ff8e670a7639c2065c0cb1b7a393408390acacfb30542718c288cd31dcc334416f8ae605bab3cc1311c254cae01d932a9d3309b473946dd9d32360a369c2550da515ee34a86dc80c715ec031566180da360ab2dc657000a076207fc0ff1ef5592e23585288da7230c40c86d29d33384c07c8e98a3f71bfc8fd51f380a647ca97ec03d2cad450602694029b974bf4a6b4dc78a0e450223acdcb220a11d46e35551815611126e5c46d08de372a9f6c8c706f229fa80fc6570c6e19c440f95509d87407c9f64ea79d8637b41368ea69ccb09b4732501fa03e07cc0ff8d9aa03f407c6e581f120b54446888901d04da39a2b1fc4b70889585632b86708197032cb0a4bb386da2eca5fccbf915e558de9aa91a48197042c0828e68818f460c1b14003818e000c065405d81ea016402e532ba656026aa01c02b00e919a63349402ac67033c26456159ab635be0848d8881ff03fc6ad80fb1add03fe07f81051bd9583e0a2806d25ad582e0be814080b3016407a4b73a3c22dca8fdd1fb2ee55816235852288ab11ac22a523d88e648f296ec65925ba20ea78ac69704b63c52ab8c7d91149552607d9548940f12445035435a86a6122629c02f2af6314aa4dc48923d1281e3908a06a47b00c431a930d293655c2500ca01142313fc91e488d911a2842afcc6570ce62254c2446dfaee65df436f5557a87e5c049864a8d8c9a0a045464665815219929fad3f50195199607e9556888b00d4332844490c300d413384b710c232f2af7c2472cbd281e32d8a06a63b1d745d04a07843a4c72500ca0109fa281aaf6c5af2eb9555e23684b10c6a555aa4ec2470d9528065088503140150fe05480f9018548ce3229233033150ce2358520a23f2a841b88bca98031df43c08c00860f091c1834aafb066447a53ad10d293a39ca51fc4f9141d265e4cb8a7500de293a51bcaaf147e01bc51b4aaf80d62aba9d7cbd9176649bc61f525d82ee50fa812cb1324ba2c92604c3d520492fceae5943325352f9ead889ec95c3175cbe34a7395e21abc57e4a4d89424eba038c07117ce29341eb8abf137a01ac5394a4d95c229344d54be7ab7228f2038cbf316862f9c1ee807114e52fceadc8a8307c629b2574cae92bde30246234b31abda30941ea8bf295d32be459883d715d157be1ee83e317b557b61ee83e317a94c8e0bb9322a8f351e460e55e7859e57461f195d08d4b1a943c655e39eea3e241268e20abc300a47e955d380523bb29d7c5e5111e203c43b93aeab9b00a47d055c584be3cf233bcfa10cee3cf23f6c77d2695072e3f681cb008205a28c0c6172301413e92a93bc954b16448cd904f0cdd2a46ae28aa50d6e2a42ae2c6b10d662a52ae0c75d154d51eea3d86b10d66308aa3dcc450d6e307a2a5c59128f6152aadfc3e52f7556f63ae8e6cab7356e44df807113e156e6036806b16890eae8cf83aaab031df43bf8c0c90d7139c43543618b220544872854b0ee21d3c1b055798eba32baa69c3f7290e03cca6954f798861abc61054e58d5e2c4aa6ad183243d1b7632c81d92efa1b72a60c24d1c25527625b912494c7298c21e8a6490f70784371481390f6204a1d5c23d0755524e036806f14ad2936036806f149925661ea8958a37b1bec8de53898bae4e2236fc6590dbd389e1338e268e53045439443af8f0e0eba629c02f18a532f625b8cbc918b09f44624ef380623bca7c7c6371f1d129628684a483b704440ed44778bae11daa20c46b30711afe23596be815b099c35f4077815a01da0e9c63703a52e5e324971e8abb0f8c2ae4851837a21425b0d44116c203fc5cb53718eee4dc2a3dc74f21c929ce53983d514954dc62bb877126e121ee43d8784a8935124b68546b8816481aa30d19b29d9513620786ee91bb0ddc553478589422372234c437087211a2377c7850ddd50fe1ea8814a84b5bccb075417872a4a729b3c4ff2fa54d662c385f491bb138c9b34189874a06241d5470f8e1e4d6446585a511b94f8619093e0a3ff14c4bb191fea7fb0ff4a0b53bf8d9e2e8a264c58309c613229c7c377148d4d5e5658b1d06b22c4a990c6d727894c1603d94c0a5e30f5c1ee8aeaa56b165ca1f49d187ba2742954c39707320d8233bc26d1c2501e633b949b00f12db60a7807d02e1256e27a86d712b62db20c3c187080651322a0d4610a8149ee3ae8ca688fb19b423e52678d661ac4641525d887a2c22899cf6917c540f622e84e324b933ae20c91008e4f1dd43c384010e4d12767c584191f6906c620781af02a601ec24e41af881e06c4079857b035d1ef63e987bc875f101c0c383ae992b))) (q (q (ReplayFast.packedGroup 6 0x2c4cad28acb241e0b3c6e0416b8bb60ec492a925d02d611acaed84cb12b64cdcbc78be714663ebc6414be7ab02517435887972972236c5f389b8a4bb28d46428caf17461abca5c5255ad5e32d45498aa724aa205435790b8996b16549eb416b8bb605ac4d18cb526d505ae1d88595266e05ac5198c8317423ebe3598fae82d74cdc0b58e151f5e1ac492e53bf94661f845994d85946a31a45d1806d059e35fa3f0cd8500da1f84ae88be29b0b36146bf83e32fd51986330943aa5b74b6c5e7466187624efc1b683790b1a51845df89df16ea2cec03682cf0d6219847c18dc0a77f0db43f68bc892b72a8c4d18aa914de297c5538a69152e49541f0895aa76317549f053938ec62a8c5538a9b102a49543ae90baa6d71d8c5518aa914de2a9c5348a9b24aa1d741f090baa63f32ac6058a331666579c6574faf9f5e52e492e51539832454c6164cb5838a2d8490d8309196a17da988d86f0ec6364471081051f1130d63f68c3492b71ac44ad490f8dae243a95cc7ed184d3eb6a778a808c47188c7d64f838bb6179c95c818d23fd3df66bf8f8304163ce270acf7d1c2a04146c252eb955a55dc59f4bb98fda2bd22cfc5d70b3d243e53c8c270fda30ba40dc90f10362ee24b6cbe12695243e4b6890ea5b70db455152c7995a30141f18b2c902b205452352b78eba501c1b68a9aa52b0ac4a57525d9596566c5d1525593460b3c52f47e1859e1f82907cb0900da26e2487d56d15a5205655483e314dd0b3635882cd2f0e20542ce96e8912f1abc9329425112d1f8603684ca83571f840bd841300b21f2c91381ab3011225e43692652e711f862098059244e243c44b841300b2483c3e5869108260ec41bb8a8915261f841e78a6f2912236c47288751112454c54b96f115365704736515389421174bc647e186ee2a4c35783cb14be0f2c365869115122a4c27c87e1038a1d8c54d95c122a51f865498691151213e41668513152e1174c0497290da21f84afd4d6b873e35aa907c897121e0ec41bb89a305ae483c9c78c0994de3024549520f912e016448784130f960ddc1e58a5f0d9606042ed85e7158f1ac43c38ced30121724b948a93093e1b442eb8ac6921f016448780591e493d5e7ab88e4a3e3104c7d44fb98d5e2b827d4c79d0f9532ce65988ec9eaf2224ade4ce9a4aa27320a5c12f029515762ae948f24ca0b5ca44899a9967499457045438baa150a4b7c4051ca9244e62c8c8928c631c2487c413244d22b69e080f312dd225e46e841300b2489a3cfc247079d0c6e28086b306351e1602c87ca8acb051492e40c58e323fe202cc0590f821f1c1d88c4918961df40628afb266605ec60c856514fe47c4a92812f24c230da2b2c0590f8e031457d836d25922ed2062c0590f8e1f046258c490762159453f9815255a14742888c19184227ec61685d727ce21dc93280c52491159602c87c70f82312c2f18c49028a30843ad8c37038a138428b851d0a221c9460c89fb185a162c03680cf08ba4dacb8a8cb31b1e1e7c2b2475b8efa0ec49a544bb8ba612ea3acd1bf0d6b0334bda40598f821f1c2ed96e300b21ad4c0a92ad0a3a14446348c85146a32643ac8b3502f64edca9280cd0f0a32823acd3e72e1e21dc606886d07964efa35ac7c100b205e61bb8aa880b35b8cb6887c10f8e1be41d8933302f2605428e85110e621cdc03d805902f64cdc9db91f12a4a0f440978139026a51742a189712781150e3be97f480d31d6c50440598b2a176c2f383b10eb20f2c0b580692a4a58b40bf805916c1050e98f8e6c80d305ac44b92f1115a050c0348863112605fcb6e8b6080d31b641688068828710f4644845d02864092034cfa91f7633a46c38fb908221ad40a380690a863d5a456cb1317de31dc2ae92651399225e5848be318aa5c3c62c416b8efa26e450489ed0726277c0a8816b2c5a04bc3add26114451d66c0a84e10efa176c25c8359079e5b5c3b183cf0eb2060443147598db20b2c36dcb99171a4c94a2546d99afe3dfc2398f828973282450e8a13139e12842eb947d0d6e239443884b9087610f4a8b8a2282f35b44b7993112de605ec99996e30efa176cb6881790db6144439287310e6e01ec36c875925d64ada3acc5db10c61d6c123875900da35fc6c38d8f1b1a362c16886390caa483c4588897276235523adc35900da4b1c6c38b99087a2e321acc4cb18aa0d6462c46d986da1b6236dd3332dc61df4b6881c50db61d8cb70875900da362427d867e8eb34f9462e46db86e21b6696d89de82f34ccc3be83b11226243c4d18a89252a13842888a93152e175c1ac845d0942297c1e58a6f07ae4b6c534946d25060c2cc27926d272623b40bc87590eb61b6c36c884324ca22b41c68ae1106a561a94ad333151205ec2ed81c51536218c54984fb25295bceb71877d2da25bcc0e2851d0a220ddcb7ac9a3148e2a4c54b83592e1e297c1e58a6eade75bd4b7956f985965a0c1cb8f7cadeb1474091530796fe2fbca3e93072e9d5bceb7283772ddf0ec45238a9b0baa5f8c473c3dd11b6239cad8885514de5d3c1e58a5eadcb1df44d193e514455b8e2ed87c10f8e32bc46e9815255a165428e851118ce320c5198c9708ba050c599817b276e54940668c9f0f0b1e14998887682870f74b8a814302e111de2508476a56f064c95b8b60adc33f1c7c4810b1b21) (ReplayFast.packedGroup 6 0x5f1c35584c9055a0adc14593190e8113262b6856b2eee1e840c994bd118d0ef602b851d302a0164178917500ae1474c0a81c526921a442ed80090ada15ac1de44b98ed2291a1dec181023e064c028803b28ca4ff405043598efa178c8df928526a6158c2ac81a711222c742508b1282cb1e7402b805911ea1f2a057c2372be5027e02c87ca80d301647d4405780b21e743e583b10992015c99998150a221e74167800900ca1d641ac84e1077a01a409785e700b2176c39e87250e62027c3b185951fce02bc9da841080d34bc43be80690a862c945fd8c892e1e31da057c07b0b2a176c00482c1057e015413c823724d6064c0be93b5062640fa04fd2f100ca1d64a2e879d0762033402880af2aba06ac00e82370166027c0c9828b02ca085415d8411153e17241cd95970ed6495c4679584877b1df41de84b886b3002403284c900ae4cccc0a8511059e1d643be93b30e7a13841e584b90ec60d649ab83dd2df21b6a3accb331466319c6418c972c66327a264c79d00b21f2c02b9815276e0024066806526661444167836925922f245e18bbf09922f1a0d5cbfb17c62fbc2648bf680af06ac02b83b111ba0ddc53789a3148e239cad9832321de2a4a1dec77d25e24d5c98389d105962e34b878b928357176c004814300b21e740d540578f3a01643e583bd0302176c02c80090bce4ccc46e95d700ae1df41e583b12dca0e7416596ef0ed20f74874974f0da245d4463884f0eb25cba3b4c7ed16490ef62ed800902864ccc8f842cfb02a16542ed80092bbe545c8fb848b0ed1015e29881c50e7a14443928d6b2b15014e0298057234d06ae99987ca828705ec0a1801b2bad050e0bd95d72862002c00c80512c6d01663e380591956050c02c83c9079a10841d887c70f8a32b460292db15464b4c3f68b2d258e3274a3094fd251d050eb5687630f8e0164c348421266e0f243e292c71f6501663e28143195e050c1e683c90f8e1f142128009076256040d58aa92696328406c86cb00b106aeb5681ab146a1a441de41ab97460b3c3588ca10ec655e436590d882870f340a18ba1001210840d5881501b21a441e487c71816319c64f8b3307c613049b28c8324ce517a0a1c1430efa002421081ab102a036434883cd07921f1c3e283b1073a1ac4260945d2f8e236c472887511121f8240ac1ad02265b3a3f0c6b1102a06cc63b8c5d17f62c9427c920107c63224289912e8f435a243cbc03b28c90e764898a5e828706ac1e683c90f8e109421080090762024c99b956909820364100814283570f341e487c70f8a10841d881ab17420e74553836d17a24b4c98f439d88424cdc1e681ab17420f2421280090762302c5198b33059e0f8c0bb984f17a24bfcaec81510ec604d4b6690bb21da0ce480141ab884210943e287c70f2e0f341e48009076213043d08059153606ac1b692d3179101662ed85e70a6216340e2946100b211ac24584cb2b865a14b3f839d10b906ae5fd8b99164a1ac41f181aa8f431df43e387c50a721e84969934b26d51e8629c87ed27251e5e99b83cd07920ec426096ad0f2e050e0a18b988f2f4cdc1e486b103561e5c1f18bef2d5227b23cbc76313725614b3841ab8ec642e489b82cf236d050e3be84cb0fc260fc9304059a3ee14c4051809d2742014ca2440098012050c0d5805918850f8661c877d07c11e1661287ed18ed1c3e2eb9463143622142d288e10f2d00260048691028606ac02c92270f9630848d984f90e1e5bc4289876330de3f1a387d22722ea308434891b309f231242eb94f7076230b422e878507965ca45c186cb0da24f0c9408da10e1e21d461b847311925184aa087108f0b31241d883cf17ba602c8a943e1987231dc1f08c2682d705ac27a92b88abf4a848ba400980120f2c0a181ab00b2157c02389fb189245d4a7b878505061e842c693108f435a041418f8326211e163ba8d8d1c3a041407c8f851d3a0a8414e96732a2916662eb81772a8500260d5814300b2310c02c86cb0356050c5c1947b0abe011c4fd94b917064a5c8ba96ff0532002470e455f82861e121f0c6d726fe3ee20b5c77d0d62243cad088c9119621d494292650f425f1c2af85990baa131c613414380b210841e484250f8a0f340b580d909821a441de83e1195630146408c6530d23274a2e814325210ef66428caf18d230345d18ca11eae0ef21f0c69107c25abc65a881512b6319c6418ba11816327c59986b3087a0f8cb3d88932255256e1d8958128ba244c933879711b6048c08c84e10a2603349d187ed1911244e9a58b98902b1d8c40a8a93154e2a6c357875d226d0f864ad83e1292250ec34883b10fc2499cb3d812f024604642708513019a244a1f0c763152629bc5538a690d5e4adc1f0913692b71d8c34883b10b2a605499b8169305a1384289812f023203344898c831742302c5e886b307c23482489d58128ba1f84933879711b623949d1888912251f86565866196fe0e4c5ba416b879a1f141e4805902d62e746558cad180a32041de88db250a4c3c8c995b1165905ae02c84c1079a1f1421283c90842176c1d8816b0cc211acaed84cb24ce52e45198a13143a28d43f6886b1445198602c8421079210943e283cd098205ac6c2805908420f2421287c5079a13040b583b10cc25abc1bc93bf0fda1f8451189c328c20c2411347e18fc2)) (q (ReplayFast.packedGroup 6 0x407a427c1f723f5210e0f593ec8f33099c3cc417985de05e2369c1f10da5206e07b8dc6902b00aca1f4811841e48f20f1c15b03c51f8e00487d28fc300249464091858a02423d0c1ff21111e666fc8e268f17096c49a469da48e1a7235fc15f0d7d1e160048f7a8d7b12dc35e476b81e601ec9e047698f164fca3add4772d4a38b2030c2f905fe0182299c3dd0a651d6627b89f08db74a1c987465fa68e2f2a2d5c5152cb916162798c1a8ac3091c8fc96a50401157e0c297c68abb1094c2242499a1a0924aad418591b6061447245559c9209b47fe4533883a213c32f91bf250a16742cd95ae8a47160425e43918722155419184ba899316041d884ba898f3c3c860853b21b112f62e88c948977174425d416b82d606cc03d44bba62e52ea253c40d266d11e6c029191300a13fc44e886d27a10f8628284ff181d0ef620695aa86b33ddc2128f6285db00a47eb41798dd60fe4a7c87c30dd6508c1fc94150dde16c4a334143a4de29ba004c14306b205e400482ed280a5142176c383279e148c1fc82ed20ed0e763ae8a9a86b3050c0bc8009275506ce37a96ec829735a46b2832b1ad9050e004959f0762050c0d9869125c24f3c270814b186e31246108a7f183253dc1de414b8012567c0a181b325c223749e784e10d220ec41ac837715262a24357814a86b30024acf8f2483670024acf817907620d641ce986f186e310c6248c2114fe174c0d986af06da22145da88e125f61e643bf8bdc873b0d641ce80092b3e05e41d883e125f645d21f0c8dd06ee2a8c4d18a4705ae30221cec0092b3e05e45b5917486b30024acf81792e2645d2184c377152506ae72d81ab21b50b3e6a08d4b096e33420d8cdd91ac612dc6f141ab896e43120bcc009076205e4a7994fb25c21a449e784e12b3e06ac6428aa9195e328463484c9195906ae0d881ab18ee327c64e9389191106c6acf8a93154e2a8c9c48a96835706ac3f68133192e319c9908caa83571fb46414179876200240bc8a351466567c4d187ed29e6288a0bcc00929e60024acf81b102f200241d8838328a20f241e6857f2b020b3c1ce83091536328462e8bfb035601b4592814502ee4e741f18810861303043b1875d1c4106ae00494510ada03dc0d542cf990a2a4c63b8bef03660db44408bc3237e4b4c9ce8b12836305e4004959f190600245538c9f0bb60e0c1e681330b0a181c6338ba128c61384036843d0182221c25d886f192e12f42889267195506ae8bb91a5083e0ab4b4141798012567c00494f302f229fc0048383183201b407b96c5184230dc2c2843d0266518c443888b10d21f8c23c856125b105e60bc837714de2aa43c080f700120ec455381ab2dea291cb77855d236a144455141ab9526176ca28817b0b1a164c431876315362a2421e95c1229105e60bc8a7f1896312400483b129e616aa0bcc3cb11ba0ddc5498aa914be1df41b4947d14d2239c93b8a4682d7102c3774143801253ca04fd3dd246901a676c80fb21bd0166568881a80af39f489881092179014e0a2806d25850026004805700b2014c0238a7e80a7014c167805300ae01641d892ad30de3124625945d249223944448c21183239b461b40538012015c02c8a7e8013015c2ed805900120ec403480530d22027c3e0816b18863084a7b8c190bae13e41de8c372de207147f68309243630b408b818d02862f743bf948902ee236c29986db1a6d05ae02b805915f6014c5c0809f80b2027c3e5414380ae176c02c83cb03562e0a04fc05300d2015c02c851d038a312c3ad8c3680a701a40af80570bb60164004806502f2050c0a2809f13f6310c61085d70d5e25444a992c3186e14c42c691f702d62f743bf817724de550c5da8c2d0eea129c029416b8b1a015c2ed80590bce06041e591ff1706030470e41438eb2015c02c816b013e2bec2ed858d001247dc0af8143038a122cae196df0361027e0bc809e82d7015c02c816b15f6057c2af416b80d205e40af80570bb6016400483b1098e1e140a18c5b2bb613843b483e102d62e0c1e5896c82d7057c0b5835918611da661a8c468eb3016402b89fa8d9f210c93e44c797722bfa0bcc06902be015c02c800900ca0ec43e0817913f6312c3ac8afb028a30842eb86cf17ba131c5d6880511b6154cbf446cf80ae016461083b107962e0c35b8ae111ca21c4367970d18591d6662585ab8fda30da263d5b117b912e6289913e80d30164624805786ee01a434880570bb6016400483b10a8612e49138a9315121abc27c814b2de2486c0e28309112e2a5c08b887708ba12842d584c68db7351c3818d1282972a6cae0814a8a87489c55144c98d5e0ef6099870e80d301a402383bd08ef0ddc4d143bd88ee0ef4034804700ae176c2f383b105ae0ddc5538a47181206041e586cb158e297a25cc37700d2011c553447780d2011c02b8f2480a7014c04e43bd80d24a8402398088297052c3874069813e015e02b805900121f040349815255a0b3c9d98c850ec60ef46508c690eba512a1dec76318d6328c21e95791f790d663ae847682f3176c999814280d31f040bc805780ae01a20d5c5e70a6251846b5885c82cb1ac435b8b1080af015c02c851d302a45d402b851d302a07140b2805911ba002434885db077a0f3c9a4960728ba46a406682fd076212e41ee806500f606ac0bb835911b6) (q (ReplayFast.packedGroup 6 0x514475952a8d6b0b1435a86da900b07f4b0a47c38276528211ec1bd04791bf63cd90c721a21bf4869479b8f361c1c38090d68f37221c86446dba0d61c14385915a8d6b1c0c38691508ccf334c682459b8b3637a41378eac8b3709ac1348df28a47148c13582691c39148e704826f1e8d10bead38f7688530fc492d43cd9c1e384c12e8e0887070ce47ee42fb8eba148a17cc731024504c68cd8e28825304c4a85967881df0a6414b846881c73d347eb826d1c45037617d80ef02520be41c183cd2c7659a421480e325a601ec06e951888530e0c17d8ca7079a03bcb0f83cd025203bcb2383d105f259a421787c30706320417d842912f6532491c88ce88530f3409480ef2c7604bc17c842f0f860e0c64082fb2c3232a42ee8c9b2776318c5938bcb0eba220c70b43838d6a0e0c21492d3177110a61e6812901de591c1e8963b025e0be4553842906da587c56d44298b36173c641438381de5724c0383cd025203bcb2382f9085e1f0cb1d86b519020becb0f83d1025e57b4b34929d29924d7c03d92390ec651a462393bb23d22b441c1877d0ba2199ca36842911d213dc54446cf8b12174449a8333067612f235acc81025203bc17c88bd012660a41e6842f0f365d849f587370e620894ae3805b016249aa337c1511c820d7217dc2fb0251199ebde859b0b9e2f0a094c3cd0251167e2c494d88b37162461594b5028a058c44d8065237e1ad408c442994ca31dc57f92c0818f003c012812b018d0e4e072930487071d8ca529585204a43c2094c38301de58ec17c96691bfa176c0cb85c50b8e0e4c094869101b2109c0a080410076259c4429693044d0e4e2ed8595259615d21c1c0ef05f2109cb5a842e85e70ab408f414f829e28045028a3f14490b862c8882529c2595c33742b98b3656fa0a7ca11029d05560a2941e829f206c63084fb18f103fe90f8155287203fcb2080ae81ff50e4a6a40ef81de0f34b1a40ef8cce03bc07f82fb05e62f3c2ed83cd28b62f444ef8ad9029e2f4c3be82b9177e01b42c582e1300e109c5d483d102ee5644ad8880f100a1b3a15cd5db17862f1cc2e82b906bd053e1e687c507065b1c35f8bbe81df0bcc5e880ff05f60bcc5e783cd0bb6439c49e893b14d22fdc2ca814f0b3e04ec90b80830ec62efc59d868f280e03ba0a7d53d029e10a2179c66705e603fc1c987c5300e2daa2cfd26b08510bce1b682f287270f349ef42f381fe0bcc17d83931552167c523465f9e9e518a1c9c0ff05e60f342ed90e705f62fdc2ca96ad302a1384c03865f072604bc09a87630db60f34a2e8bf7188e06e4434802711e3020c771486992d2260447889228db732b46428ca1181a31a435783bb0e1d0e4ea9e814f0852248c4c583931295197e2ed95db242e01ec214813524d60c4c3b181b928ad10a63f08327232d0bce1e6842885730f449c641438eba04cc94c40ff8cce197c07f8bcb194e30d459340ff8572197c0a180ff0b120bccba085d111361b6c8df8bd3166a4eb4606465f8572546407f82b90cbe0bcc2e888690b125d040c085dd079a0db45e9877d2fce1aac17083eb289e08d43c49399051258a4b11486993a2291a0a1c143154d03fe07f8bcb194e2c9cb018c3481ff0ae45dc82b92c060f342e881430b12516cba0889b113a227c8df9265101221a44ef8ad9175205dc94883bb033e4b5c17080cd00ca03fa434c2b92c060db40a1ca690286291a333c3cd05c2614a32fc2e1079a614c1e682b90cce109c1f5886917fe197c593486990d22ee2179c96d16650ae61e6980719020bcc21383d12d92199c15c88cf99522f2c64d8ca717fe33a49de42b9879a0bccb64842707a20ae4be0942b195e28cc6058bd119061db4b1842b9af820ae4434814d10fa2b1c5f788cf277a2f245f38bc2919f23b44799265253e273463b88cf18b92fbe65096cb17492b1e3d58bfb22662fba434d7c105721d8c6028ac724de2c945f38b12857346dc43482b913d9199e1e6866719010fee1fd93369903601c1e68ee298d749ec64d4b6b98162dac5e845e58bca4c8cac84c47a8ae4a7477d43ab86663cca188c18b233e487401383a906220eaa61ad26f17fd201e403916c840f41041038de0984f0024bf844298f8a10a2604c5690af205c25dec36d17791d2e3a5857c980b2fec60685810b9a1b6a5fbc3cd302d2f9e27f8ba4977350ec553465f8cbe32a25d6c36d17892dae5999347195d2d9e94e948506252b1e5e894072d15239e27f88e6864f5b7c193486f9efa2b1c6bc820f1e89062e0c5801d10dd2bfe3ae8e0d11d92b466348ca126b63212563cf7d040a080c6c5459f954e2a8c2cf8a9293e3177497249d1955229a45499367134525b6be18aa68b3f1abc2cf495b9b0636443c78d8c926b16240a292bb2969244e06d82372b6d0f1e1e38fb8921f1a6c37b46db8bea226c36d95b125d22ea236dcaeb0db62b6247acb7528362e8a473c50916210b5616a871291c30b54a0845a386723b6a06bc5a301ad034e03780d288fb01bc23e48cf89ee54b244bc5091b911c4e2f885030cda1c4a449d5031f2d222e7cb83491ec1222601e9754910f1bec8654885aa420462440cd6304223a2243bcd931f16041471148718ad61dbca68486f84762d9a1e3c4fd078d21a64348a3490db10c494a8ce290d327b498789de876b0f541da486383e6) (ReplayFast.packedGroup 6 0x4f6029812f0cc504869378b7481b32a94a4040d394be034c06c858308025a6cb9481210532109a090c05301b25cdc2c140d996fe03642c183771706034c1fa953b139d03662c183771706034c029858917425d0444d91bf01b205149e58177033e033407b942700a61dd41fa85ef2c4e2e4a069cba300c305cc0308b9900a6034c09d8a5f2f7a2dd40908b8306f22cdc5d085d124a2132c5bf412180c22e64069813b11d5034e0b98061173217740298ba10ba2494406995df154a152c3ab9481076249cc5c194db16fd034e0b9805317421744928877d00c22e642ee80d3027a0ec40ca818116fd034e5d0877d02e6034c0308b9900a61d5c090413d80a612f42c48a5e824347645c389cf14be01b436740d381a62b2c0298121174217449288b7e824301845cc81810242177452f8933054e3cfa090c12100c22e642ee9483241104860978053027a05840b98121076206742c48145185623640b1806502320b1420e855d170506760308b990276297a090c061173204ec52f817302c224cc09e8061173204bc0298589028a5674bdf8c2b02c623cc03287a50da211a491c8053028a5ef42c48061173217743ce837706f22e0c59b82ff024213842fc889b237e06842ce819d026215a40f188f4833b5a8c5ba417381a62b2a0b0c0d315960f741f18b83129e2dfa09ec061173204dc09f89330725034e0b08b83027a01845cc85dd02e606740698a58833b05cc0b08b83027a100c99b8a5882e704f4c1b8a5e82c304f40308b99249a21b209ed20925a601845cc813d02ab05eca43807b0ff504f61b6892c81a70f3c3e1406180c22e0c02993611741018603080d3170d018603084b902a2165c09e816c81b34b4c565406196ea014c2c085cd28362b2c03088a314be2dd403083ed07920dcc06c406182aa06740b0806117420fac5d0877d0eda014c2c085cd02e623a42728b7882e70f94ae48ac280c3034c02985810b9a01842f9889b250a4c3c5be8b77060a146c16a406181a6014c2e6852b0bbe13841f98b8516fa2e44987845f11da05cc5648061296505ce3c0876d02e50fce27080d3060a2e8416a83eb99d24c3a16ac05316ee2deca598ac32f7a528c52d419d96fe233c0ce4173829205dcb8e8172833b2dbc4e280530b9a4944560817b290e2dc42798ba517410556029815516de06744e285a7158205ec1fb847a833b05540b0c1612b922b020b0c0530b9a0fca0aac053119e2e840aa89c72b924a2456141558efa233c02985810b9a1424a0e85f31586226c0bd9285290e06745bd40d380a617340aa85f1113a499406983b10d962e82069c0d3166e0584214866100a617340aa85f111364a142c082d5261e5a641fb941b15850b5602989c516de169c56083f72d31034e0b084290cc2014c2e681550be2227c43385030b020fac4e28b6f05aa034c2d386d116e2534c56043eb80a617342f8889b250a4c3c5bf41618cc2014c2e681550be2226c94288750df211ac2f7818107922e841f59699166e116c96081611012228ca4380a30a4e297496789ca88b70f240aa80530b9a17c444d842907d621d433088a710065a6459b889f10ce46fc2818581138a19b45608d3b05aa11f4368843d08b519b60aa805308520fac0c0847b835a521c066880d16e110a65d0842907d20f249c687c5166e014c2c085cd02aa17c421483c90cc2229c401889f10ce575438986af0da21b5c4e4845b8cda014c281806f11c211ec066845b2bda137c5c447c58852132e17392d488534b4c33081550f8a202459b842909962e82404c9a700a617342f8889f10ce140c2c0847d087a2b123e2c15500a61734330925100a617342f8889f1012219c2818581138e1f1459b847d087a2de23e2c0530b0210a452d960f2f2d1b2e3ae97a28cc32e8402985cd02aa17c444d92850d962dd496086608d97014c2f7879d02aa1be43e49582897312e45d04661ab922b2a265c887147105565d081550973014c2e697e114bd0fcea07805282ab2e740aa80530b0217343ce925105de470447a4155a5462b2a09ec053025e4c7446b40d9a7ee109a029cb9b027a2e0c3e285db17422e8c49d8acb00a6297c06c95d92906198206ccb9b027a2e0c2ed805314be2ae45ce8ba102aa2e643e28ba30efa12e40979325272e1abc5c64053973624ec5658ba102aa2e6406c8053099505565cd813d17065ab452f8155159605ec1f9858386da2dd20aac4b901b22e6c26596ad14be01b43e28ba30bb600240aa94d716fd12e65cd84cb0b06162c5cc96ad14bd03665cd813d1706132c23587c51742176c0048ba3139e036497b8b9d171a1b2cb608b9909f21abc435843d09722e4a09ecb9b0bb6002409e896d08d6241c4e7851d038a2e34b608b99087a3edc27196071725241e4b6813d120e259c1ee8b9b17421df42ed837714be6054b5684e10a222e645c6945d172614ac0678a4d268a05d4998496d89962e6a09ec41317362e843e287cb0bb600247d394d70279259e565893b973624260049858920f2e8c3e2cb9b0f8a2e0c02388eb86ee297a443d47f15851f165cd8ba130261f1444348cfa61e23b493289cd174111860bb84608acb0edc2b248878ec64c947ee486b974221ac36b928117312216be09250910704ec0c8486d9212241c3fd4407880e21b2434d7c10be9206e22e84eb0b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x261c17180a512910c6e3ab903e85bf06f40dc952923f21ccc16f42d58ece40fa0c2c62d0372186c0df8327030a0ddc16a8916830b0c9c31681b90c3606fc0c282d582761d9ca2b4185833a06144a48911078206e40df858928a612ea0d4c1b9037e0b8c4a44185833a0b54bb783d1037a06e40d483c103090b56aca877b05aa263446f8377064e25dc09d8918860b577c5114185830a1744be388530d560b140f1415982b22524077819d0bde060417f87cf0c5a06e430d81bf06ee3ffc37387670a8a545c48842ff837a06fc4b741a987fa0da449f415980260674011801105fe05644c1817b06ee245c9db983b306e06a406688ad131a24fc2d0890082b30da417f837702b24b24485415985fe05340ce837702b20edc2e89837179e4c041ad88f882b30f441e983d702b24cdc48c415982b260ec48542ff833a06e40df8921130e0b8e0b0832306723cea16fc1b9037e3ffa0cec19d12f105663ba81bb037e10340ac836685ab1e1caca419d80120672146c73500c10a2616f8052845b1f3478d41e7837a06e4b34947700a5078e1448fef00a503be07781e30842109406e81bd0376079c80c82ba83cf03bc0f1842501ba014c0de81b910b9078e0f180dd00a606f40dc824883c7004c07780dd00a618b431481b90046004400f861b037e107c0f381e3127e0bbc3638bcf0d6243d418f904483c706ec0df888a833b18b40dc861b037e1d84a2b40ef81ba014c0de81bf045a0e9416a86290372186c14680ef033a078ca78901304aa47bc84642d5878a0ee44a6422d81ba014c31681bd037206fc1168fef245a515a116c2d501ba014c31681b90c3606fc211822d28ae0f141dc876712fa2534a6d8fcd07de0fa448b8925131a5ef449f42d58c5a06e430d81bf051a515c3b3842329e50a3606e80530c5206f40dc861b0d9a3fba116c1b9037e409c18f90ea81df03bc0de81bf074a037402981b903760b9c49381c320363f8c1a68dc3127103be0de81bf074a037402981b920f6404c07781c305ce249a0f1c19d01ba014c1dc81bd037e0e940dc83891e39067606e8053077206f40dc81bf20f60c7c7f940ef837206fc84d40d9ac02014a062c5db0012528204ec013037a50b203dc013001206840c88139232d00961e5805280430a5c176401b81ba014c147842501c5004e4c4807b28b225ec2e895bb0b1e257c21a9517122a17740098627004a008430c801b2db61534097809d12a6037402991ed018a248c49a837906da01b4494893d11fe0bfcb0e8d0b0d9a2172062c07b2b7615b42ee86270c5627c4955878d3031027603d84352a2e0ddc48a407b80f602744c4407b818a01ec07785db2e2e257a04ec0d903c601b404e40d9818a03bcacf8914813b067403d80ef018a53ecacf80130036176cb8b809d01b2002431386191ba21e3c3628de283c701ec07780c529f623fa0cec07b01de0314a7d959f0026006c2ed9717013a186431080d90d0e18ac3af843522c237948a4847312bd0316077807b033a078c28880c483c7564c0cec0d903c60674b6a41e381de186403d926912be03bc06c81e308261f2c4b4948d1312078c0778009086a252c1db89810d5e441c21e897283c703bc03d84350c4e18640f1895712ea037402986cd12d608b43e38985126e37f448180c1063639fc285843d12c108b6077807b087210dc1168511272908b60f1895701ba08b20f1c95301b203bc06e86270c321b1c4b4898100a601ec6fe88ff051a0c6c285895e81b30364077419d8c32189c36280ef001201ec21c850b23163fe415282b102e503be0ce895330da25a4077897b00f610e4af489731ed2257a077c981033a1f4c30c86270d8a2624315875f00f610e4077986d21be459416b87090d5e458447d93692da903be16a80ef03c50b560ce87d3045b186431386c5131218ac3af892f0609078e17188fe81df03bc162819d0fa6186431386c5131225ec0f18509287a229c4508803119a0b5412389690d5e4d443d490ff212e1b4434c8469045a0a74066882f20de55c408742d580a611e44b441e38b9a17444ba419d81ba189c30c82d50d8e26240ce87c9125e0e4a0cec0dd05aa008400986270c321b1c315807b004a006c0ce81e31a161bd49fc9729062d067616a80dd0c4e18643638013131224bc1c9842503390e4e31586190ebe0c16c36916485ab2624839807b087257a44af80dd00a6189c30c86cd051b10d44b9896911fe03046df40d980f6144406c419d851a0672034c0691d250a9e1718052851f03741008052851b0b9c0e741e381ba014c009861923da21720d0c0092715067eb018052833b014c03080ef1c5905ce722828d00a5058e3b593b682433d4c18f8f3481b31bb47fc40d39ece53047bd4061851e403c029c16301a6014c06c8b83174201840a892ff17321d8c99294a71fba04bc2108337278e05a41b290ed1e95018606c8b8302c601840b9812107f62e8a0b9c0d301b22e0c1e48b7e82432e840908aca81b30da420980d3079e018402985ef01b22e8a0b1c0d302c60f3c52f858302c62dfc0698ba100a616241d880611746509c5ce94e91719058e06983c92412297a09ec393023103669228b7481a72e8409e8b9901a603640c0927e81b304f45cc80d30276177497f8b6701b105862e891aa827b014c8bc889d0cf204f429c87631df1) (ReplayFast.packedGroup 6 0x57fa389c2472b1916e62dc80528ddf091ca7a46d7848e51d2367c24710151b3645580528d97091c8e646c7848e470a142c28500a50a061408052838f071c02946c3848e47b2141c28300a509fe13f805284fb09f4029427b84f6014a13cc27900a509ce139805284ef09dc02942398472014a13ac27500a508de11b8052839f091c0e746c18d82014a17ec2fd00a50bde17b805285cb0b94029468b848e1b32122c24704890a46148805285170a2c02941c98392014a343c6c300a50a1e143805285eb0bd4029423b8476014a2f2c7810bc919deb2182ba8cdb5c8402946698baa1d741ee877d2fe5198e91387d28cc30044234465f84ca3a1a314ce0f04ca3872263c629098e098c1328e7f1d1a14ec70144c7898e09bc909462fa82e607c01b462d806e4744033462ba4062dca314cf0d1bfe099c79191070a76448a07fc6a30841004e00980fe847b004c11e431180260c42313c0132c8105e600981788c43004c334461d80262d9230cc0132c6d17e600993708be3004ca2645a780261bba2d1c013258916860098fb08b07004c9aa4575802621422aec0132ee1155e00991708aab004c2ba454580264b422a0c0132cc5148e00996108997004c8c144c1802654ba25cc013243911f6009923888f7004c9794469802649aa22dc01324f110e60098772886f004c945443580264772217c013232d10a6009919e8847004c8d04421802618ba013c013004d09568a697a504aa155220fc6790cbd0616888818504d609bc7194207840e0824985441da1a242bc1378e52837f06fc71d43fb8c3a1e8a1fbd40717a10fd600487ce86d70dac5da4235846a014a1f9c46b0d150fbe1e283bf16a10fb660b8c15185213b461d43d38f9e1b9a01bc3d3066e00da033c3ed066e019a1f6cee1063e3b6a1e9c5a31de10ee632491ba874f231c5a7438d871a33dc67f438d863e0ce469143839a0a0ce46a84359a0760ce48ac434d87063d3216ad5e32c260cec16a4347801231aa185c42f1f150bfe21282c501ba014c7118f4d04a60d62114cff12a720c7c190822885ab3c4436a4243ab822a6a114cef5049a37da0e6c765151d06760ce90271c7a09bc822419d833a3a64892419d84d609a47474185a06a09a474141658a4619da092cf9d04de386200dc185039a3dac06e8053033a0f2417f834d0616006c46081cd030a0e9c1d8842d07a2090c114838d07ee211409281648487037402983ed049e096c85041cd833a037402981cd005105960b282d4839b004c21083c9033a006c00880dd00a6073483c920707a60d1c30a824323da003c9c183b8868f006c06e83c9039a41e42109207033a014c1a383b987722a421a3c01b01ba0f24122800d23da191c1e98053033a073483c8421240e0d340c283a72336002445e94ad068d0f4e06e8053033a006c1e481cd20f21084903834d030a0e9c8cd800922de5f341e98245068e263ca3880992b690d1e0a785291ace099c73a83471cb9061600d83ef079203740c243ef81ba014c014819c87d70fac1f683210f323c121f6d0711c850fae6fd824f04b60c8472543a7803606741e480dd28e6003406e80532d0a0e9a0cec4c11fae0f2406e801b0982014c212819d28ea51cc8e1800d2d0a09141e7c3eb06420f3a0cec19d09825a5c19d8eec87970f2c19d832121e5067621283c90036130406e8053213a06741f5832321b23a34126909487d7428c72f824d20f9067600d80dd2f9a45bc1e4909d084210948cd84c10012473412280b107a60fac160962510f243b40778ddb033a44fc8a88d671022452a1f5c0090f9200242f586f50f5a14940778d4323f90f4e1e480dd003645bc12280b12f9a5dec210842500120fac08f96431dce0f4c28f43eba1da0fa6154811887a71bd43e443af875e3cc21e7cdfb1e0d0f2e79783231e2d0ee606e805306da0d321d7c32121e90e4e71590a304be397a1a6cbcf0d661ac45e24327b03e3c0a136d49f2be106fe0df826d21b2097c0df431ba3fa33d4660401b8982006a17fd60d17da1ac45f842e39dfe099caf842df99e633ec65f42d5965e1acc58a41bf9d1a098472c409181224d0a0d4d4c326f2597a0cec0dd00a613041e48ecf1be2099c1368eb91d56061617381cc81df0614077819d09d213cc63c419dad720616af5818509e213d45074185abd628340acc50918d903be646888d09fe31ba052c0291f850046008801f81de254200cd04f2f4500460ce8019002206144c381590c5a186c00f81a90796014c3b082de803f0ddc4824011802204bc4c3819d294e029200cc369037e06f416a83af002204bc4c381850762067400f801905c602941ff85810eba15044a142e3837e06f41d78987030a0ec40ac819d079649dc029890b128216243be84bd0eae0b7a16ac011025e261c0c283b1033a06341b489490efe5f54052938706ee242a052c13b12e100460118011003e006405282d507a20da41bb82e312364cdc48542e3922260dc49042d585aa06744c38185037206fc1bb82e30636160417f897686370c6c93a42ff85aa18b4bd8891885c717441d8862d037206ec0df8557058a0dd481f8757267e49c4110892a85ab06744c3862d05aa1dfc46f82e32f6225c2171c37712210b5605282d5123e060417f42d5837a06fc1d78948814b18b40dc861b037e0b540df81b9033a)) (q (ReplayFast.packedGroup 6 0x2542178a4528fe2c8c08f85412a45155e14184e101ba05ac2818053115a002458284e32cba240a281c16b09d703740d1c009187905ae0b584f709ca0a0c27080dd0346597461641a3915a014c1bb811f024603945818095148505ae14184e1115a009435583b102d6068c58a8ae30efe5eb4472929f2f6629043b2811f160203942758b0c834703740298c2082d70a0c27088ad02d6047c58880dd01ca002402984ec82d70a0c27088ad01ba047c072816b00a6140a0b5c4e1115a03742ab414f887256b202bc16b00ae03743fc81a30506009437686d109c254d40a78c1f2cba225a0a7c4e10d56014c0a788e7162a245458b414f8c92192c00484e1296603cc9db814f1342585c4c78bad190a4d8463b47f98346037402b86ed09c20a0c00488fb183a52cc07993b70ff2585c2afc3711781068e02b86ed02d6138400481a3194a1404368800901ba157c61e41a380ae1bb40b586d109c20a0c35583b101ba13f427f8025034631145178053115a2cba0d1d66f2f5a236c942965d1225015e0b586d109c20a0c35583b101ba009402b81a3123213fc2728c2f13ea30c45f08ae1115a236c5fc95649233068c27083b118362f546128c2309e61e044f997ad115a236c578928516621e920d1c4e100a6068c27284f3099e245450b88ad162d24561d8877d2f5a236c94287a52a9a0f5c45689e4899f28544568b1483470ec40d18c7318ea2fa42e884ce8347014c27083b109fe173c0d185e111f2133e3be84ce91f32b9445689e68bc328844568b208347287c4568b1e80af00940b589150da20a0c35580090762037465287170e32015c0d18c2919222fd464985d72cda133e1eb93da80af138400488fb18fe2fac60e88ad07ae283c02b937508124edc88f41a3801205ac01286d109c20a0c06e84e90942157cb3e8c3f18822f644fb8be10bae22b457b8177180623e406681a30bc2133a47cc009023a23e404b8a7d06f2241a2afc02505061aac00480531236300448c855f115a2ca248dc009165622b4515491980a600241d88ae111b64a143d283d107ae27a4a488ae6922b1a6c37c96910ded244e4fc89eb307a28c20b5c0dd0dd61f8c0b5490780122adc0298b4c8aaf53342ab4503801213b4281855791f6139c4814503ac5e13c460d44ed994a58bc60f416b850a05ac30b86491ffe3c0c1f6c12b004a0c620b5c6eb0dea004400480dd02d6155c2f883ed09da140c5ed94971889140e00493af09e230bc5eb926f176113b657b8af309e22be21f6c0dd0dea1bac00885f107da169c15b816b0506002402984ed0a060da456b450389c2142427889b315aa047404a8371148513b62708ca5179e2c6c2798371136e2e5455143ed80120fb402984ed194a2c1c2758b1a89db0024281890309da2c12281c50309e22c0a481c0091632014c61448fb80122c3c0298c1c911300244da805313ed18961cc862490fb0d748ba43d380120f4a1a3c36915b1014e029887d30f5014e02983771111014e47d805310fa0d1c657925125fe5f0247dc87d231e0dd45b448c78676574a444caa710fb0d1c029817707aa0ec4334c77f0ba2541a114c0110a6e16f42e080b908d22224114903f248e0a2a2afc00914510d1e00483691796014c1ea837706ea2a845b1855f001232a43c0815102ee0ec41a38ca710fa4bfc6318c9b276249822afc00906ea2d8c1bb8aa106d2463c5e5453387625a321a3c7572bbe0d1a24ed7290eea231c72a4053920e23ec02984131205014e47d8053120e157c209800907621f3497f8763068e329c6548c9b07ba19a489e8321072a43da029c55f11f6241c29982c500a61dd400484130f9a009424e83970615014e0128151255247e4029961a92235f2c1b1453391f6241c20980092e6a157c47d8907076214cc0c092fb2a4a1d8c650890baa0232ba483c8fb0abe0da401281812a4a2f441b4800907622f2c5e488730d6e2f0a482c13b21c923ee48288fb0abe0da48c78ba8920b0dd45a048fb981a0ec447d855f18164d84939962117f5157e480837700122a841bb8aa7076200944828aa90abe1adc549490588260da45348903801249122afc5d107ba157a480c37714dd23fe182899491f700245ff48f9812a046a47ac6a10d150796172801104fa07942d148eb8b122b72474d68504892386b108a2291b31d5caef9584919f32cc98748c782a255f2460d53f2f8a03e472846fd976629f236dc63924551ad637e86b50e121b6a456c0e1023d22ae323874091471f3472347a18c6a11cc3d0489f9cc6381c1978e9290e745e43ae8872911b0f04334488b8eba19da443cbcf0cef327497f8aa282c704d409c801102c5091e123867690f3091c83c43fb848e46020d4c24707f5014e12381a88027004c02940af815e014a3adc2470eb508f611e805290eb244c0294131848e04c2188c31100a521b6a4a80528317062c02941cb848e072a06ec0dd00a5061e0c3805290d7091c99c4867848e53b2428d51d00a5211612397cc9023091c84e480d848e5552312c2470c491ec612387b09017091cb5245a38b46014a404c2472ef51fee12391e28d3b091c34e47cf848e2e5a3e4c24730cd1f1612392048f5b091c78c47a3848e4a5a3ccc24728e51e3612393628ee75cb4029476dac92014a3b5c2472f011d96b9280528ec3091cb5b475f848e) (ReplayFast.packedGroup 6 0x1bb414b83eb046a090434582350a221bb414b83eb001206f43a187410f8e1c4c25485af0b66119426b845b181245d2254c2350dda0a5c28887410e261d0c3e380e504820fac1568009037a12a43ee966b07c212fe0048041008a538c2639705144631dc06580c1097e13ec62f83c3182512fe74182651ca112a628881810a890fae32688aa87c31b0caf788aa879f35d41268d5286b30f843ea86d72cd61d8c25483eb06b21f3c1e744a98faa1b5c3b185492cd61f140ee917e87c30f841fac799001a25fc3ea87c50ec65a141228397240e0d641f5d51722e90f8635586d70ca259ac1f543b99cc60c84703424f9c92093c74743a79c463f5c1338f8a86b31e6400683c911d105be2b3816e869f1f34927879e81ff196c07f433790860e9a196c32d06720c7c692432d9a020c8c67c432b865a0cac7a5832d86720c7c7ca432b86463cea189c2ef00350afe7ce8e1904d23d0a114d02d045244d2142c36905064df459d428380a62aea13ed02f08e63692114d06510c639f2113cc77144613fc2748c8684070414061414b8296080c6c4810301fa3562101c1011181052e0a597c5021637aa0f2d57b1c6105b625f8d271a060cb46a7414f801229ec5408a6d174a29f2077c13908d261e42d0409590560d3202bc81d0005004e077816d0d0e47d4077816d00260a1411487310e32053c0958057063245a41ca81e480af015c13e828302da08a438c828500261cc40a780ef01ba563c0128094829f053c77e833b2071053e19b83391e550256ac58011025600ec01387530a6a4a748fe80b3057e0d3c15e405781de05b4009828500ae1cb439583590d0e47d202bc16d00260a14141800901ba089c19587311b121f340b687190e6203bc34386c1012a004c13e82850506004406e879d029e0f848fa805704060ee4189973f08161d4c0f243138bba0c4c94e800f2c990cae077816d0d0e47d4114c2850699051e02c8f2881df051c0b680ef0e620a14373418d807656a40504147828e0a14141852c828f0374141828504fa02540b686c10d0e03bc01281470e621cb438d86f90655051e0c687310e5a1c6c008958b07ea12a428d85150226028437282bf057a08a40b38469017216dc0a396d8895300ec398809b027610c63b18ffe87eb0044110868307ea0164208956087eb10e430e87b6865721bc6c98fdb1eee558c71140ef87ea004c0778ee906563e421fac28500263d0a077c16d01de1a1c06e83f500263f2400480dd0f990fd6375876327ba04ecb7f917481df0a140098f43002603ba1f0ce331fea401c8199037015621320b6c16d050a002406e87d32d023ffa19ecafd067a28f21dcc9070772014c5a88b4b174a2cfa1dccabd156a2e94555433d95be51fc57a41cd8eea0d9a0b6c025039a009414280dd2cce5ac48dc95232bea0ee43f1937302d90736b33831482db0fd47814095812a05b4b33802525920c520b6c095050a05b439880252592607c94e8f0282db004c7e480950012037438c87cd081e557c21894aa812b037404f809481df3e441968fc6813f00243e687d30dd6557cc1d9174812b025400982850022037404f86c10d0e17c4077816d259245d20b6c0e701da00440a6846902d903be07980e7299617b42b3856d25621b9c7ff874d23f9027e07980e1001252da04ac0dd265e4edc8ba408d9f02386407d8e9a80af401c19c90cc802709f4141800901ba015c0468013012a0cf41f088fb18fa00945f5877f039a31b407784ef0d82314426780ed01ce12a404f8c7727ca273454788db307660dc9428c7f25062f0204fc6870bda05ec008809f0ab9133e00482bf276e1024547836d1781073647d800909c2463407982bf276e10242af81cc87c3025419e808d0012283a19ec0950026014c046833d099e0f844d844cf89e631c21f0c0950026014c04684e105061aac1d88025099e27943bf97ad11b62394942929f2f66266cc1d9837142e4a0c4ec433d80ae138419e80f309b61f6c26e433d812a004c0298b12812b004c029808d00ae138435583b1012a0cf427f84fd07c246344db8025137626ac3bf97ad11ca4a7cbd98991256a0dd44d243e1867a139427f801300a6023427082830d560ec44d98025143e23e43bf97ad11ca4a7cbd9899d307660dc2f088cf13b50cf619e8009011a289a19ec0090a0232942748c8f012a004c029800926262c9a04ac01300a6023402b827d0506002404a833d09f613a45828c5701e60afc9db8409177a2a1a19ec08d0026002404a805704fa0a0c06e8889140a138c50c80f3057e4edc204899f06da277204ac05309fe139427b8a03135e03cc9db83771331004e046800901ba0f84009833d09fe1d62009c3e101ba002402b808d012a1a1c3558c3d01ba002404a84e109fe13942e789fd13ea468c9ea80cd093e037498989ad00220ec401289e30efe5eb446d91bf27c6607429589d7144617e400943e181ba002402b808d012a138435580110762308c60e89f30ba20f842798c1b23464f5498980f101d6127c578802510e62f5463b97a10aba153c9f44095812a05ae0b589f70a0232920b5c4ff09fa27e204acc1d112e307a046c00901ba05ac0468c1d02d6023427082830012014c4568b0e811b140c029816b00ae138413e8283001200944568b2915ce155c0918011115a014c004958b011a))) (q (q (ReplayFast.packedGroup 6 0x332465d813314c5194637782808b5716ac696825b198d029e0538531277115562aa8d290cfe331a2aac5710ae60d8c328878f0d021554662866319851a0668d8d090cc70e141a48baa8ca334fc2aa8cce8c3f15c42b983631a7e346c684878f06922f422fccd291a56331c68384b703fa2d622d5c25904ae33322aac035096e1e2c65e420d841a4862113c2271a891256663878f199d029e2d580a7092a00f42aa87992bde194430f8cbb0676333a2aac0a708d614d429b85ad0cc64dbc009827919c21dcc18c85550c3a17e433fc639096e5542331c5ad0b82029c0cc44958ace15bc24c80a70b8215c42b985ad033212543fd880d0d0a466400d917512222a7a328ccdd0676352230fc26719ae0cec68a44958b5a170405381990ace15bc24c864708d614d429885370ee6004c13c83190ece338424a80f70aaa17e431c861d015661d230eccbb199e0cbc66245f999ba35241978d1e8aab34fc66c832f1a3512560dc85670ade126424a86470b5a17040538199002609e430e877301ba16ac32385350a621d9c2aa85f9066d1876390867b0d5115562b9821723322a7c8ba40a7837216fc2de85310a6e16b42b380410282029c2aa45f98a62198c6688d171a9e32e408291b6814f14dc2988041028211ac0dc85c10b7a14d42d6809910124bf4906920b032e17e406e863104f2009405380b92d62187c30e8a9f0566556230fcd3f199e58fc6a4461d8a6219722d5c5c10b5a16acc3181968b5716ac020856f0ace126410d98268b5717042b785ad0ace16ac24c87c904fe06622d5c5c10b5a15d6c3181988a9f0374a4e82ef0a9e15d41e480dd0d421a2c435864d0d960fec462801b071a40fc19691fd1e6e1a922bac0dd079a153c350857501b9153e06e85ab0a9e091c0c8854f8b5603741e483fb0a9e1934a6183590d86003c18c82d48a9f16ac8fc80dc81a7153c06945f9a42e11a22f8d02b1cf209a487e4583a2fa1de42c144258b5610922dbcf451c3609a47cf44258b6e0b9c21280dd0bdb20240c845e1808206422dbc0dd084a05922d9c03b085d16ae06e82ef293916863268041039d166e00487c72cc90a3614682868aef1a842bac64d0d1515b612c8e8e8abf171c09487b102c915762cd8ea68aaf1d840c8454f8a9e098cb50454f9ec6095c70745498e761cb41484545854e1db224ec5cf30a91006200849c818f00740634541b0460a1a296c0310f41138e27195448a571a7400940ff837a03fa281c87904f102be07580ae899f17743e144bf90ba0a2a254c78d002512963d680dc850f51dc14343a987fa5dbc21483a90ed20c3421041f983f257e2166c3c30599119617885aa87df204cbda430986d2264a041c46501050a467168290811f0b940ee83ef0dc6168c0e481e28107242404189010612023c04183b311ba56ccad888db064643ba184d38f01070c242ca8011010601ea184c0091dc5023e047830912121d8c641859518ee1e74209867f094a04bc3f081812a9a3ecc9da93c8894b2234589408fa666023c1844073802205ec03994710c31116e2ba8618882f07cc6d743ef8c3e184c175887a84bb51dc3998060848f05cc3b09476848356e44cb41fb9c423f1c0848f888207014404e408d811a040c6f381091d2d040e081950e83db071c14841a98a221bb4b5f851105520a5c12081ed03f63d7c0d441fb8bb651520d4c6ed01ca0a5c12082470bb607ec07884bf04ba07b42888d8901e60aa4156821f0352270a12ec00925ce1cac71641a98a2260543748009146e2d5c0d490a907ba2d3a0fdc5110dda0a5c12380b1094907b628886ed052e091c05881ed094907de5a284fb168d07b625485db048e090414b80e501e202c437684c300121be425f81f703f6097413081ed07d63734890810b009a5dcc36f802f104e1a4c3f5824500ea0604235846f2466441a0fdc1f7048e12a41f586ed01e2039414b8241048e12fc0588511098600243a187c707de07ec6e0826b1b790fbe859826b21ad07ee0f886f9037a4b743498695048a42c40c083ef067e0c9433e868121b2428c22d88d483ef1bb407880e5052e090412384bf0952130c37c81f71b324034808872b20161a540fd92dc83ef1bb407880e5052e090412384bf09520ab426180090df2105c6cd902303ee4b7434a90210e56409a25fc5db0a22605405880090eb638b40c0872b033250849b6441784ca144400483eb0e8642a46d187c7082e042c4fd44a9848e090414b82a90a22002425484bf099e3f8c7f082651fd61cac9e744cf8012133c826826b20a61cac82a44cf80120974130905d0e56418225fd0511fd2097482d44a98a221bb414b8247016219ac252c741101611960c081a0879b11941e682632b8911961e68f7b04d23ce21f5c6a10c821a2a123c241052e0aa415681bd048e0fac37685110d0e17e48ef96d306c90fae0048290861f35ec6bf81ed1af1091e06e85110949090614b82a9055a02c437685110012090423287430e821f1c25484d70b5e1714123934103a1091e376851101e20ab4154829707d6090405884650e861d043e38247047206f40e3867d013a1084252830f06b912a62bb857906ca1296c0a9174848f144414b86ed0162090423287430f8e1d0415482ad01ca091c38984a523d2219ca5485db0162119425f875e88cb202c13d42418a22) (ReplayFast.packedGroup 6 0x74cbd484ef1835074e60784e91821070e01082e504ba070c01082e505de1be414c82970526094420b872f0e6a109c7d382bf0b6e1104194846b04d2379c70581d31c1109a6134828488873a8c07e8e2288830bc4177844113e909ae6b0826b1aad094601082e50e6605920e1c2e50042105c39982510e6a1c7417882eb084e0efc7399027224e445c76280fd038613144e04251852e0942213d5ed09b5105e010816505c9067639a819c882727ec1e18a3287cb0084172825d84ba0942105c1ff1fbd07a61df81e883e3082c82481f11b71082e10581f31b510f6e1ed906303e237521edc20b082d0dae10581f31b650d8e8148fe503fe36720cec021033a0b921aec5f106ba09bc1358e2e86bb399480d41f783ee26fa141c3db07b22afa0d2c403299d0486090837506d22cea090c36b169d0086172802130c60f940e1842680430bbc010884300420b940e182ef05e20a0c209801905d60dac0a881cb232a30640378d788043008417782f10506104c00c800905d604840d287330e6a0cdc5a692bf25662d12090c2eb05de0a0c172829505260cdc0e581210c4a0e6433741a585d60bbc1788283082600641ae86d10dda069497a833686bb104c177828305d60bc400c8009169a0b9437c80292d8638dcaf0869905da1cf422180a5053a13cc96e8f5c80430bbc178828308260b9417587390e5e1cec3fd83630042006423b8443052a04841cc879e82430d74090956106962ce223bc293053a110e05280292d86040474e436385ca070c17587fb0e761c8c39783628857028c1208d88834b00245a68aad034a2d22213c2ef082600243e68f4c86530ca428297a6865f43d41978f30803300644ff441385060b9417786eb0f465bfc1b583e585de0a0c1758b4e85070dd41414385803226f21b2c0090f990d8ea948e091e8e3d247a1829705263a543fe8f34850b03f474a428380120bac5b1828505420a0c99b82eb05de0cda141c2eb05050a161758285035a0a0a142c2eb06c60a14207840906ca0dc459e42858546014c17282ef05d62afc3d1828486cb103c9db8a5686c70f4417582ef00a60ec41628853157a4edc2049174869307f41088d94860b11cc45888b510b61fac6af80c1228103a618280e915f60f7c5da43098c2e5912182c0e917b90bee12b8f76844f0fe461341e9878a2f7a0ccc3c1076629c20aac42b084a109a0a0c14113460f040d39273137105060a083090efa006426788df1445050620985ef00321e743e6814113da0edc7d3414187fe268a00cc141003249dc0aa89b8803305041e489df13f600641b889a2803305040aa8019255e26ea00cc155028200641ff89b8803306641d881a700321744936815502824abc4d4401982aa05041e48199076226b44fe83ff266e069c4eb83d10031069e3ab875d060905560a083c9044d05060cc83b10bc607a40aa878105f60f8c0bb984f13c2174485289930282236c47291bf250a4a7c9a987a50ac6154c2ac86d1034e536444880cd098a138424f84db13b50bee0f489df02aa0ec41b6930f309e23b42ce926505f626444dd814187620504a5d42fb86da268c0aa930f11e64a7c1d8984f0b3a0664008814d276e03cc07680e708d24bb450e9531141105560aa899505f60d244d542fb83d227541f282fa86934cdc1e882fb93de05540f489d503320ec49de88ed24ca5e8c3ab875d11fd05560f489d5033200441d883712f7a278c4d589ef0fda055451141e983d20becc1b830388ee27ea17dc1e9059f26e4113c05313f507a651992d303d2288c97f819913da26e41f190a5134507a63be819907620bea0ccc009144d05c6351873e82df05dc2ef85d127c61dfc44d888f2e82203c4e94141939a2382053c5730ace029c0b885c10b5a064c099c5310a6e5a3a053c0a708660372053c0a700124d32053c141026614c42de80a723ce31dc0cc856f02de147c2b385710ae616d42948c4f09be4e6c053853123ce0b3a0ccc53118ee05bc39e82ce82df34e46648ccd095e332a0a0c16f0b8216b40a0819882df530c923816f0fc6337c19d8d4e82df194400481330a6216f42b7871d0e661cd418184d7044d04ce9e6813302831d8414041338a6214dc0a0932702de04cc29880a723ce14d429b85710ae609fcc3092ef062e33841b2825b0426332465d87c50a76333a0b7c1330a62029c8f3816f266a2e3a0b7c5310a6e05060208141269a15cc2b3986302e104ce6768531014e479c2e085bf0266084c1498ce102de0eb42d583852eda0d8c0f48d29063a346a0f4c2132eda0a4c6708035096e07a41a48d1886c714c405391e706c50e161498ce104264c9c0b7c27f10124c5412d861c826714c429b85730ace04cc020816f26b90d8e6648cc7198a12541c28be486930c8c697416f826608644049863043205bcbb68531014e479c2e085bf04e633841d68555088610f41a481e9198a12541c28bf0869314c405391e7263217e20f4c0ab239e1fbc3fb91e10fbe07a436d83850f1e348a0b7d76d0a62029c8f3861f1a5104ce2d685c10aea04cc13f9326826705bc2b8857306c61f24099836d0692198c662434986420d2466a46638a62029c8f38d1b196e347425b8473150904ce29880a723ce198c33f81330642298c68d467f8a62029c8f38cd919b632c425b84731775198e29880a723ce)) (q (ReplayFast.packedGroup 6 0x557218dc13d22ea02841788683060b04f419b430389a63e2217ecf5b1b6a1bec1b58f4685e306143f142e38c6a0c1216fc10b020a380216ed6a7183909b67ad82090691068e8ba813d80121f34c1d80090346014c59381a305720b8416f81510022549c3b180f700121f4c37c80a11f9e09b4009876505fa3f5471082dd23ce09e47de813d1ee90b767c48e210df23d2c7c7820505b909b600487cd0fa61e7c0c0972b2e521c9c200826d0e320d8a16fc2e105be00243e692450572174402989b915d64a4c472929f300a2c4a170c053068d0b7e00487cd0fa6014c1b48adb06ea2e9c55e42cf8f3e004a0d1c1a318910ae63ab95df07b5068e00487cd057249140d1426d84da048a0d1c2b925fe61bc61b81a309922f7215cc2df00121f343e980a105c20b8c3cf82b90dd60b3a171c009187a00941d888730d6e3082170c2e10302549461b42e1801230f42e88c372bbe1d5c5ee8afb08c22ed216fc0090f9a1f4c050933725424c6c3da879f249a0b3c61b82b980120ae461e42cf802613843a082f702410ae65d28bdc80f311cc80486b300f109b60498bfc84c30e6428141bf85260fa20c9c8c71fa905a69758053029755d4555413d8d2e0b8a06ad7d30b3a0ae204ac0950142224a04ac0d5004a028404a412d80221e5c0b380ee81ab028478192210dce028600480d5037e09840b4812d02961f343e9873702464c64050903f027a1d8a050c16904c2004c09681bf00121f4c39b81232632047c17880510f9a052c13680d50022148c3b181930cf619f405041938eaa0cb481f8011086e0b7c210418fa3d6030a0a5c12d01aa0044bb580890326052c0c788bd03a21d8c81f4193825a0224008976b02d206fc06a88f70ec61cdcbb0812303a2059c81f414b825a0224008826102d2004c5b6842f032611a40a5931910a1052e0968169037e002409187370fa5022609c8088825b04b413087630606545c09d8009037e1f3499f87d30e3e3e3439b816900260354170828b055a0b3ca8f814a85c3545c2ee82e1008a1a142ad4303837e0024096826d27ba1f34b73917485c718e425b86bb117e000a16fc013071a0a2c35391fc825b0b7c09680d5037e05a4195931900121f4c18191750e6e4e041a18b0a85bf06fc1b2412d81aa0cac09680d52bbe06fc0b4832b2632002402081d1042e251c3e982d50e6e19740fd42d5890627ea136c6430c8e0354195426181aa09843e48359108a0c6c16a832904ce0f2c3958ea084c306fc130872b0fc505a60df816884c306fc0048367037e035400480911c0a0d3a0dfc0d501ba0f24212832f037e12fc0488cfd04c21b2c32191ad27ba47f20dfc32f084a037406a8359108a0e1206ad22101aa03741e48425065e0d4428186cb037e09b4b58875306720b7a136c26d06760b8c77b435181aa0cbc212961b01b90356004836501aa0d441cc83952eae1f4c39b871f0e564f64aee800f07c212fa1a8c79f01a905a6004975681ab0d94910802506a2577c06a83db266e103494e862f025b4c640b440d581aa00243e987372eae48840fd40d586a20d9401280090fa61c7c096841707ca4be406a83152d6257d4b9f441786a200243e987372eae5da41f2c36506a20b3ec1d82ce87b72364029986e86a30d9401280090fa61c7c096987724420d9401280092eae1f4c39b871f06a20f6c0919319006d0f6e01b931907b60d0e19b868506850d461a8929c86870d0cb6243db82462c2c181435182564614b7f412d825a5a7c1a8918509990d0e029938e802b005400b97ff048909b61a1826c86a30d44b4f4393806a18e425b91da840700ac101438587960c6c133832884c30984a9c431b86361b52197c72b0035093e1629509065e093c74782651ce60d6474983850d86185cc0883231cc50cbe162826704c60934892909706b245941c9804130020cba1c9c26704c64494162835922ca093484b86c30c2e604419190f4870b0104c00889e827b1bac0088531054e067c2f583930016005c06f813d08ca562c02a8db105821ebc1c2827923fa18b21c9c0dd22ea5bac00880dd08165b9c43a85232be90e16008847d29923b8a1b3c1850fa5098613095371c56099c19095f084c3098418f839286c71e7c1cc885c86535794785431b86760c8473043078a5612a2182c4730cae0c1433a42f1816212fa0e6c4cb03990b7e16f831a803304645b0801900a60e12177c4cb06cd0bae0c2830685cb539459641f7854e04f20f1cd311a6a1bec699407bab3e60542ca85db0012489c0fb873103c6535c478807a850b00240c841e3837206f40f1426b87b60d8a134ce7b1cee1bec73c425d842a5622128c6272c9e009a120c5db29b906160c2802105ca0bac2f641c38c2a09120cec4052d3506160e185db07ca0a540c296fb0f8215ac0ce8600830b070c0c281f7b02a1cf4acf418583860bc4177818503a727ec0418a34830b070c1f281a9052e176c178890900420b9417581d301063214060818509d232620c2c18504a24b9c50580a32926358a0e9c1c307ca06a414b85db05e2242401082e505de0bac0e9818525ce10ac05182410e6a15740fb80c104d639ca0c2c73d0e660612128c55d0e6a37c20e9c1c307ca06a414b85db05e2242401082e505de0bac0e992e70e6615740fb84e9185907de60d80cf15e1074e27080a303ee) (q (ReplayFast.packedGroup 6 0x4554551837702d5051e074824d30c608540f59319005202447fd882f106a47843ec87df10720b6c1b491e50c160254aa340e9849a004c0559863042a4c64014906d20de1c2431986970122471404ac69704b612cc8f4954f08d6453c83481f9219d024698c8029042a234c862914320ce18cc7fd882f00af22cc402401d80520cec7034019803a08d402b8019303e007413c828e80af007413c832700330064b5780e9012a0064048801d04ea0374014814f02d205b40a3817900ae10647c540578ba2007413c801304ea00a41d890bd1cfa44e4816835b05a61abc02b985e82f300a45748377111644f20a3c09500a60244596814f0eea006401487b90ef605b40748169012a014c048801d01ba0ec40a381790b120b94bcf41798572291a0a3c01d04f2004c13a8029028d05b607481690ba2053c04a8053003200a41d887570ec617740b687750f721dec3c18795120a239494f97b3148d05b6048809501d2053c0b487570ec614e402983b102f219dc1d8809500a603a40b4875702f200640a787630bba05b409d836082f3162425d84bd0efa2bba0b6c5d100a60074009827500520ec451d8a4b25260f5c92b88e5217a44e42a9929f0e1617ca0b4c09500a600245934147828e45920a7c2e1012903a604a805301d2053c1b48ada829f02541bb809501d2006499b836914d503a600c96af012a014c5994095803a0374624801d01ba2f740b4814f0bba14c407480950122007400980dd00520ec45da816d02f23084a7b94e91a9a15fc2c38589183229fcaef9517120a054423f874a82f353dc8aa416d89fa30820b4c091003a0374621414f8122007413c801304ea0374014876330de45946218147a08e18ec74990df0e121bfc385916122ce45641588ed900d202a405381eb2d764052096c0a9014d03a600e84ea812b007406e8009187a0db41a2801d01ba025453f8019003a09e406e801100524cdc61b85dd0276577c2a59517028e193c2d34095868a006400e80dd005214e404a93370ec661bc074913c812b173429c8091003a09d406e8aa314da2a040a7875d08c2138428484f1067a27eca598a788033025400e827904ea0374014876302da05a40bc83831ffe4b241a98237055a102c096801882f300a47814169812a1d8c00e8279064d025600e80dd00520abc04a96ed02d204ec8ba4169803a177413c802910e21edc3c183150dcd025600e80dd04ea0c6c13c8094816f0c148af915d0dfe4352059c0350892475406140a780660792048c01d04f20254048801d0df209e4009827501ba00a439f948b05620aac0fa8221035a05a41144091803a09e4009827500520abc04a873e803b007405983f5005200741cc8892803b0074189879e803b007404891cb06b20a3a048c091003b0074053879e81230d6400e80910f3d00762a7801c81230e6415e401d8052007405b83f1055e18940488385108a1cfc00d401d87921d8cb4285310bba091400e91d103460be40bc801a83470d6467e40b7805210b2059c3c9014f0e640d1832904f215dc05380b307320e5c149887c814f00441cb83290082160c1cf80290572093c053986305260a5c60495f708d2354405b424f865209e42bb8029049e437a196c029074d0ca601483991ffd0c9e0148fff1e060e6494e431b802209e41cb82ad046e0c6c09f813b0c32104434183368637004c01482af0e7e09e42ee831b0822004c014873f0d060f4c2a58336863700a4204832707a50c16c1790db0df61c2486e4303a15a1ab485942f9848a1d34365884a82ab055403d417182e205ca142d0e70a4606420e6c1912c16065a0aac009269a176c0aa80dd0bce06440cb94d70d9e157a0aac13301ba0554142880900125a720aac54f0bb600249a680dd0012179c0aa81cd201d0bc613f834c85bf00a47eb41478052051a15ec0290dcd02de05b91fc851f00a44494261a28a1c248a1423f82661f4a0e6c615094a02d405b83a10b920fe4b59419384c6358209ec26504de3562099c02901ba1094050c54f013f027c7d08f8504c6387204fc09f04de18a204fcf7b04ce384a014c09f084a03740508029298602ce1ac961b04c202ca050c0a1013e109414740a18a9e027a014c09f084a0374014801b0e621c6437c80a106b21bbcaf781a303d600f413095e306763b7c6fa8edd1dde0f3c16f85ba814300dca5f80668053027c21280dd04020d640d182610052064a04fc2f10636027c050835903460984b0d8133007a57ba050c09f06360c140f582f10142004c13c813d039a08fcafe833b1f9e3f5438482bc847f3bac76f8eed1dca37d476e8709047d0af67c48fd51eea38847d9823f81561064a229586839b073419d809f063609e417880a11dd63b7c6fa8edd01560d943ce87b5109a3bba0e6c13d063609e417880a100123e247e78f751c4202ac3e6879d0f6a21347ec41a3a70a0c8c19d8ee0827b0c6c182813d00121f34b35946b22e904ceb0d949d05f25a0a04fc31b05e20024a61809f025609841cd961b004a5d6494e409f813e0c140ee81a2813f002404f87cc81670c0c05982671c220c8c710409f85e20c6ca61809f2c361e7c11f8397008204f400881cd22e902ce7c983231fa9027e18d813d0266530c18282f1013e028400482790fc61f342f586eb05760af43a087af23fa089405984d10226) (ReplayFast.packedGroup 6 0x24af6431180120c42210c00910d9105e004895a831700240c540cb8012032a20ac0091ce1103600486dc880f00248d74401801257320c4c00903110fe60048cea87eb0024a6b43f1801243821f6c0092f110fa6004854087cb00249f84173801205ca1a0c00906810f860048ef887b7002488c43d380125ff21e7c00928810f2e00495948523002414843c9801258f21dcc0092efd0ec60048414875f0024bb743ad801216e21d2c009299d0a1e00482868743002491d439f801210d21cdc00908450e660048e3e872f002473543958012416a1c7c00922150e360048e668717002475e4385801243e21c1c00922190dbe004908086d7002485543658012438a1b1c0091f350d86004910486b3002482b43538012440a1a8c0091d7d0d3e0049108869b002488943498012373a1a3c00922350d0e0048e6e867b00247d143398012417a030c00900c10cbe0048f3c865b00246cd432980123c7a193c0091e4d0c8e0048f9886430024672431f8012339a18dc0091a1d065e0048196862b0024887431380124472185c00921690c1e0048fa4860b002485643018012416217fc0091cd10be60048d5a85e3002470942e580124072170c0091e410b7e0048eb085b300247aa42cf801236b215ec0091ef50ae60048d82851f0024726428b801236f213fc0091d8109e60048dec84eb00241d6425d80120e9212bc00921050956004908484a700246db424f80123ada124c0091a2109160048e728463002488b422980123742113c0092251080e00490b683f3002488040a18012028406e41f584c6099c04c41e580123b8a035cabd00d629220e9c13d1b81068e1bd836f14cd0656004923082f31bcc0bc414ba5d62d0c0a5419180123e72069c00901a5063e0048fa682530024094417988721ef204ac009032102461c0834b10ad007606e809105260072048c0dd012a220413780911bc5025606e809504de388a0b6ce8104ae423a0a3c59b028e074a0b5c4370f9905a6004819482cb00240c28290829f0024441404f809e15ea0a3c7c12dfa011c113917481f70dc44ef40e982661f2a064c77d2f3d000691f88330fea02a426280fd01860004c2540b388d60e3a04cc0091f4100f601e825d042a184c0e740778012101a02bc00907821d7488a405380125432014c011084100960048f9e804300240b2401da12e09bc724401b80121b2200cc2570ad9004e28084ff1949002600c80090026002406e801d0f8a006c1ac401d803a008403b80088043002406e801b0ddd007602b800901ba0064014832d0ec200740749098803b002406e833b0039004e17f8052801300a4711802501f600a4004919d1fb9002601480fb1fba00a47df80290032051c04c8255029e18e425b8009088a02ac7bb40098052009400c814701320954010882b001200ac0a7812f08e2004c7fe831f20fd004e25b80ab0d2e473c1c987f30fde474c8f084490a6608c2004c029004a00640a3809904aa03ec0048de51b4e46740198012813300240148d930052032413f92df019209fc0a78025025e03ec010801900520ec47ee8f771f1620ac8ce80ab0d2e02647cb8fbf10c202cc1c9847107165d7a0a7c2df028f008416740138026002400c80291b76378c0d8853c804b00843cf802481d3093486f4025805254cc07d827f0026002400c8029004a42646f290df1d2603a48b24025acd600a41dc8147001200a40128d76828f09fc0b48013029e04140a3416980523c4c19090a6829f00a41d74147803200a40a78321028e3c220a7c019005241fc0a3c0ab0056063a07dc0210f3e03ea00ec029028e3c4c126801c828f008400c802906760ce41918f091ffa204483f40fb803200a47bb80090052364c3ab802905e2004c0148fd71c463e2c074c0ab23d602ac10140c980421e7a04acde3228a457474782e320dd0096004802906423712010c025003200a418580950042009204ac09500490086010949c813302ac015937704610256014801905d90246108915c80370c0400d4077803200a417680dc8013002402bc0291c45014e00c80290492015a004c0090052224c03b874f00a600241f680292a6501de00480290699014e0148009003209240c280290012006412a866700360c1c02982531e99015e009828a80a700640148ffd06724262004c0530052618c98c803d00ae004c0048825241618c47c58fd71fa23efc34b87090fad014e00c80291eed002600c80291eee618c10a81eb007a015c00993190052014c00490d520aa436c32b8697012218cc04a943480af57bc19640098df20854c31802900a6415498c90d50cae07ac004801321b602dc78a87071d76433c089949880a7618c0f593190052093400980e900ae02dc02980770e12004c16f40778df2093400980ab005200248ae86971ff61c2c16c91e1229e03dc07d8ed309aa149c8e3848b04c1014e1268013015600a4029841906d20b5c03b915d1ff620bc41987d90fea075400080c280ef1c2432b913900ee0adc76b405781d2093400980ab03d64c640148009028e4574aa486571dae053c11795730c1a458c02b80991d0a044c26a852108d619cc4578895240620fc064414f905e47843ec8839019347941b482da80af032416d8057107903261b480c91009026600980dd2632618c014800923d2553c04b80990e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x129c51a40e7859a277c513853d0b125e8425d86ab01ce04a451a83d70811039e3ab82cd13be03ec51688fd077a10940b285b101da039c8db85232c450b36513853d06e2268c166983b1469054629e815109050b361b8814082a3104c07d8a2d02a227b4ba982c78252063a0a8c1510a7a28cc51397b3113646fc94d92c91371054651980fb145a289c29e89a30282054451a84a713725d4c4f689592e8e0b1a07dca27059a1be42d5823f01f64bec2ce42cd8df216ac5138a2d0a7a08fc51985b513720b341c889ec859b16ac11f8a330b6a26e4516853d25f6277c166819e8b6b14f498d818f076e27b22d5ca35144e14f42c285a9828228ca2cec9ed0a7a28cc3d48a1281f7268c07d853c8b37268c2c2c3770a79160e15882a5050d16063a0816b856205ca00cc01902d505e600c817886cf00641b342d580320b520f4c01903d115d600c8b5288270064209433780320cda276c01909d910ae00c842a80b3006402c414b8032052a2b9c01914e515be00c947880e30064038456d803251ea2b4c0190f79158e00c8c5a87db00641f6455f803261ba2aec0192dcd156e00c895485d700641754559803224322abc019176d155600c8c248aa700645a3454f8032306a2a4c01915e1151600c8c208a8700645d745418032307229ec01913f514ee00c8c2c8a6f006453c453580322d22299c019176114ae00c8c288a53006461c4527803229ea290c0191865147e00c8c368a2300646174503803230fa275c0191891139600c8c2289c700645a744db80322d42269c01914ed134600c8a7e899f006454044cd803229f2265c01914c1132600c8a82898f006452744c580322f7225cc0190fa112be00c8c4c894b006457d449f80322b4a24ac01915e910e600c8afc8867006451e4411803210421fdc01918950bee00c8bb485c7006462142bf803230f20d4c2bf030a06a40b942bf8a220afc395871705f50afe15f82e285f7182430385691e010b8e0c29428857f1c6421185110bb6502203dc01900f645d2142c2fb1c4504a600c87cc80cf019c3ea83f080cf006c3ea919d02d2019c0be818123a101e62ee8284803700642ed85af07f604a400d949d0e3a1cd421c873309b6063c1df83c5187e308c61784e5057d006e00c812907f6025400d802110120a4c3ea84330f9207ac1718079030a51ea03cc3bf06ee0d8c01282b9081a01e2171ce1d1eba36347dd82e31f9504a61fd8129052e006a094c3fb08720a5c09443fb813e17741fd84392ca20fc221bc0191f59105e0c2949c87bb105c3988d88878708dc0b940b9804e12e411d80b886470f0c04c432189c64f1437d903c8593125c02341f99fa23f242368fbe83131e1cb9f8405046a06220b7d6550521051e21b873108e902260b992bd050d011e1ee91b1008e2c24c1d81f8808f011c632808902de0b22044c3dd059202240a38c6303f22824633895905a22d5462a918f300a4ffc5df42c985922f8a044c2c917c602240b7cc6707ba0f540a38c63214a2a22044c0110112051c63183dd05925dac63384a518ba114c190858118aa0d8c0b784ab2f41051e0fc96eb05922f8c0a381f90dd231641ee8c672e1e3152164c4af07ba1254191849518c612bc1ee8c67093e0f0c3c384c514120b245848c550d6e131cba0979f113616a48df973f22f62efa263c49518c616242c08a892dae3172262c495093e0f746338c6308f2315224ac495095f011c6324495892a5c1c634449f892a067c634404787ba0da45df804703f312546344047808e4a84584404783f2011c24f439187aa05dc1db877f254a46fc420839124c507e600c86f907ba1f4c97d8be3094a0f5420581f8859b05241ec82cc89530ecc0c7449580321254633879d07ba1f2c0504495892a1e741ee80830645125600c879d092a1f2c0c784a587ba319c1db8be2892b00643ce83dd01061f34633849517c5102620481f887ff0064041854287bb006460c432398c631a44ae83ff16120f7424f84a514125dacbe08c5d0b0245e4566941b11361b445df97d9019a0ff42a283bf06451296252889b2fb21e9c97480cd0da22efcb97837516a91296c028c5487ff0ffc24fc01923650ffe1ff8369177d12561db818e88df00643e9818e884b006492192e326f908a6395872d045108b600c822c865f0cbc15e829105e21cac38c8025067a18dc1028f8f103e4842122c203020a09121d5c237050d08a61c1822908de08c2181c3350755074622281d085cf0aac25f42dd80320b7427f85848267006437e4121803245d2071c0190241037600c83dd0f9a32bc050c3c1031d00762d885c7032d0066099801901ba153c07140198142006417386508033028421280dd0866063c3e487d500320072004c009060511d6004847488fb002453a428d80120a3204fc009013d05c60048170850b002414241cd801207320cdc009033511de0048ec2834b00240d244718012422a120c00904810676004819c857f002415f43cd80120f32232c0090a9107b600481ec86bb00241ae43a980120ea2230c009173d091e004824688930024a62444580121782047c009011d11060048dca887300242ab443780122aba21ac009098d061e0048186885b0024873442b8012228a092c0090249107e004841e883b002420e422d801208b2213c0092cc1079e00481e68847) (ReplayFast.packedGroup 6 0x7d41b54193883a07d432f8396827b074c09e8192831b05e40fa826f218105e67278e7f04ca0e320b7c49705a9059e2858046822b08e414341038b16201c29f40e1819e4f9c1f7887f0832200c5ae40bb83521f0464c40b59c6a37a49d38e2480e72e0421180e129224c042bc8073016a02ec26f407381c2061408f807300e1038e0298577074d02ee15786f12452022205ad49101c205ec0d084b9016a0a9c14a949d05d902d60bd81a120860172039c17b032e177404a803b022601ca03ec597008d01d6a238d9280df060413a4069aa22063a027c17b012a00ec1d040318dfe15ea016c39f0786148a010c37d2d6100560818021002a01f40168031031900b603e802d057202d41cc8015071a0bac0f5821b072e229423986570c6a20a444a86748063138403e82c50382013c355802d04e220dc46582b9016a0e640268015071a00c407b811504f201a41cb80e308e607fc03a87e5240655bc388406980fa086c377402d80fa0ae405a804f02ce1f2400a807d072200b4167806f022a01a2037c01500fa032403780bb02de06fc13f8255054a0a841a486991076208c416823306fa11c43b086c705c20cec189416f802a032403e80bb08e622940f2838b10460dbc15282a1105a0d241c2869904660df41c483650ec21b1c194833b071d00b60b782eb03d60324060802d06b20b7c1ca8635054a357c19c885f0caa22d433a402d85d607ac026817904fe0a941a3883b104e1fac016876105c105e602682eb03d6032406088a5202e209c3f5802d0ec20ca20b7c0f7022a0e2c13f900105bd059e15c80b501f203240b3816f03860b6407c882108c105be3e4807c82cf013c03e82e92a35013e15c80b5002a05e403e80990802059c0b7818f0232013c1c6835906c2079407b8820809f013c07b81fb004a400416c41fb872e2bb41cc404f85d60a6414b81fb068609e41cb83990df6013a0fdc297019206fc07c8aed05bd05be00a81790722100403e81fb008e14640b741fb82f2070a0f2c0c901f20a5c1c541c3802a04620dfc0c901f20a5c13f417980fa05e439c818e82f301f410d82eb002a05e410d868f0d1214642c9923682f3100403e821b052a191c0dc818f087e12e4b5e8178816b01f414980b5080106363e48390816b01f410986ee802b0bc405a807d002a05be0648297081902d6081809904b638da027c1eb009e1e7425c4063830a11ba00ac07d030a005402cc0430129005600a8453031e1a4411f40158bba040c03e816f022a112404a801d07ea065c00887d5126202d421781bf002a0a6414a806306ba1efc177805882df07142374167830a01f2081c41700f902e624c804680fb027c069949d07d602e403e81030a36011c02991e9028d040e08e82b10e8901f61f580b90e6201f41c840cb82061e1205cc09f0192527405c80cb0e62091205cc28b05f202e412f824d01320cb42bb825282330ae4012847306c503be02680ee8207041417840ef8af61e7409440e3871a14b41cb40b98516099c17c407d823a160432588f480d309fc239838a80bb079402e83e9023202540e1803b07ea0f4c2ee801702560634995405d80ba01a4094807d076210140f2407d80ba01a40948095038600ec09d81190ec6059c1f481e70abe01f406481fb0e621c9414888092416185c0f285eb012a04d41fa9729047616b418b80ef0f66110203ec069012a070c01d8119026a040c1f481e7084601f40b7880901720792034c09502761d8c0e1803b023204d408181e707720f5c2af8069044e038c198831d0192411c87b847b06fe0c3436643e9812a017411f83b9066e04ec3b182f38abe3f720c6c18d05e611021f3c2910c920b32046c11f011a0322195c73109710c3e15682868387070c03882ad023107de09483b8838701c40e1805b01c6377c19b41c380e2046405881e7012a11a419b411987d2111414340a3a98e0322038c119038501760d083e7052201742ed815503ce025401d842f00a207dc05180710599028e0aa93330a3a028a0fbc11f0c06164c051405d83420f9c0bf890900ba07dc18781230a3a0b32187c0c916c203d40d482cc83ef0f9c14881a10302025430b96b10c920caa0e7c1bf0552070e5b080c880bb176c1f3829102aa002c02e80718c92192c0e7405d83ce06840e1817d001607dc1f385c10302176c2e3890902fe055404a8f6501920a1c2f38b61055a385407882b105520a4435083f900ba1efc2c9814b00e20c3a1fcc56b2676180a1f3c095088a5db4905844502aa176c32981cfab8607320e1c18102fe02542b084450b42073c0e1817287af014c2d083a683e7195c0f9922e877b1dd4074434f89a61abc267422983220d8c2368024828f08a40a3401b869e006c0b4434f82fe11140c0875e86930d241a78473068d0b3e167835908e60e521c8c49708ea011a191c51b008d07561f388490fb247940ea860f000a20c216ac473008d0b361489695050d069e1db97a0810f021c023416587f2080a0b0c45f008d05463b1830682831ac419140fb8b26011a073d843008d032606481550b35032629e8a270b0a03242d48a34819316144d180c9137203ec5168a270a7a28cc0d3816113da5d4c16a40c9946614f41e08a3302a203ec5168a27059a277c0a0858901ce27b4ba98a3501921aac0c2823502e5050629e89a30282)) (q (ReplayFast.packedGroup 6 0x16542fd81cc82d704240b5816f8e6221da0b5c109024a054e2ff8876824b08fc43b411b9ec63d441d18e0e812302b408480910c9a4e7a048c16b00e1016e03882b510ee01c402e80ad042e001c08481e507de0aa4326873101a607fc0e3810b057a3d8c038805b03ce0acc0f081dd1c2a0c44048410b820a1c0c70d40b7816e1cfc0ff40ad815a3ce414882bd067e0c947c494bf1ef102b61488007020a0bc4704833f064a3884a5f8e10800f01740038291021635e2003cd7f057235541318071038e02b413d8d7d0156001c6c5811b1af60ad40f287032ae6510c10640079aaa35fc15c8263015a09ec6be80ab036e071c08483eb042e35ec20d812503ca196434c9573105e1f640ec91e5000e0d148c3932d1b0e054c3a4874f115218f46c84153857245a41998d72824b1cb403884d5056e1a6c9848e150f3a0e041a581d4815b364c6c681731afe042403880ad05621cdc0f286ff03fd02b66c681731afe0ae46aa8263038e072408484e107d6362c319870903fe1c940e781e51af619640928539015a0b6c41e88b30ce102b615c8263078246f405684551b0d049634a870903fe0ae41318125237a1ae418b88b91b0e480cb2d8392824b1d8c1ee411b9b1635fc15c8d5504c604241f5827b1afa364c055865704c601c40f3873103fe1c0c0f284d5056e38541c0838f1132609441783450fb2062cab38049004e054c07a410b85720cfc1928d91297e3602084c08d0802074c08580c881a3011c164822304be4ee2001c377151d000604680011f16000c0848e2280d313ec28285408007000402e8cf1031e025400e842303ce032408f803b00a2025c2179235078607e410e83311e99000606881850002364c0018e23023600ac14b8f77050a02ac12c828101863d343f987ef18a61fa47e88641053a3d84bbc862b009a500c7ed865b07e5000e04680d1030a07fc7eb87071fa200046c9818f1c46025413784b304b2000c3f991d31de63efc021919d0c8a3f74905833f1e990006068818f011a388c0008fd704de0a9a000ce2302223a8c0548a8d1e9a01a4019827701863ddc3f780011fb60a7c7b081ef118503461c4808d0a0e140428493cf09ea31b40b0842327f6110a052c09701910236046827281230e041c7408d824a023404880a501a259d2048c08d012208640928f6d05023f0c34b8e190156064404a976d1f8e1e3c1c988251f6d024604682811f8604947b681911b1207447e0816f0422209417b821303fe3d6437d804d1f8a02441518faa83a3023410d81d082df3f046c4816f1f6d02361e6805d07d604947b6819108323864046841d01560adc15a821d1f563d647e0838106962e2a20ccfc51f020f3402e81251eda064470c841d01560874ab98fc123c2106c41c9390824b09cc09281ff030a023420e805d079a0ac421242739e860cc40c841258df20494139827b1f0210747e1805d043a1062092c1251d423f0a212c27b043a0fa220ecb0b0191106638588ee879b027c1e6955301a5105e1d983bb09b5104e09192cc8813176c07d8602880335546bf8d6f01910fe6b148f8883a7074c06443ef818e05ca00dc8090036034a196c32d03fd0fae0f5805c87d31ad43a081fe86830d0412e838e849b176c12643e38b5e5e421f0c16105de502a1ebd71303fd039e2ed87c1020e039a1c7c4c506ee0e3a1e1c03f0625093607d824c871f29bc1c7815517fd0e3e537814f0ec62fec1f08539025e0e3a1cbc72b26320a42191c32303fd0e5637681fe871f1eac46b40a3854e028a1c5c1e900290e260c281fe870b0a9c02e437f807601fc013436582c21372126c23b0c0507fe12681ff081e0d921b7c8470cc10d960ff92a103fe4cdc96d42e381f65142129d1f3013507fe171825306ca301c0ff823f09510d960ff8b2d049a08fc97d973b179d094e0ff825286c31dfc2cc40f781ee59621aec0f72c090d6607b9432869303dcb25409b81ee026a19cc0f70a4903d607b80f4824703dc99440c98246032208dc11b0191047e08f80c885d30ba406443238646032204bc0970191020604080c8854f0a9c064432d8a2a0322194c51301910bd628e80c88227044c0644117822e0322045c08b0191039607280c884b30bd4064407f80fe032206fc0df0191036e06d80c882230444064407380e60322048c25901210a16142818e82db05b41c1431da4b20262063c293039d008e01180c6863311ac228431788d6115a189c46b08a5011e24d8046861b124c02342f9889a011a177c50d008d0bb6244804685d7122c02342e98a1e011a170c485008d0b66240804685ab11fc0234097812e011a167c44b008d0a2e227804684ff123c0234275891a011a138c491008d099e2438046810302040234085810a011a12fc58f008d096e231804682f705ec1d0425587c61792129c23f0141093612681ff82aa07fa126c2e319563294656936106d20ddc44342458df208fa11dc0470a320322083c517008d024e04980c8820304046ae80fd1ae1040608081071bdd08ce7638e7501f2374a0f2c1e51f0d07fe79282e283f70aa408ec4d9023a03220fac173013a01c20f2cd8f020a387a0e9cd7f1616041c70741c38552539a09ec13d0029070618c903e837f45746f18473228906360c683bf09da13c42738540831b0efc276854f09fa14aa0bcc179031a) (q (ReplayFast.packedGroup 6 0xc6016800f004a25141d581bb00ba077c291846900610096325864507d1003e00782ed005e041c0ff815d00c217dc03081ad005e0574078800f020e07fc2f382ed05aa099c144802505360a4c484814b0c460d0402f857d06ae1d4459d819f038d00961448061005e06b40ae800f020e07fc17681a5071e105c01241a58512018401781a50bfa06b4216815d01e2003c08381ff0476059c2f382ed05aa099c016819f12121dcc8ce8025036a188c1fe8b3b036e3d1c19f8fd4836f07fc5ad8ab106be29441b88534836b067c11a83d10586036407a85bf02360732030c15d005a06d414c8060836b00b40ae8290835b057400782ed05d600b40d681b5071e06e445b82a3036d06e614f82e6836f22dc23b826b05320e040e041b5835a003c0ae82ed05d600b411a84bf053e09b20d6c00f005e041c0ff815d05da0bac01682fd001e0bb4175802d10de0a4c016815d00c1049e12e8126834b003c1339451005d052e2df857127520a6c149829f03c606540a5415d805a003c17582ed01e205740b4c277018f031c0d4415d850e0a2419b405f80be0d540ae415b8302101a08dc15b077a15f2012c025034a0262078c155005d018e34d98308087388c6c980f91d4500be00782ed05d600b40178063008603b615481a8808700b40078063035a010c0769599052103b6175828b0522539c39882cc80c700bc14c8297030a06b400782d50672108c26f4043801e0bb401682eb035a06d40178237046a0be402181bd01da0ce40a985dd00c503b600782f9059e00bc0da81ad05da0b54175802d030a1be411c8237046a010c0de85dd0522005c3988027036e1884a73968701da0ab40a5811a80870a6415582b10446010c39294e680870e3c19c86f5082e0fb2017c02d035a03c40b48043001e0bb41758287030a0a7c15183390dea070c25c9065005e44e47658dd70da640b20b4c0d10e521c6c25f40f1805a03c4325806081e303c4a37809481e306b40e88185067205a4078801100f105a600782d5005a06b40e881850672137c2e285af00c70fc48ce8168808700b40218063022a12fc325933b031d018e0318043805a010c0dc81c3097d06e602181cf005a06b400782ed05d60614152829f06721bd425c802f9ffa36ec8498eb5209600bc02581f28087073c0e88011030a07fc00782ed00863dbc7b886fb1ee5010e00782d5035a061419c891d0c9606e4021962b0276054c4a28017074106e632581ad030a0ce414483d1036a003c16a95f501b21b14325818507a260c411f81b90b4e052a0e8c02d050d073e1c0838f005a0a1c1e881950b7e06041d283ad005a061434f8060839b2cec0e3c2830ae9070e325939e838307c46cb820b1fed06e60798338836f070c14641b5836a06141f541b5801e0bb4175802d047e081a0d6c00f05d600b40d6838504b2073c14341ad805a003c17582ed054e06a6111805c8167060c529400f801e0a9c059419b8bba0c4a0a9c5c502fa0942007c00f016700b40598290801f061400741378bba065a007c349001e02ce325845503360c62007c137001e02cc04a4137854e054a007c1370bb600b41898319001e010c30b8773038100c60188094826f16348eb804302a606a41ae81370022176c0168061085a108c14c825083531cf4a794153805a0a42004c15300121c343828346834b1bec19e40d189aa0ce2022c5010a1231f41e08540805b00b414081b9008a194c9dc8455104a01e404380070145027612d808703be0342016c825034a09640b981b9008a194c4a293b9002e027441281a504b205cc01681b9008a194c4a293b9002e0474a4d82372cee009a0d2c8250512069200bc017026e0e7a0d2c007005b4ee4329804508aa251441281b90432021c016419980fe03220c5c2ef03fd05ee0d2838e813b037c04e416f8e7a07fa0b5c10703fd056602a809a809f03cc0274157809e03cc0d64127aa0a0e3a027c04f030a01cc48483390216242411f8fc8809f013c143804122ee049c99b817a809f45dc0ab8127266e06b404e804f0082031c14b821f00b9054e00483150e060d32009c1ff002614241d98540824b07fc009850912c9046e73e902d227652c489a409f813e0e3a085c1ff002613d40ac410985620472082d18f0a850406202838e81df067c1c740d3835207fa065c3c3019102b601d80f6813f100c2104091846a0e3a02dc603011a141c07d404d81f6176c04180bb0c0100c602181cc80570404119401986fa0e2a003c10900ba001c056805b0122079400c802b013e07240e38031009a041c22a86d90e6e21da026c02b07d6001c02d809103ca00640188f851ea21be4077887680630fac04f86f9020a3874705804d109e00c41dc808301dd00ae00c816f02110066092805d000e042443b80cb0bfa07fc00c809103ca016c056807101a605cc04f85f70392071c0858f511c1e3e140da865900561a549968f7f096e18e408d86bd0c221e3c3a483f8823753fc43282ad1f12151c1d8855e8217041437f8e1c81a707fc02e8ea101a6071c08d810505ae042c99696811c42570c2af411b81a60fac08d40198212054c048816b003205cc2b5807110ee12e4156856880330174084809102d602b404f81c9038e062c43b805b0e6e01c40b9908703ce00642b58d3d025106461c781990776133a0c5c5ff29e6) (ReplayFast.packedGroup 6 0x8e0aa80d3004601bc54b4023804605544848a4700df0ddc037402382d6117403780830036033c011970b01c221fc40b97ef2dee0554554819114d1008e037808302d6055400d8c850192008c1eb8a64819301bc0418c8506e20f5c5e1406f8a8a034c29d8909003605ac03793e7094901be0b5815510fe205c06484d100364f2c03740c992121292037c387001704bc0054027a61e074a011c45d07b20524b8a8a92803707f401180e3071201740f3801b00de0c8c01780c9013a05fc0be80cb004e07b404583b3028d032e191838900ba006c03f83b301b5032604a812f032e329c64185dd26b6327a037c05d01920294046809300de13dc6534023871201740f3801b0046032405281990002022c2178207032e0f0411485dd0195008e071802f0646037c1c4805d03ce006c1e0818f025207bc07b8445023204843ba802281bf0e2402e801b0126037a071c3890799037e0648323005e0f0406dc18f01ee0462037c06503ce01cc02e8095023e022c03f812f0982065c58a8ca7152a172c49a403f803a0254037812b0369006e00d812101b60e240f3976b00ba02540498139048e0324071832301e20c4c01f40db8712079c02e809300e200a604a80a301b611a200dc3890052006c02e809503ba024c09c8135044a032405180df03e9006e01481550712006c0dd805280370e24222801b0712077404981a280530e24014821503fa06ee0948171803a064a014c09503fa0e240f3805d003a064c01483ab025205c403f85230076009c095843082e30e2406481e12e3100a600e81d503260e2403981fd057e02540f38029019201c4051832d0646033406d85870a46157cb1c823480530e2402e81c9088a079c98c80230eee1dc40dd8029025205c211bc3eb09b50856029818f1f16092c1328f772aa63f5a0fec38903fa079c02e8095034203240cc85b280470254049807f042a10bc01183a0814b029402e41b9885604a40714131826200b20c4c0eb03121dbc0dc42358a06133c21c881b0a2108ce1c483eb09c5088e07d830c8443096c05c41ff8df2243a01fc03f03fd00c61be803082b7056c1c7411b8df2046a068c6f901a1087e37c8348843b1be4abf42138df20d72026c04d03fd039e07381fe84231be419c420d87c207fa009c6f90025082e37c94fe840f0e5c0ff41fd85ea07fa037c06f071d07ee37c83e6817702ec0ff41f98df20b32044c6f90111063637c818c83e30f740ff41ef865e07fa0a3c14703fd07a637c846e83130e3c0c481fe83cb1be495e417182e207fa0f1d189071d01de03b838e833b06741c74083810607fa0f0c46503fd077e1d4838e811f023c0ff41d9a55e0e3a0c3c187071d075e37c949c83ab19b41c741d3a4960e3a0e8c23d071d073e37c856e839b1be42b641c78df247fa0e1c3f5071d070637c8562837b1be43dd41bb8b4607fa0dcd5ad071d06de37c88ba836b0f4c1c741ad87960e3a0d2c38f282607fa0d1c76b03fd067eb7e81fe832b58240ff4193ae7e07fa0c8c1ff286e0e3a0c2c6f92d2106060ff9707071d05e637c967482bb1be4b33414b8df25a0206cc0d9071d04f61be9512826f4c0c1c74125a5f60e3a08ec39b071d042e3c4838e820f1e1c1c740fd8f8207fa07bc73703fd03c639881fe81d71bac0ff40e98df21bda06fc72d03fd02760c0838e81031be407440618df212e202fc3fd071d0166201838e80a30df4208400d80a203dc00680f480ab0ecc1dd84ea809f44b41c18381211d01161be81e8807f04f40bc83a708e61cdc0c94031871e00c40c883bb076623ac281403186fa15441dd8438804b0e3c1d784290329005e0038059001e005c0e28312802f001c0078408800f001c0c281ff054e003c01280170c96191402283da802f001c0c282a7004a005c02c810b024a11640758153026d00960038367000e005c14b82a1004a003c016903b046241a48ab9131212245ac41787d903ad005e007808d002e001c0c281ff054e003c2838365030a042a015c50909ea323a00bc017004a001c0c281ff05120a9c162800f0a0e13d41b2815500560b0c9a78031071e0ff401f81a314a20dc459d403f8a6a14dc1b98532806307fc27a85010a9e13d40188ab314a215945af403186f62a5a015c00f000e0a54b678007030a07fc1538507001e0d9427a85010a9e003c003818503fe0a9c283836502aa13d4144802b06ee2942015c235071e001c14a8277001e06140ff82a70a0e0d9427a802500560dec521402b8a0e0f54015827504d203f475981fd1d9100960128007053a003c0c281ff054e005c283836502aa042a012c007053a003c0c281ff054e005c2838365051207fc27a8501004a14d41bc8536804b0ddc5454017801e0232005c241071d001e1f58031000e01740168220800f00b40188017057653e41608237000e037c14880950a4658aa003c03f0062005c15d8237058253e4027800705b200b4148962b001e00941f184d701ea002c22c404f801e009418c8031002e0b04a7c800780f20144003403f8062005c160804f0129005e00b8055001e0094a0c401780aa00fc2ee802d0756003c01281e7050e005c11a82ad004e0e3ca8f8455013a020420b841480ab003c0168287055a0472018c02d001e00c401f81fb050d00c60dd800f004a00b44a28287055200c41cf80550239)))) (q (q (ReplayFast.packedGroup 6 0x46e08d800681a3034400341a3843e001a0cfc21d000d066610980068013002400341958422001a02dc05b000d00ae01580068327082c003419183f6001a0c7c1f9000d06361a7800681130224003418b831a001a0c4c321000d06160f4800683030794003417984c2001a0bbc49d000d05c60eb800682df0f1c003416b8f36001a0b1d6ab000d05762b9800682a3073c003414d97e6001a0a5c1cd000d05260e38006828f0d6c00341418382001a09dc1bd000d04e63d48006826b49040034131a502001a095c1b7000d047e0c28006821b0434003411982f2001a085c15d000d04160a5800681fb4d4400340f7ab96001a078d56b000d03aea44800681d350f400340e78e06001a071c2d7000d0386169800681bf1acc00340db8e12001a065c6ff000d023e35780068107488c003408189ce001a03bc4f9000d01be386800680d31c1c00340678e02001a030c4fd000d014e2808006809b03a4003403d8e22001a01bc245000d00be040800680471c540034015811a000e00385010006075c00a81cd09ca006e1e28098802b001c00185090a02003463e80070a0e004e2708408801b001c0eb81408007001c27085090a0e1404204800300fa00545474003800e1404284850709c210242a0800d18ee000400d8013063e000c00385010a12150416b850700560584003854100c231f44b185d50eba4f4c5e0401b800e141c2708409000203bc0304015800e1404284850709c210241bb8540801b001c27085090a0207142a0814f0005001e00a80070eae00342c480232c72006c2ee81c2804700bc275401b8ec6001e003800d805e008a003c007002a057c0904007806e07740f5817107120d14006801b005e001c034808d06b20e54094802f1f163d847ed8659042a14ba01bc171002a006c003806d001a00bc034815f0106048c1ac961700de07c435f4007805e006c00384ff0a89001e017803705f6001c01e840f02ae0034afa855c807b00dc00380150b12006c017804d0bea226c8df808d031600f40cf81a5093e4f2c299403d811a05bc1e68015011a062c0038589005e01342fa889b237e062401e8189005e023c06d403d805e005400d84392796144201bc00700ce103c0ab803d031200dc1a280150b1200bc0af9653086e157cb1c403d811a019c003840f02ae03ac1c4834500ee014c06582bb007a0062029c05301e20802065d6532772554c01784350a3d01de03b800680cf0e2400380150b1200bc02685f5113646fc03393ad079a03ba033c02f0949001e00d802f001a032c12f94df00ce001c16e808e81970034017812905e501be017855b095e0e2400a8589009a17d444d91bf001a08dc21c939d037201ba047c25f29be0234033800e810700540af8413003500be1bb8015811e006c017808300fa141400a93b7001a023407983588107032c3ce800d025200bc2bf808f002a006c55384d115261df41e084ff06d208c425e8a69073a585c1ac825e805f037c070875729be020c065879d001a04a4047801b154e134454983c109fe11e4017823081c3020c065808f00362a9c2688a930ba2494c8c8980481bf020c065879d001a04a4047801b2f821d8c06f889d24ca090c11380e109a6133c29384ff066643ea070c24324a62a9a06fc00d28d221a404740d3829a4fbc1b740cb81a6032c26840d3819613ac00a924d0196034c294808f0036155427f8ba503b1036e3b1855f07760c1a065c015019660ec06d800d07820b1a06dc0cb01a600549268ca3001a04a43b1890a81a760ec00a40cb954e2aa4047801b1526601444e926508f2023c2e880ef252645cc3ab80eb002e00542078157001a15742d8854d073903260ab95f4811f00345508083802a058c04a4023801a0afa00ac023011e020c06483c1002a2cca064c14f002a23640a840158106053c00a8177110a0f541d9837506d219a45b48caf231e2f4200ac01b0106053c3b18015001a0e240c481f68177089c19d8326802b0b2c1df8015057a0fc410c81ca811f008c04787572bbe0034635408f8046020c0478369001a2f2a047c00d011e545caef85dd0276164418493dd0326152c098822c811f0e24041800d0036329c3b183c1044e0c2c09482d1231e2d8a041c00d057e129400d8545300a226c071808301de0e241f5808f05f64ba41fd408f802201bc27140838712020c0a783eb2f8231dc2a99251280204142aa40838b9e49441fd801b300a226c8df93ad0466463c17d404d8ba2173c2724023801a006c011804d099a10cc26484d30ab2173c27f980524a2035444e8389099649941f584c7099e1df403786b7078a5eb2037c05f01220754085808e800f00341ca8006809b0e24011800d03ed008e011838902020ec426840238036008c02684ff0a0a13cc5458423041901360068aa0804702340068aa109a2291c1c4801b07d60f54bdb8a970316161ca95889b114e46fc42a92a72fde0ed4066800f004617441db81a72b9e0d8c2558a92804729540ca8a6a801b006c0aa8023009a003426883ff1552039c07e84ef046206041db8aa6801b008c00d804d00de003464280830a890036026801b0176033c01181551212034c07380fd09de01b46ee800d1da102ee4848b130046013400d806f89d20232026c02301a6006c29d8c710106013405d8c9909f608c40d283b7192d) (ReplayFast.packedGroup 6 0x3bc0aa814d152d01660d0801a80970d3412b835305fe0c0405580350c564722023c9090037006c02f401f830e03cc2e181370122016404f817b0165006602f90bf21910016034805f02aa134400f801900f2059c00283fb008e06cc03685e90eea5cf42df85ff00960f3c28f85c70bb613ac04781491b1901e600f85db00b5007e00c824d06520714275851f003e0252023c06902aa13441b682fa803f017c0aa84d100ee023c0978a1b0b4a050a00cc0ad008e001404183fb0bb6055425284eb0a76007c26880b7017202d4301851f005614c40ad8019014601e205cc05f0942175c1b080cf021a041c06c40b780be011c0aa84d10a7613ac04184a5015a00141fd85db0ace16340ad851f06c202d602f8095049a04bc0c440ad808e00141fd815508160482041c047018a055c20780730bb60504017819905c5011e02f8005003612bc02f806f00e60afc041801b0aae10e401b8047015a03ba049c095054e079c2348093014501be037805e8107017c00d8005095e00742ae407580ee0232023c05f07be4cf40bb400589d6001402f801b02aa1342013c047001e02e2002c02712120012013c0052592009c002815f00ea04cc02f808f000a01cc02985890bb101d602c81570129009e02f879d0252001403980530a061624a758075113600042ab9285004e065203ad2c9000b1e7400280690bb603ec0178604800b017c002807700ea067c0464075800a1e7402f807709d600bc29d808f012a53cc250812f1436147a002c4a5000a020c034c05f003613aa002c5e900d2017c03b879d0252029c002815f011a33bc00e8423012a388c056800f1f7e01d425b84b5095a3f5c12a811f0216190404e81ad03a2047434692352f9e09640c740ad82e2052c7eb40a780be01dc0d1808c80d31e742ed81410652029c034851e814f017c0a285d3087a040c050c12f0129022e194808c8107059c204406f80a6069202fcc8300be0ddc2a2405f80be2a4a034c02f29e5017e02f815518f5017e2f7803701421512015c1170342025402e817f02fa0dfa00dc01b006e028200dc2bf003605dc44e926500d1006e015803700360bec09283fb0efa175c04797e502ed006e015801b00c200dc04780d507f603bc080819d03c605c41559139069641ba015c08f02ee2274932802b07820da409080990f260fdc0858ace8057003400d8037024a037401582a700be0f040b2402b8bae0f040a3401b80361294006813901de2cd41e0816e803700dc00d800d0272061c02c80c8803701842eb808f003601bc44e926500d2061c02c877b02ae1e443ab802a80df167ca0684d1249a147a034c05501d5019e1488169050d012e8f980ad0129006e0b8801a8073437c19f9010802f192c078801680671924041402b860602ea009c21503ce05cc148802d03563a1400981791d02451432380cb228e0ac4503802b1d9a06c426180a900962052009c215052200b474281ab02e6079c0098e8f01b6032c7448e910c8e196c015819305d100ae32d86a3055e04ea009c05d096e0854148802d1d0a11f40d58173005606c4019841b002500ce10a8291005a3a1401581b1096e05cc8ae80b7037e0aac410906e805713841dc80048027191c10b831d20de0cd490a916522c61d3c07f4005811a019403981170226079c02e809503d6025c049808b00fe04bc21781a1032e172c0cd85dd000a004c7df802b087a152449a84d28057149c49a849480270194290854124be10f450d937b00064314766816d0946552c8474005831a057449a81510a05000e0b8802b0c6e004c1028005025a039c001803306860bfc007838d0072206490193a705560e62019c3310055001600980e700ce01a40898e9f00560cc403380690226004c01582050c6e05c413c8033014e001415581f305bd01a60b8955304ee19ac0634067aaa6000c139402b8006554c139801301ce554c7a486a1036a554c7a082ab002605c4aa9802b1e6a02d4704402baaa600ac0898e948057004c07381712aa609dc33580670056003c13e806900e1012e02580d680d30ad40d4402b8026039caa980030055019e00980e72aa6000c033802b805640da033c01302e2554c13b866b001e019c03482ab1b5601bc6b48d9f1aae365405ac035274a4892037c66b0dc201bc6f48ea520023aa2037d30d0fca1f9c90187f1244a02d2034c0e7205e36947578e39006a083caab406782e2554c13b80ec802705c413b80132aa63ce2009c17104ee383c335801302e2554c0b4401382e209dcaa981910c6e05c400980a90412029a009c17104ee000c009824f02260c12009c00302e209dc74b817104ee044c19f90cc800701bc001801302e209dc3509553036a40141b5833f064a430ca5f909e805705c413b8108802701a4033801305323f4a009c06f00d23e12001c06f00d21384335843b08da004c04c802b0006436c0b581b70812062a001c0030cd610ec270846d0592004c033806902220a6476a86651d1500ae00984e108da18d4034802b1d1e102401b401388da18d4037806702e209dc01580131cad00ae00184b1006a4fd2009c17104ee11b421d84e10cd60ac40dc81b709c211b4009802b014906e60378e5b0cca3aea009c46d002506de37a8161044604a20dac64b0105069e0d78128807b1b4401e41a5832a0232003c1ff000d)) (q (ReplayFast.packedGroup 6 0x1600185db032e001415381e700ba028c217844503da045409580668007006c00080a700062a840008047011a067c00a800c8007000400184c3033e0022001c007009e00049ac889d0026008c0018061004d000e07280030bba005c21682a7012a148c02e807f00e1005e0258171013201140e14013829e00540008095025e014c01c800d815e0a9c049805c800f029c00040058002011c046802b022e079a000c007002a0a240008005006500060008155003d001e003802f0019001e00a8001049a013400380ee801b0b8c000400780aa1e12000c0370002004c0ca8007001a005411880172076006419f83c922b2467479640198002004c0ca800d002a001c00b8019207608c419f810522b100660008013032a016200bc119005a0162009c015054e001e000800d0026001c037807302e60254143810b0082005c01f802106820f440188184802f004c00a800100de029408981e70051004e000805d00e201bc04b40078002003400a80172aa600b4009804d032a001a00bc2910162079c00a80010d4204ac04a805d00ce025c043803b08b603d2009c037002500560258171003a0262006c043009200f2000c00105d200340b38015034e006200ac00102ce003400b8015035e0caa00bc001001e003400b802500c5004e009805e80c711f402f4061883e017a002c37b00090166742805e80af0f3c02f4053a6b6017a028c43d00bd013e2e7805e8007000c48b404d81c60012025c0df00bd0126040805e808f01dc02f404380c2017a01ec003192100e60018c8a806b000c64f403380062da2013c0031539008e0018a98803f000c553401d877e001200dc3770009005600a800d003e585c0798161021609dc00d84df0546049c0c1885880370034079816100c600cc00a82810216007cb0b83e3027a3ffa00ac00500be00340798001001e0ba407181610356080c0318033030200e2006c00500020ba40b380150252038c7c5805f0006001400e800105d2059c00a81290032003414082890036388c04a8fd11e9a02fc0118d93008601ac15080dd1f69008e01d809b02b201240f98f608037007400082e902ce00540948019015e00340b084e100fa009c0088065010a11a41f195f50036137c1f280f08037001402f800301c60334150810f01b21ffc40091bf11425fbc00d401d80020ba40b3801502523f5c02f8e230032003c25b8fbe8033017c0b880df2e05005602f800102ce0ba400a800500be000c000816102ce0ba40068019003a003c07184e1006e329cc0288a71142200c466810f019a017c00084e108463efc26f84b70079007603280f9004e00dc2b5801d1d4603443db400d801a0004138827f0046585c090402580aa007a011c0d320e900360008167006e003200dd8051651003602f800109c2059c174827105da006400d866b00ba3efc6c984b701f23f5c08f864100be001400180e3004a12dc01188c911a246fc94f980516525fbcb7b800c804b3b3414b82a1009e009200dc003000a017c33580e3006e329c0c285cf01d2228446680230d5612dc0d5821b066240c200cce23002f00040b38036802b05c406f80c102c60d9c747400d979a02740ef400b8512048a004c07500bd000600080150012093401b400980be005403b808b06ce017c00a80750149001e00c8e508007017c00d800300a601dc126400380be0014001808f07820262001c00507820014003801b00060024028800500be001c001800905fe005c1a9800d054e09dc05e8035008d00260028017023e006c0068009054e0a240aa812300d20e42004c005023e0034182800901c60384320812b0d1a063c35082170095000e002805f000e005c1a9800d0da203c434d8641062a013421e800b054e000c0444051860a038c126404d800e03c432083150c9a005c1a982ff0b060d440548035008e0a6420a8002808f001c0238256802f00140068016808f001402f800d045608bc07b86930d32238c04488cd058a03f41534035800a00d4085800d105e20cc8e987f50186038c182828105ca18fc22385392ca2015a003c04d0036176c0e1805f000a006c11d80e301f6059c003800d001e0edc09a866b00b20b840d0800500be03dc46d877f076e006c2ed8605001a10b40aa80e30bce011c2eb81750b82025401d807904ee0a240ac82530136076c16187b30236014203cc05f06d60c6c124942f051d016600d85db085a03ec023822101ea1032026c005003600340268199054e079c0158059014601c421783b1088a0c3a034c6410d190136002805f000e0034007801b011e0ca4026806900f20edc050870e80f3006c2ed81c280d3006c0aa8a9b000a0f04002801b02aa038c00687850512048c213404d800a0034057801b0bb6179c2c695a3027e00440a981488017017c002801b0bb6038c2f380fd1196499407b809d001616340a4400b80be001400680e301fa232c93280f701de01e2003c005001a003c08f801b0da203c434d861b0c9a192432095c3009a002c0348007065201e602f800501c603f4464804719421e9c59240698dea0664002800d054e006c0158066809b017c00286d10036003411d816701c603f402680ef1196499407b400b80be0014368811f003604c403480070652038c07e88cb0cf24994a3180f7001501a602f80050036011c00686f5163a) (q (ReplayFast.packedGroup 1 0xc2ed85e7085a016c0cc800f0022001c01a85310b1a53ccad1852308ce046c03d8002800f000c2ed800500b6003c02681550002014402b800b1efd) (ReplayFast.packedGroup 0 0xa800302aa007c000800500da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31589 : (runProg 6 (evenMask 217) (s31589,get4 s31589 0) p31589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h60 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,Z7425,(R u1 Z3 1)⟩,⟨(R u28 Z1000 28),(R Z4868 u102 102),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1611,(R Z5745 u126 126),Z1611,Z1611⟩,⟨Z2482,(R Z6911 u70 70),Z2482,Z2482⟩⟩,⟨⟨Z174,Z3707,Z7598,Z174⟩,⟨Z1134,(R Z5019 u126 126),Z1134,Z1134⟩,⟨Z1866,(R (R (R Z5832 u60 60) u102 102) u124 124),Z1866,Z1866⟩,⟨Z2667,(R (R Z7021 u64 64) u70 70),Z2667,Z2667⟩⟩,⟨⟨Z360,(R Z4042 u126 126),(R Z7775 u64 64),Z360⟩,⟨Z1245,(R Z5277 u102 102),Z1245,Z1245⟩,⟨Z2065,Z6344,Z2065,Z2065⟩,⟨Z2846,Z7200,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4712 u60 60) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1468,Z5463,Z1468,Z1468⟩,⟨(R u43 Z2243 43),(R (R Z6768 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3121 45),(R (R Z7337 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7457,(R u65 Z30 65)⟩,⟨(R Z1037 u92 92),Z4888,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1655,(R (R (R Z5765 u60 60) u102 102) u124 124),Z1655,Z1655⟩,⟨(R u113 Z2513 113),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z191,Z3761,Z7637,Z191⟩,⟨(R u87 Z1182 87),(R (R Z5048 u60 60) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 Z1892 45),(R (R Z5861 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4242 u60 60) u124 124),Z7791,(R Z404 u80 80)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5297,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R Z2097 u102 102),Z6520,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2872,Z7260,Z2872,Z2872⟩⟩,⟨⟨(R Z747 u16 16),Z4747,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1506,Z1506⟩,⟨(R u45 Z2307 45),Z6788,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3232 u64 64),(R (R Z7366 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R Z7482 u64 64),(R u65 Z69 65)⟩,⟨(R u87 Z1083 87),(R Z4929 u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1744,Z5782,Z1744,Z1744⟩,⟨(R u113 Z2549 113),(R Z6959 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z3817,Z7669,Z263⟩,⟨(R u87 Z1199 87),Z5210,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1969,(R Z6044 u70 70),Z1969,Z1969⟩,⟨Z2764,Z7140,Z2764,Z2764⟩⟩,⟨⟨(R Z509 u90 90),Z4510,(R Z7822 u64 64),(R Z509 u90 90)⟩,⟨(R u26 Z1326 26),(R (R Z5370 u60 60) u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2178,(R Z6650 u64 64),Z2178,Z2178⟩,⟨Z2889,(R (R Z7300 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z883,Z4792,Z883,Z883⟩,⟨(R u26 Z1532 26),(R Z5682 u102 102),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2324 109),Z6825,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3298,(R (R Z7383 u16 16) u80 80),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z7538 u64 64),(R u65 Z130 65)⟩,⟨Z1108,Z4992,Z1108,Z1108⟩,⟨(R u107 Z1818 107),Z5807,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z6990 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3876,Z7697,(R u87 Z334 87)⟩,⟨(R u87 Z1229 87),Z5259,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2049,(R (R Z6242 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2816,(R (R Z7177 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R u28 Z579 28),(R Z4616 u126 126),(R Z7848 u64 64),(R u28 Z579 28)⟩,⟨(R Z1409 u92 92),(R (R Z5405 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2223 43),(R Z6727 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4847 u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1585,Z5716,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6877 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3337,Z7399,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,Z7429,(R u1 Z18 1)⟩,⟨(R u28 Z1004 28),(R (R Z4873 u60 60) u124 124),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u87 Z1615 87),Z5749,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2486 u80 80),(R (R (R Z6917 u16 16) u70 70) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z178,Z3713,(R Z7604 u64 64),Z178⟩,⟨Z1143,(R (R Z5026 u60 60) u124 124),Z1143,Z1143⟩,⟨Z1875,(R (R Z5840 u60 60) u124 124),Z1875,Z1875⟩,⟨(R Z2676 u124 124),(R (R Z7030 u64 64) u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z369,Z4064,Z7779,Z369⟩,⟨Z1254,(R (R Z5282 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2069,Z6374,Z2069,Z2069⟩,⟨Z2853,(R Z7226 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R Z5481 u102 102),Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3150 109),(R (R Z7341 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z7463,Z35⟩,⟨Z1042,(R Z4896 u126 126),Z1042,Z1042⟩,⟨(R Z1673 u92 92),Z5769,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u113 Z2517 113),(R Z6934 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,Z7652,(R u1 Z195 1)⟩,⟨(R u87 Z1186 87),(R (R Z5055 u60 60) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1939 u102 102),(R (R Z5867 u60 60) u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2731,Z7075,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4304 u60 60) u124 124),(R Z7796 u64 64),(R u65 Z437 65)⟩,⟨(R u26 Z1314 26),(R Z5305 u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2101 u102 102),Z6574,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2876,(R Z7271 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R Z772 u80 80),Z4772,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1515,(R (R Z5660 u60 60) u124 124),Z1515,Z1515⟩,⟨(R u45 Z2311 45),Z6793,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3237,(R (R Z7370 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3609,Z7496,Z88⟩,⟨Z1096,(R Z4935 u126 126),Z1096,Z1096⟩,⟨Z1756,(R (R (R Z5786 u60 60) u124 124) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3826,Z7674,(R Z272 u14 14)⟩,⟨Z1213,Z5218,Z1213,Z1213⟩,⟨Z2018,(R Z6074 u70 70),Z2018,Z2018⟩,⟨(R Z2783 u102 102),Z7147,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4542 u60 60) u124 124),(R Z7832 u64 64),(R u43 Z531 43)⟩,⟨(R u28 Z1362 28),Z5375,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2203,Z6694,Z2203,Z2203⟩,⟨Z2893,(R (R Z7304 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z922,(R Z4805 u102 102),Z922,Z922⟩,⟨(R u78 Z1548 78),(R (R Z5695 u60 60) u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2328 109),Z6850,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R (R Z7387 u16 16) u64 64) u80 80),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z148,Z3656,(R Z7556 u64 64),Z148⟩,⟨Z1112,(R (R Z4999 u60 60) u124 124),Z1112,Z1112⟩,⟨Z1833,(R (R Z5815 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2626,(R Z7003 u70 70),Z2626,Z2626⟩⟩,⟨⟨Z341,Z3880,Z7703,Z341⟩,⟨(R u87 Z1233 87),Z5264,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2053,(R (R Z6266 u16 16) u80 80),Z2053,Z2053⟩,⟨Z2821,(R (R Z7182 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z4640 u60 60) u102 102) u124 124),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2228 107),Z6733,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7324 u16 16) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z986,Z4854,Z986,Z986⟩,⟨Z1599,(R Z5725 u102 102),Z1599,Z1599⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6886 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3353,Z7406,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7433 u64 64),(R u65 Z22 65)⟩,⟨(R u28 Z1009 28),(R Z4879 u102 102),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1621,Z5754,Z1621,Z1621⟩,⟨(R u49 Z2505 49),(R (R (R Z6921 u16 16) u70 70) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3722,(R Z7622 u64 64),Z182⟩,⟨(R Z1147 u70 70),(R Z5032 u102 102),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1882,(R Z5845 u126 126),Z1882,Z1882⟩,⟨(R Z2680 u124 124),(R (R Z7035 u64 64) u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z385,(R (R Z4110 u60 60) u124 124),Z7783,Z385⟩,⟨Z1299,(R Z5288 u102 102),Z1299,Z1299⟩,⟨Z2083,Z6459,Z2083,Z2083⟩,⟨(R Z2864 u64 64),Z7236,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4734,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1489,Z5490,Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R (R Z6777 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3179 u64 64),(R (R Z7347 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3522,(R Z7473 u64 64),(R u1 Z39 1)⟩,⟨Z1067,Z4900,Z1067,Z1067⟩,⟨Z1678,Z5773,Z1678,Z1678⟩,⟨Z2522,(R Z6939 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3794,Z7656,(R u65 Z232 65)⟩,⟨(R u87 Z1190 87),(R Z5200 u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1956,Z5962,Z1956,Z1956⟩,⟨Z2749,Z7086,Z2749,Z2749⟩⟩,⟨⟨(R u26 Z462 26),Z4356,(R Z7807 u64 64),(R u26 Z462 26)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5309,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6610,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2880,(R Z7289 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z776,(R Z4776 u102 102),Z776,Z776⟩,⟨Z1519,Z5665,Z1519,Z1519⟩,⟨(R u109 Z2316 109),Z6801,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3242,(R (R Z7374 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7507,(R u65 Z115 65)⟩,⟨Z1100,Z4945,Z1100,Z1100⟩,⟨(R Z1778 u102 102),(R Z5791 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2557 113),(R Z6976 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z315,Z3831,Z7678,Z315⟩,⟨Z1218,Z5247,Z1218,Z1218⟩,⟨Z2026,(R (R Z6098 u64 64) u70 70),Z2026,Z2026⟩,⟨Z2787,(R Z7162 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4578 u60 60) u124 124),Z7837,(R u107 Z548 107)⟩,⟨Z1398,(R Z5380 u126 126),Z1398,Z1398⟩,⟨(R u43 Z2212 43),(R Z6712 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4811 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1572,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1572,Z1572⟩,⟨(R u45 Z2332 45),(R Z6855 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3315 u124 124),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z161,Z3677,Z7567,Z161⟩,⟨Z1121,(R Z5010 u126 126),Z1121,Z1121⟩,⟨Z1852,(R (R (R Z5820 u60 60) u102 102) u124 124),Z1852,Z1852⟩,⟨(R Z2650 u60 60),(R Z7007 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z345 87),Z3884,Z7716,(R u87 Z345 87)⟩,⟨(R u87 Z1237 87),(R Z5269 u102 102),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2057,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2057,Z2057⟩,⟨(R u87 Z2829 87),(R (R Z7186 u16 16) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4682 u60 60) u124 124),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u28 Z1419 28),Z5447,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2233 107),Z6740,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3041 107),(R (R Z7328 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z992,Z4859,Z992,Z992⟩,⟨(R u87 Z1603 87),(R (R Z5730 u102 102) u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2456 u64 64),(R Z6895 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7443 u64 64),(R u65 Z26 65)⟩,⟨Z1027,Z4884,Z1027,Z1027⟩,⟨(R u28 Z1630 28),(R (R Z5758 u60 60) u124 124),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2509 113),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z187,Z3756,(R Z7632 u64 64),Z187⟩,⟨(R u87 Z1178 87),(R Z5040 u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1887,(R (R Z5851 u60 60) u124 124),Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R (R Z7059 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4118,Z7787,(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1305 u90 90),Z5293,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2093,Z6498,Z2093,Z2093⟩,⟨Z2868,Z7246,Z2868,Z2868⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4742,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1497,(R (R Z5496 u60 60) u124 124),Z1497,Z1497⟩,⟨(R u45 Z2299 45),Z6781,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,(R (R Z7362 u16 16) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,Z7477,(R u1 Z45 1)⟩,⟨(R u87 Z1072 87),Z4922,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5778,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6943 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3810,Z7663,(R Z244 u70 70)⟩,⟨(R u87 Z1195 87),Z5204,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1964,(R Z6026 u64 64),Z1964,Z1964⟩,⟨Z2756,Z7112,Z2756,Z2756⟩⟩,⟨⟨(R u78 Z496 78),Z4470,(R Z7814 u64 64),(R u78 Z496 78)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5353,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2155,Z6630,Z2155,Z2155⟩,⟨Z2884,(R (R Z7295 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4781 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1524 26),Z5671,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2320 109),Z6813,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3260,(R (R Z7378 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,Z7533,(R u65 Z125 65)⟩,⟨Z1104,Z4954,Z1104,Z1104⟩,⟨(R Z1782 u102 102),(R (R Z5799 u60 60) u124 124),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2588 49),(R Z6980 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z328,Z3868,Z7683,Z328⟩,⟨(R Z1222 u23 23),(R (R Z5255 u60 60) u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2044,Z6206,Z2044,Z2044⟩,⟨Z2801,(R Z7172 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z557 107),(R Z4592 u102 102),(R Z7842 u64 64),(R u107 Z557 107)⟩,⟨Z1403,(R (R (R Z5394 u60 60) u102 102) u124 124),Z1403,Z1403⟩,⟨(R u43 Z2217 43),(R Z6719 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u26 Z2953 26),(R (R Z7314 u16 16) u80 80),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4841 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1578,Z5712,Z1578,Z1578⟩,⟨(R u109 Z2356 109),(R Z6868 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3322,(R (R Z7395 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z166,Z3683,(R Z7577 u64 64),Z166⟩,⟨Z1126,Z5014,Z1126,Z1126⟩,⟨Z1859,(R Z5828 u102 102),Z1859,Z1859⟩,⟨(R Z2654 u60 60),(R Z7012 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z354,Z4002,Z7769,Z354⟩,⟨Z1241,Z5273,Z1241,Z1241⟩,⟨Z2061,Z6308,Z2061,Z2061⟩,⟨Z2840,Z7191,Z2840,Z2840⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4698 u60 60) u124 124),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z5456 u102 102),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u107 Z2239 107),(R (R Z6764 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3047 u124 124),(R (R Z7332 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z996,Z4864,Z996,Z996⟩,⟨(R u87 Z1607 87),Z5737,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6904 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3382,Z7419,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,Z7426,(R u1 Z4 1)⟩,⟨Z1001,Z4869,Z1001,Z1001⟩,⟨(R u87 Z1612 87),Z5746,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2483 u80 80),(R Z6913 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z175,Z3708,Z7599,Z175⟩,⟨Z1136,Z5020,Z1136,Z1136⟩,⟨Z1869,(R (R (R (R Z5835 u60 60) u102 102) u124 124) u126 126),Z1869,Z1869⟩,⟨Z2670,(R Z7023 u70 70),Z2670,Z2670⟩⟩,⟨⟨Z363,(R Z4044 u126 126),Z7776,Z363⟩,⟨Z1246,Z5278,Z1246,Z1246⟩,⟨Z2066,(R Z6346 u64 64),Z2066,Z2066⟩,⟨Z2847,(R Z7201 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u109 Z657 109),(R Z4714 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1469,(R (R Z5470 u60 60) u124 124),Z1469,Z1469⟩,⟨(R u43 Z2244 43),(R (R Z6770 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),(R (R Z7338 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7458,(R u65 Z31 65)⟩,⟨Z1038,(R (R Z4891 u60 60) u124 124),Z1038,Z1038⟩,⟨Z1660,(R (R Z5766 u102 102) u126 126),Z1660,Z1660⟩,⟨(R u113 Z2514 113),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z192,Z3762,Z7639,Z192⟩,⟨(R u87 Z1183 87),(R (R Z5051 u60 60) u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z1898 45),(R Z5862 u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z4244 u60 60) u124 124),Z7792,(R (R Z405 u70 70) u80 80)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5298,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R Z2098 u102 102),Z6526,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2873,Z7261,Z2873,Z2873⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4748 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,(R (R Z5507 u60 60) u124 124),Z1507,Z1507⟩,⟨(R u45 Z2308 45),Z6789,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3234 u64 64),(R (R Z7367 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,Z7484,(R u65 Z70 65)⟩,⟨(R u87 Z1084 87),Z4930,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1746,(R (R Z5783 u60 60) u124 124),Z1746,Z1746⟩,⟨(R u113 Z2550 113),(R Z6960 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3818,Z7671,(R Z268 u14 14)⟩,⟨(R u87 Z1200 87),Z5211,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1996,(R Z6046 u70 70),Z1996,Z1996⟩,⟨Z2773,Z7141,Z2773,Z2773⟩⟩,⟨⟨Z512,Z4512,(R Z7826 u64 64),Z512⟩,⟨(R u26 Z1327 26),Z5372,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2196,Z6658,Z2196,Z2196⟩,⟨Z2890,(R (R Z7301 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4796 u60 60) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1534,(R (R (R Z5684 u60 60) u102 102) u124 124),Z1534,Z1534⟩,⟨(R u109 Z2325 109),Z6827,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3299,(R (R Z7384 u16 16) u80 80),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z139,Z3652,Z7541,Z139⟩,⟨Z1109,Z4993,Z1109,Z1109⟩,⟨(R u107 Z1819 107),(R (R Z5808 u60 60) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z335,Z3877,Z7698,Z335⟩,⟨(R u87 Z1230 87),(R Z5260 u102 102),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2050,(R (R Z6246 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u87 Z2817 87),(R (R Z7179 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4624 u102 102),(R Z7850 u64 64),(R Z587 u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z5409 u60 60) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2224 43),(R (R Z6730 u64 64) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7320 u16 16) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z970,Z4849,Z970,Z970⟩,⟨Z1588,(R (R Z5722 u60 60) u124 124),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6880 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3339,Z7402,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,Z7430,(R u65 Z19 65)⟩,⟨Z1005,Z4875,Z1005,Z1005⟩,⟨(R u87 Z1616 87),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2490 49),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z179,Z3715,Z7607,Z179⟩,⟨(R Z1144 u70 70),(R Z5029 u102 102),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1876,(R Z5841 u126 126),Z1876,Z1876⟩,⟨Z2677,(R Z7031 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z372,Z4074,Z7780,Z372⟩,⟨(R u26 Z1255 26),Z5284,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2080,(R Z6448 u64 64),Z2080,Z2080⟩,⟨Z2856,Z7227,Z2856,Z2856⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4728 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1484,(R Z5484 u102 102),Z1484,Z1484⟩,⟨(R u43 Z2251 43),(R (R Z6774 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3151 109),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,Z7464,(R u1 Z36 1)⟩,⟨(R Z1063 u23 23),Z4897,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R (R Z1674 u80 80) u92 92),Z5770,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2518 113),(R Z6935 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,Z7653,(R u1 Z200 1)⟩,⟨(R u87 Z1187 87),Z5197,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1949,(R (R (R Z5869 u60 60) u124 124) u126 126),Z1949,Z1949⟩,⟨Z2734,Z7076,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4310,Z7799,(R u65 Z440 65)⟩,⟨(R u26 Z1315 26),Z5306,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6582,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2877,Z7281,Z2877,Z2877⟩⟩,⟨⟨(R Z773 u80 80),Z4773,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1516,(R Z5661 u126 126),Z1516,Z1516⟩,⟨(R u45 Z2312 45),Z6794,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3238,(R (R Z7371 u16 16) u80 80),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3610,(R Z7500 u64 64),(R u1 Z89 1)⟩,⟨Z1097,Z4936,Z1097,Z1097⟩,⟨Z1771,(R (R Z5787 u60 60) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R Z6971 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3827,Z7675,(R Z273 u14 14)⟩,⟨Z1215,(R (R Z5219 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2020,(R Z6078 u70 70),Z2020,Z2020⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7151 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4544 u60 60) u124 124),Z7833,(R u107 Z542 107)⟩,⟨(R u28 Z1365 28),Z5376,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2204,(R Z6698 u64 64),Z2204,Z2204⟩,⟨(R u113 Z2921 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z930 u90 90),Z4806,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u78 Z1553 78),(R (R Z5699 u60 60) u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2329,Z6851,Z2329,Z2329⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7388 u16 16) u80 80),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z158,Z3671,Z7558,Z158⟩,⟨Z1113,(R Z5000 u126 126),Z1113,Z1113⟩,⟨Z1837,(R Z5816 u126 126),Z1837,Z1837⟩,⟨Z2628,(R Z7004 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z342 87),Z3881,(R Z7704 u64 64),(R u87 Z342 87)⟩,⟨(R u87 Z1234 87),(R (R Z5265 u60 60) u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2054,(R (R Z6270 u16 16) u80 80),Z2054,Z2054⟩,⟨(R u87 Z2822 87),(R (R Z7183 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4644 u102 102) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R (R Z5416 u60 60) u124 124),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2229 107),Z6736,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R (R Z7325 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z989,Z4855,Z989,Z989⟩,⟨(R u87 Z1600 87),(R Z5727 u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6889 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3357,Z7407,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z7435,(R u65 Z23 65)⟩,⟨Z1016,(R (R (R Z4880 u60 60) u102 102) u124 124),Z1016,Z1016⟩,⟨Z1625,Z5755,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z184,Z3733,(R Z7626 u64 64),Z184⟩,⟨(R u87 Z1175 87),(R (R (R Z5033 u60 60) u102 102) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1884,Z5846,Z1884,Z1884⟩,⟨Z2681,(R (R Z7036 u64 64) u70 70),Z2681,Z2681⟩⟩,⟨⟨Z386,(R (R Z4111 u60 60) u124 124),Z7784,Z386⟩,⟨(R Z1301 u90 90),(R (R (R Z5289 u60 60) u102 102) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2084,Z6477,Z2084,Z2084⟩,⟨(R Z2865 u64 64),(R Z7237 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4739,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1490,(R (R Z5491 u60 60) u124 124),Z1490,Z1490⟩,⟨(R u107 Z2273 107),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3180 u64 64),(R (R Z7349 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7474,(R u1 Z41 1)⟩,⟨(R Z1068 u23 23),(R (R (R Z4901 u60 60) u124 124) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5774,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6940 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,Z7657,(R u65 Z233 65)⟩,⟨(R u87 Z1191 87),Z5201,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1959,(R (R Z5965 u16 16) u80 80),Z1959,Z1959⟩,⟨Z2750,Z7087,Z2750,Z2750⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4358 u60 60) u124 124),Z7808,(R u26 Z475 26)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6614,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2881,(R Z7292 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4777,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1520 26),Z5667,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2317 109),Z6802,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3244,(R (R Z7375 u16 16) u80 80),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z7508,(R u65 Z116 65)⟩,⟨Z1101,(R (R Z4949 u60 60) u124 124),Z1101,Z1101⟩,⟨(R Z1779 u102 102),(R Z5792 u102 102),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2558 113),(R Z6977 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z318,Z3854,Z7679,Z318⟩,⟨Z1219,Z5248,Z1219,Z1219⟩,⟨Z2029,(R (R Z6100 u64 64) u70 70),Z2029,Z2029⟩,⟨Z2790,(R Z7166 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4580 u60 60) u124 124),Z7838,(R u107 Z551 107)⟩,⟨Z1399,Z5381,Z1399,Z1399⟩,⟨(R u43 Z2213 43),(R Z6714 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),(R (R Z7309 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z934 u90 90),Z4812,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1573,(R (R Z5706 u60 60) u124 124),Z1573,Z1573⟩,⟨(R u45 Z2334 45),Z6857,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7392 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z162,Z3679,Z7569,Z162⟩,⟨Z1122,Z5011,Z1122,Z1122⟩,⟨Z1853,(R (R Z5821 u102 102) u126 126),Z1853,Z1853⟩,⟨Z2651,(R (R Z7008 u64 64) u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z346 87),Z3885,Z7728,(R u87 Z346 87)⟩,⟨Z1238,Z5270,Z1238,Z1238⟩,⟨Z2058,Z6302,Z2058,Z2058⟩,⟨(R u87 Z2831 87),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4684 u60 60) u124 124),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u28 Z1421 28),Z5450,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2234 107),(R (R Z6748 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3042 107),(R (R Z7329 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z993,(R Z4860 u102 102),Z993,Z993⟩,⟨Z1604,(R Z5731 u102 102),Z1604,Z1604⟩,⟨(R Z2457 u16 16),(R Z6897 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,Z7414,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7453,(R u65 Z27 65)⟩,⟨Z1028,Z4885,Z1028,Z1028⟩,⟨(R u28 Z1636 28),(R Z5761 u102 102),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2510 113),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z188,Z3758,Z7634,Z188⟩,⟨(R u87 Z1179 87),(R (R Z5044 u60 60) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1888,(R (R Z5854 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4206,Z7788,(R (R Z401 u70 70) u80 80)⟩,⟨Z1306,Z5294,Z1306,Z1306⟩,⟨Z2094,Z6506,Z2094,Z2094⟩,⟨Z2869,(R Z7247 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4743 u102 102),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1499,(R (R Z5500 u60 60) u124 124),Z1499,Z1499⟩,⟨(R u45 Z2300 45),Z6784,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3184 u64 64),(R (R Z7363 u16 16) u80 80),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R Z7478 u64 64),(R u65 Z63 65)⟩,⟨Z1076,Z4926,Z1076,Z1076⟩,⟨Z1731,Z5779,Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z6944 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z250,Z3811,Z7665,Z250⟩,⟨(R u87 Z1196 87),(R (R Z5205 u60 60) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1965,(R Z6034 u70 70),Z1965,Z1965⟩,⟨Z2757,(R Z7117 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4502 u60 60) u124 124),(R Z7816 u64 64),(R u78 Z498 78)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (R Z5360 u60 60) u124 124),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2175,Z6637,Z2175,Z2175⟩,⟨Z2885,(R (R Z7296 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4782 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1526 26),(R Z5672 u102 102),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2321 109),(R Z6817 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3261,(R (R Z7379 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7534,(R u65 Z126 65)⟩,⟨Z1105,Z4955,Z1105,Z1105⟩,⟨Z1784,Z5801,Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R (R Z6981 u64 64) u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3873,(R Z7684 u64 64),(R u87 Z329 87)⟩,⟨(R Z1223 u23 23),(R Z5256 u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2046,Z6214,Z2046,Z2046⟩,⟨Z2804,(R (R Z7173 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z558 107),Z4596,Z7843,(R u107 Z558 107)⟩,⟨Z1404,(R Z5396 u102 102),Z1404,Z1404⟩,⟨(R u43 Z2218 43),(R Z6722 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u26 Z2964 26),(R (R Z7315 u16 16) u80 80),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z960,Z4842,Z960,Z960⟩,⟨Z1579,Z5713,Z1579,Z1579⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6870,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3325,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z167,Z3684,Z7579,Z167⟩,⟨Z1128,Z5015,Z1128,Z1128⟩,⟨Z1862,(R (R (R Z5829 u60 60) u102 102) u124 124),Z1862,Z1862⟩,⟨Z2660,(R Z7013 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z356,(R Z4020 u102 102),Z7771,Z356⟩,⟨Z1242,(R (R Z5274 u60 60) u124 124),Z1242,Z1242⟩,⟨Z2062,Z6334,Z2062,Z2062⟩,⟨Z2841,Z7193,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4700 u60 60) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u28 Z1430 28),Z5457,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2240 107),(R (R Z6765 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3105,(R (R Z7334 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u28 Z997 28),(R (R Z4865 u60 60) u124 124),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1608,(R (R Z5740 u60 60) u124 124),Z1608,Z1608⟩,⟨Z2472,(R Z6905 u70 70),Z2472,Z2472⟩,⟨Z3388,Z7421,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z7427,(R u1 Z8 1)⟩,⟨Z1002,Z4871,Z1002,Z1002⟩,⟨(R u87 Z1613 87),(R (R Z5747 u60 60) u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2484 u80 80),(R Z6915 u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z176,Z3710,Z7600,Z176⟩,⟨Z1139,(R Z5021 u102 102),Z1139,Z1139⟩,⟨Z1870,(R (R (R Z5836 u60 60) u102 102) u124 124),Z1870,Z1870⟩,⟨Z2673,(R (R Z7026 u64 64) u70 70),Z2673,Z2673⟩⟩,⟨⟨Z365,Z4054,Z7777,Z365⟩,⟨Z1247,Z5280,Z1247,Z1247⟩,⟨Z2067,(R Z6348 u64 64),Z2067,Z2067⟩,⟨Z2850,Z7215,Z2850,Z2850⟩⟩,⟨⟨(R u109 Z659 109),(R Z4716 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1471,Z5477,Z1471,Z1471⟩,⟨(R u43 Z2246 43),(R (R Z6771 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),(R (R Z7339 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7459,(R u65 Z32 65)⟩,⟨(R Z1040 u92 92),Z4894,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1666,(R Z5767 u102 102),Z1666,Z1666⟩,⟨(R u113 Z2515 113),(R Z6932 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z193,Z3763,Z7641,Z193⟩,⟨(R u87 Z1184 87),(R Z5052 u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1930 109),(R (R Z5863 u60 60) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),Z7068,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4246 u126 126),(R Z7793 u64 64),(R u1 Z414 1)⟩,⟨(R u26 Z1312 26),(R (R Z5300 u60 60) u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2099 u102 102),Z6528,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2874,Z7263,Z2874,Z2874⟩⟩,⟨⟨(R Z749 u16 16),Z4768,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,(R Z5508 u126 126),Z1513,Z1513⟩,⟨(R u45 Z2309 45),Z6790,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3235 u64 64),(R (R Z7368 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R Z7485 u64 64),(R u65 Z71 65)⟩,⟨Z1093,Z4932,Z1093,Z1093⟩,⟨Z1754,(R Z5784 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R Z6962 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3823,(R Z7672 u64 64),(R Z269 u14 14)⟩,⟨Z1201,(R Z5214 u102 102),Z1201,Z1201⟩,⟨Z2006,(R Z6058 u70 70),Z2006,Z2006⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7144 u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4524 u102 102),(R Z7829 u64 64),(R u43 Z519 43)⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨Z2201,(R Z6670 u64 64),Z2201,Z2201⟩,⟨Z2891,(R (R Z7302 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨Z906,Z4801,Z906,Z906⟩,⟨(R u26 Z1537 26),(R (R Z5685 u102 102) u126 126),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2326 109),(R Z6838 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3300,(R (R Z7385 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,Z3653,(R Z7545 u64 64),Z141⟩,⟨Z1110,(R Z4994 u102 102),Z1110,Z1110⟩,⟨(R u107 Z1827 107),(R (R Z5811 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z7001 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3878,Z7700,(R u87 Z336 87)⟩,⟨(R u87 Z1231 87),Z5261,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2051,(R (R Z6257 u16 16) u80 80),Z2051,Z2051⟩,⟨Z2819,(R (R Z7180 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨Z593,(R Z4630 u102 102),(R Z7851 u64 64),Z593⟩,⟨(R Z1411 u92 92),(R (R Z5412 u60 60) u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2225 43),Z6731,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7321 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4851 u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1591,(R Z5723 u126 126),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6883 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3351,Z7403,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7431,(R u65 Z20 65)⟩,⟨(R u28 Z1007 28),(R Z4876 u102 102),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1617,(R (R Z5751 u60 60) u124 124),Z1617,Z1617⟩,⟨(R u49 Z2491 49),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z180,Z3716,Z7608,Z180⟩,⟨(R Z1145 u70 70),(R Z5030 u102 102),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1879,Z5843,Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R Z7032 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4082,(R Z7781 u64 64),(R Z377 u16 16)⟩,⟨Z1293,(R Z5285 u102 102),Z1293,Z1293⟩,⟨Z2081,Z6452,Z2081,Z2081⟩,⟨Z2859,Z7229,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z703 78),(R Z4730 u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1487,(R (R (R Z5485 u60 60) u102 102) u124 124),Z1487,Z1487⟩,⟨(R u107 Z2269 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3153 u126 126),(R (R Z7344 u16 16) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R Z7467 u64 64),(R u1 Z37 1)⟩,⟨(R Z1064 u23 23),(R (R Z4898 u60 60) u124 124),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R (R Z1676 u80 80) u92 92),(R (R Z5771 u60 60) u124 124),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2519 113),(R Z6937 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,Z7654,(R u1 Z206 1)⟩,⟨(R u87 Z1188 87),Z5198,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1950,(R (R Z5870 u60 60) u124 124),Z1950,Z1950⟩,⟨Z2746,Z7078,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R Z7802 u64 64),(R u65 Z446 65)⟩,⟨(R u26 Z1316 26),(R (R Z5307 u60 60) u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6586,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2878,(R Z7282 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z774 u80 80),Z4774,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1517,Z5662,Z1517,Z1517⟩,⟨(R u109 Z2314 109),Z6797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3239,(R (R Z7372 u16 16) u80 80),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7503,(R u1 Z91 1)⟩,⟨Z1098,Z4941,Z1098,Z1098⟩,⟨Z1772,(R Z5788 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z6973 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3829,Z7676,Z300⟩,⟨Z1216,(R Z5220 u126 126),Z1216,Z1216⟩,⟨Z2021,(R Z6086 u70 70),Z2021,Z2021⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7157 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4546 u126 126),Z7834,(R u107 Z545 107)⟩,⟨Z1371,Z5377,Z1371,Z1371⟩,⟨Z2206,(R Z6700 u64 64),Z2206,Z2206⟩,⟨(R u113 Z2924 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z931 u90 90),Z4809,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u78 Z1559 78),(R Z5700 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2330 45),Z6852,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7389 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z159,Z3672,(R Z7560 u64 64),Z159⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z1849,(R Z5818 u102 102),Z1849,Z1849⟩,⟨Z2647,(R Z7005 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z343 87),Z3882,Z7708,(R u87 Z343 87)⟩,⟨(R u87 Z1235 87),(R Z5266 u126 126),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2055,(R (R Z6278 u16 16) u80 80),Z2055,Z2055⟩,⟨(R u87 Z2823 87),(R (R Z7184 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4664 u60 60) u124 124),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R Z5417 u126 126),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2230 107),Z6737,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3018 43),(R (R Z7326 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z990,(R (R Z4856 u60 60) u124 124),Z990,Z990⟩,⟨Z1601,(R Z5728 u102 102),Z1601,Z1601⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6892 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3359,Z7408,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7440,(R u65 Z24 65)⟩,⟨Z1018,(R (R Z4881 u102 102) u126 126),Z1018,Z1018⟩,⟨(R u28 Z1626 28),Z5756,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2507 113),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3735,Z7628,Z185⟩,⟨(R u87 Z1176 87),(R (R Z5034 u102 102) u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1885,(R (R Z5847 u60 60) u124 124),Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z389,(R (R Z4112 u60 60) u124 124),Z7785,Z389⟩,⟨(R Z1302 u90 90),(R (R Z5290 u102 102) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2085,Z6486,Z2085,Z2085⟩,⟨(R Z2866 u64 64),Z7239,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4740,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1493,(R Z5492 u126 126),Z1493,Z1493⟩,⟨(R u107 Z2275 107),Z6779,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3181 u64 64),(R (R Z7351 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z7475,(R u1 Z42 1)⟩,⟨(R u87 Z1070 87),(R (R Z4902 u60 60) u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5775,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6941 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,Z7658,(R u65 Z237 65)⟩,⟨(R u87 Z1193 87),Z5202,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1961,(R (R Z5966 u16 16) u80 80),Z1961,Z1961⟩,⟨Z2751,(R Z7106 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4360 u60 60) u124 124),(R Z7811 u64 64),(R u78 Z486 78)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R (R Z5311 u60 60) u124 124),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6618,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2882,(R (R Z7293 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4779,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1521,(R (R Z5669 u60 60) u124 124),Z1521,Z1521⟩,⟨(R u109 Z2318 109),Z6803,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3246,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R Z7511 u64 64),(R u65 Z117 65)⟩,⟨Z1102,(R Z4950 u126 126),Z1102,Z1102⟩,⟨(R Z1780 u102 102),(R (R (R Z5793 u60 60) u102 102) u124 124),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2576 49),(R Z6978 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3861,(R Z7681 u64 64),(R Z321 u23 23)⟩,⟨Z1220,Z5251,Z1220,Z1220⟩,⟨Z2032,Z6178,Z2032,Z2032⟩,⟨Z2793,Z7167,Z2793,Z2793⟩⟩,⟨⟨(R u107 Z554 107),(R Z4582 u126 126),(R Z7839 u64 64),(R u107 Z554 107)⟩,⟨Z1400,(R (R Z5387 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u43 Z2214 43),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,(R (R Z7311 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z957 u23 23),Z4838,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1575,(R Z5709 u102 102),Z1575,Z1575⟩,⟨(R u45 Z2335 45),Z6858,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,(R (R Z7393 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z164,Z3680,Z7574,Z164⟩,⟨Z1123,Z5012,Z1123,Z1123⟩,⟨Z1856,(R Z5822 u102 102),Z1856,Z1856⟩,⟨(R Z2652 u60 60),(R Z7010 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z348,Z3886,(R Z7729 u64 64),Z348⟩,⟨Z1239,Z5271,Z1239,Z1239⟩,⟨Z2059,Z6304,Z2059,Z2059⟩,⟨(R u87 Z2833 87),Z7189,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z618,(R Z4688 u126 126),Z618,Z618⟩,⟨(R u28 (R u26 Z1424 26) 28),(R (R Z5451 u60 60) u124 124),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2237 107),Z6751,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3044 107),(R (R Z7330 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u28 Z994 28),Z4861,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1605,Z5733,Z1605,Z1605⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6901 u16 16) u70 70) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3378,Z7417,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,Z7455,(R u65 Z28 65)⟩,⟨Z1031,(R (R Z4886 u60 60) u124 124),Z1031,Z1031⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5763 u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z189,Z3759,Z7635,Z189⟩,⟨(R u87 Z1180 87),(R Z5045 u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1889,(R (R Z5857 u60 60) u124 124),Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z402 u70 70),Z4208,Z7789,(R Z402 u70 70)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R Z5295 u60 60) u124 124),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2095,Z6514,Z2095,Z2095⟩,⟨Z2870,Z7257,Z2870,Z2870⟩⟩,⟨⟨Z724,Z4744,Z724,Z724⟩,⟨Z1500,(R (R Z5503 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2301 45),Z6785,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,(R (R Z7364 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7479,(R u65 Z64 65)⟩,⟨Z1077,Z4927,Z1077,Z1077⟩,⟨Z1742,(R (R Z5780 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R (R Z6945 u64 64) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z251,Z3813,(R Z7666 u64 64),Z251⟩,⟨(R u87 Z1197 87),(R Z5206 u126 126),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1966,(R (R (R Z6038 u16 16) u70 70) u80 80),Z1966,Z1966⟩,⟨Z2759,Z7138,Z2759,Z2759⟩⟩,⟨⟨Z500,(R (R Z4504 u60 60) u124 124),(R Z7817 u64 64),Z500⟩,⟨(R u26 Z1324 26),Z5362,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2176,Z6638,Z2176,Z2176⟩,⟨Z2886,(R (R Z7298 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4783,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1528,Z5675,Z1528,Z1528⟩,⟨(R u109 Z2322 109),Z6820,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3262,(R (R Z7381 u16 16) u80 80),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7535,(R u65 Z127 65)⟩,⟨Z1106,Z4959,Z1106,Z1106⟩,⟨(R u43 Z1789 43),(R (R Z5804 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z6986 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z3874,(R Z7686 u64 64),Z331⟩,⟨(R Z1224 u23 23),Z5257,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2047,Z6218,Z2047,Z2047⟩,⟨(R Z2809 u23 23),(R (R Z7175 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z559,(R (R Z4610 u60 60) u124 124),(R Z7845 u64 64),Z559⟩,⟨(R Z1407 u92 92),(R (R Z5400 u60 60) u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2221 43),(R Z6723 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u26 Z2965 26),(R (R Z7316 u16 16) u80 80),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u87 Z967 87),Z4844,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1582,(R (R Z5714 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6873 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3327,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z172,Z3686,Z7584,Z172⟩,⟨Z1130,Z5016,Z1130,Z1130⟩,⟨Z1863,(R (R Z5830 u102 102) u126 126),Z1863,Z1863⟩,⟨Z2661,(R (R Z7015 u64 64) u70 70),Z2661,Z2661⟩⟩,⟨⟨Z357,(R (R Z4038 u60 60) u124 124),Z7772,Z357⟩,⟨Z1243,(R Z5275 u126 126),Z1243,Z1243⟩,⟨Z2063,Z6336,Z2063,Z2063⟩,⟨Z2843,Z7196,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4702 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1466,Z5460,Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R (R Z6766 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3108 45),(R (R Z7335 u16 16) u80 80),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u28 Z998 28),(R Z4866 u126 126),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u87 Z1609 87),(R Z5741 u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2475,(R Z6906 u70 70),Z2475,Z2475⟩,⟨Z3390,(R Z7422 u64 64),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3433,Z7428,(R u1 Z11 1)⟩,⟨(R u28 Z1003 28),Z4872,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1614,(R Z5748 u126 126),Z1614,Z1614⟩,⟨(R Z2485 u80 80),(R (R Z6916 u64 64) u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z177,Z3712,Z7601,Z177⟩,⟨(R Z1142 u70 70),Z5024,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1874,Z5838,Z1874,Z1874⟩,⟨(R Z2675 u124 124),(R Z7027 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z366,Z4062,Z7778,Z366⟩,⟨Z1253,Z5281,Z1253,Z1253⟩,⟨Z2068,Z6366,Z2068,Z2068⟩,⟨Z2852,Z7223,Z2852,Z2852⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1472,(R (R Z5478 u60 60) u124 124),Z1472,Z1472⟩,⟨(R u43 Z2247 43),(R (R Z6772 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),(R (R Z7340 u16 16) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R Z7460 u64 64),(R u65 Z34 65)⟩,⟨(R Z1041 u92 92),(R (R Z4895 u60 60) u124 124),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R Z1672 u80 80) u92 92),Z5768,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u113 Z2516 113),(R Z6933 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3764,(R Z7642 u64 64),Z194⟩,⟨(R u87 Z1185 87),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1931 109),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),Z7073,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4270,(R Z7795 u64 64),(R u65 Z434 65)⟩,⟨(R u26 Z1313 26),(R (R Z5304 u60 60) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2100,(R Z6530 u64 64),Z2100,Z2100⟩,⟨Z2875,(R Z7264 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z750,Z4769,Z750,Z750⟩,⟨Z1514,Z5653,Z1514,Z1514⟩,⟨(R u45 Z2310 45),(R Z6792 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3236 u64 64),(R (R (R Z7369 u16 16) u64 64) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3596,(R Z7488 u64 64),(R Z87 u70 70)⟩,⟨Z1095,(R (R Z4934 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1755,Z5785,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z6967 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3825,Z7673,(R Z271 u14 14)⟩,⟨Z1212,Z5215,Z1212,Z1212⟩,⟨Z2017,(R Z6066 u70 70),Z2017,Z2017⟩,⟨(R Z2782 u126 126),Z7146,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4532,(R Z7831 u64 64),(R u43 Z522 43)⟩,⟨(R u28 Z1361 28),(R Z5374 u102 102),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2202,Z6673,Z2202,Z2202⟩,⟨Z2892,(R (R Z7303 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨Z921,Z4802,Z921,Z921⟩,⟨Z1547,(R (R Z5690 u60 60) u124 124),Z1547,Z1547⟩,⟨(R u109 Z2327 109),Z6849,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3310,(R (R Z7386 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z146,Z3654,(R Z7551 u64 64),Z146⟩,⟨Z1111,Z4995,Z1111,Z1111⟩,⟨(R u107 Z1828 107),(R (R (R Z5814 u60 60) u124 124) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z7002 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3879,Z7701,(R u87 Z340 87)⟩,⟨(R u87 Z1232 87),Z5263,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2052,(R (R Z6258 u16 16) u80 80),Z2052,Z2052⟩,⟨(R u87 Z2820 87),(R (R Z7181 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z606,(R Z4636 u102 102),(R Z7852 u64 64),Z606⟩,⟨Z1412,Z5414,Z1412,Z1412⟩,⟨(R u107 Z2226 107),(R (R Z6732 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7323 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z982,Z4852,Z982,Z982⟩,⟨(R Z1594 u23 23),Z5724,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3352,Z7405,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7432,(R u65 Z21 65)⟩,⟨Z1008,(R Z4878 u102 102),Z1008,Z1008⟩,⟨(R u87 Z1618 87),(R Z5753 u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2495 49),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3719,(R Z7617 u64 64),Z181⟩,⟨(R Z1146 u70 70),(R Z5031 u102 102),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1880,(R (R Z5844 u60 60) u124 124),Z1880,Z1880⟩,⟨(R Z2679 u124 124),(R (R Z7033 u64 64) u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4109 u60 60) u124 124),Z7782,(R Z378 u16 16)⟩,⟨Z1296,(R Z5287 u102 102),Z1296,Z1296⟩,⟨Z2082,Z6457,Z2082,Z2082⟩,⟨(R Z2861 u64 64),Z7234,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4732 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1488,(R Z5487 u102 102),Z1488,Z1488⟩,⟨(R u107 Z2270 107),(R (R Z6776 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3176,(R (R Z7345 u16 16) u80 80),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,Z7471,(R u1 Z38 1)⟩,⟨(R Z1065 u23 23),(R Z4899 u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R (R Z1677 u80 80) u92 92),(R Z5772 u126 126),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2521 113),(R Z6938 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3793,Z7655,(R u65 Z231 65)⟩,⟨(R u87 Z1189 87),Z5199,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1955,(R (R (R Z5872 u60 60) u124 124) u126 126),Z1955,Z1955⟩,⟨Z2748,Z7079,Z2748,Z2748⟩⟩,⟨⟨Z459,(R Z4340 u102 102),Z7804,Z459⟩,⟨(R u26 Z1317 26),(R Z5308 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6594,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2879,Z7288,Z2879,Z2879⟩⟩,⟨⟨(R Z775 u80 80),Z4775,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1518,(R Z5664 u102 102),Z1518,Z1518⟩,⟨(R u109 Z2315 109),Z6798,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3241,(R (R Z7373 u16 16) u80 80),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7506,(R u1 Z100 1)⟩,⟨Z1099,Z4942,Z1099,Z1099⟩,⟨Z1773,(R Z5789 u102 102),Z1773,Z1773⟩,⟨(R u113 Z2556 113),(R Z6975 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,Z3830,(R Z7677 u64 64),Z309⟩,⟨Z1217,Z5221,Z1217,Z1217⟩,⟨Z2022,(R Z6094 u70 70),Z2022,Z2022⟩,⟨(R (R Z2786 u102 102) u126 126),Z7159,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4548 u126 126),(R Z7836 u64 64),(R u107 Z547 107)⟩,⟨Z1397,(R (R Z5379 u60 60) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2210 43),(R Z6710 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2928 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z932,(R (R Z4810 u60 60) u124 124),Z932,Z932⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5702 u60 60) u124 124),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2331 45),Z6853,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3314 u126 126),(R (R Z7390 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨Z160,Z3675,(R Z7563 u64 64),Z160⟩,⟨Z1115,(R (R Z5009 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1850,(R Z5819 u102 102),Z1850,Z1850⟩,⟨(R Z2649 u60 60),(R Z7006 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z344,Z3883,(R Z7711 u64 64),Z344⟩,⟨(R u87 Z1236 87),Z5267,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2056,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2056,Z2056⟩,⟨(R u87 Z2828 87),(R (R Z7185 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4666 u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1418 28),Z5443,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2232 107),Z6739,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3037 107),(R (R Z7327 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u28 Z991 28),(R Z4857 u126 126),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1602,(R (R (R Z5729 u60 60) u102 102) u124 124),Z1602,Z1602⟩,⟨Z2435,(R Z6893 u70 70),Z2435,Z2435⟩,⟨Z3372,Z7411,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7442,(R u65 Z25 65)⟩,⟨Z1019,(R Z4882 u102 102),Z1019,Z1019⟩,⟨Z1627,Z5757,Z1627,Z1627⟩,⟨(R u113 Z2508 113),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z186,Z3739,(R Z7629 u64 64),Z186⟩,⟨(R u87 Z1177 87),(R (R Z5039 u60 60) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1886,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1886,Z1886⟩,⟨(R u49 Z2688 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z398,(R Z4114 u126 126),(R Z7786 u64 64),Z398⟩,⟨(R Z1304 u90 90),(R Z5291 u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2092,(R Z6490 u64 64),Z2092,Z2092⟩,⟨Z2867,Z7244,Z2867,Z2867⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4741,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1494,Z5493,Z1494,Z1494⟩,⟨(R u107 Z2277 107),Z6780,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3182 u64 64),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z7476,(R u1 Z44 1)⟩,⟨(R u87 Z1071 87),Z4921,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5776 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6942 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7659 u64 64),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),Z5203,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1962,Z5986,Z1962,Z1962⟩,⟨Z2754,Z7109,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z492 78),(R Z4364 u126 126),Z7813,(R u78 Z492 78)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R Z5324 u60 60) u124 124),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6629,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2883,(R (R Z7294 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4780,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1523,(R Z5670 u126 126),Z1523,Z1523⟩,⟨(R u109 Z2319 109),Z6809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,(R (R Z7377 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,Z7532,(R u65 Z118 65)⟩,⟨Z1103,Z4951,Z1103,Z1103⟩,⟨Z1781,Z5797,Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R Z6979 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3866,Z7682,(R Z323 u23 23)⟩,⟨Z1221,Z5253,Z1221,Z1221⟩,⟨Z2043,Z6186,Z2043,Z2043⟩,⟨Z2795,(R Z7169 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z556 107),(R Z4584 u126 126),(R Z7841 u64 64),(R u107 Z556 107)⟩,⟨Z1401,Z5389,Z1401,Z1401⟩,⟨(R u43 Z2216 43),(R Z6716 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2946,(R (R Z7313 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z958 u23 23),Z4839,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1576,Z5710,Z1576,Z1576⟩,⟨(R u45 Z2337 45),(R Z6862 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z165,Z3682,Z7576,Z165⟩,⟨Z1125,(R Z5013 u102 102),Z1125,Z1125⟩,⟨Z1858,(R (R (R Z5825 u60 60) u102 102) u124 124),Z1858,Z1858⟩,⟨(R Z2653 u60 60),(R Z7011 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z353,(R (R Z3962 u60 60) u124 124),(R Z7732 u64 64),Z353⟩,⟨Z1240,Z5272,Z1240,Z1240⟩,⟨Z2060,Z6306,Z2060,Z2060⟩,⟨Z2834,Z7190,Z2834,Z2834⟩⟩,⟨⟨(R u45 Z634 45),Z4690,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5455,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2238 107),(R Z6763 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z995,Z4863,Z995,Z995⟩,⟨(R u87 Z1606 87),(R (R Z5735 u60 60) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6902 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3380,Z7418,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,Z7456,(R u65 Z29 65)⟩,⟨(R Z1036 u92 92),(R Z4887 u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1653,(R Z5764 u102 102),Z1653,Z1653⟩,⟨(R u113 Z2512 113),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3760,Z7636,Z190⟩,⟨(R u87 Z1181 87),Z5047,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1890,(R (R (R Z5860 u60 60) u124 124) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4210,(R Z7790 u64 64),(R (R Z403 u70 70) u80 80)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5296 u126 126),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R Z2096 u102 102),Z6518,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2871,Z7258,Z2871,Z2871⟩⟩,⟨⟨(R Z746 u16 16),Z4746,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1501,(R Z5504 u126 126),Z1501,Z1501⟩,⟨(R u45 Z2306 45),Z6786,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3229,(R (R Z7365 u16 16) u80 80),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,Z7480,(R u65 Z65 65)⟩,⟨(R u87 Z1082 87),Z4928,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1743,(R Z5781 u126 126),Z1743,Z1743⟩,⟨(R u49 Z2532 49),(R Z6950 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z260,Z3816,Z7667,Z260⟩,⟨(R u87 Z1198 87),Z5207,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1967,(R Z6042 u70 70),Z1967,Z1967⟩,⟨Z2760,Z7139,Z2760,Z2760⟩⟩,⟨⟨(R u78 Z503 78),(R Z4506 u126 126),Z7819,(R u78 Z503 78)⟩,⟨(R u26 Z1325 26),Z5363,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2177,Z6646,Z2177,Z2177⟩,⟨Z2888,(R (R Z7299 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4789,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1530 26),(R (R Z5677 u60 60) u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2323 109),Z6824,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7536,(R u65 Z128 65)⟩,⟨Z1107,(R (R Z4963 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u107 Z1815 107),(R Z5805 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z6988 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3875,(R Z7687 u64 64),(R u87 Z332 87)⟩,⟨(R u87 Z1228 87),Z5258,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2048,(R Z6230 u64 64),Z2048,Z2048⟩,⟨(R Z2810 u23 23),(R (R Z7176 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z565,(R (R Z4612 u60 60) u124 124),(R Z7847 u64 64),Z565⟩,⟨(R Z1408 u92 92),(R Z5401 u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2222 43),(R Z6724 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7318 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4846 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1584,(R Z5715 u126 126),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6875,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3328,Z7398,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z173,Z3688,(R Z7587 u64 64),Z173⟩,⟨Z1132,(R (R Z5018 u60 60) u124 124),Z1132,Z1132⟩,⟨Z1864,(R Z5831 u102 102),Z1864,Z1864⟩,⟨Z2664,(R Z7018 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z359,(R (R Z4040 u60 60) u124 124),Z7774,Z359⟩,⟨Z1244,Z5276,Z1244,Z1244⟩,⟨Z2064,Z6342,Z2064,Z2064⟩,⟨Z2844,Z7198,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4710 u60 60) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1467,(R (R Z5461 u60 60) u124 124),Z1467,Z1467⟩,⟨Z2242,(R (R Z6767 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u45 Z3115 45),(R (R Z7336 u16 16) u80 80),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z999,Z4867,Z999,Z999⟩,⟨Z1610,(R (R Z5744 u60 60) u124 124),Z1610,Z1610⟩,⟨Z2478,(R Z6908 u70 70),Z2478,Z2478⟩,⟨Z3392,Z7423,Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31589 ok31589)
