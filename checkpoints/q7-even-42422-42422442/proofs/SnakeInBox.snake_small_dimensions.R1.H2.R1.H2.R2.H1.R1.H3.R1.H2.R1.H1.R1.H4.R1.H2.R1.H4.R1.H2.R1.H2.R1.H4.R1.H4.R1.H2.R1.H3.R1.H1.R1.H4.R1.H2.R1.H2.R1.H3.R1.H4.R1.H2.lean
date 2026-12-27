import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s15336 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107763145932836) (lf 90117) (lf 90117)) (lf 12886425772) (lf 7047274535) (lf 13087522846)) (node (node (lf 1225023082331226120) (lf 6567833613938326896676) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 15503794375) (lf 13577312605488242360368) (lf 94568603549726)) (node (lf 127005875298439) (lf 132505178595533) (lf 14093884496544902398014) (lf 139650862661696)) (node (lf 1974449) (lf 1007709) (lf 3178821) (lf 114358336749576))) (node (node (node (lf 1597587) (lf 101166478721066) (lf 1597587) (lf 1597587)) (lf 140200686117047) (lf 16175145161) (lf 1080971125435793466)) (node (node (lf 10671546503) (lf 6789194546121779052586) (lf 10671546503) (lf 10671546503)) (lf 15772278987) (lf 16577880243) (lf 116558836432926)) (node (lf 1044936280432230564) (lf 1990867) (lf 17248952513) (lf 9372026966613175435342)) (node (lf 7852154901) (lf 778271) (lf 3473751) (lf 8707800029585975410702))) (node (node (node (lf 10134560903) (lf 107764085456946) (lf 10134560903) (lf 10134560903)) (lf 1441187619047669808) (lf 62129722466349) (lf 13691543628)) (node (node (lf 972878684850667656) (lf 8707746005082144538672) (lf 972878684850667656) (lf 972878684850667656)) (lf 100949364644900102929465414) (lf 16577880247) (lf 139649520484396)) (node (lf 15906218155) (lf 974871) (lf 3408153) (lf 14161313828)) (node (lf 9076626847213796245654) (lf 106994141370981130044981282) (lf 3375473) (lf 828752495148040212))) (node (node (node (lf 1417349) (lf 129755526299716) (lf 1417349) (lf 1417349)) (lf 1663171) (lf 132507192058063) (lf 7084261376612771282968)) (node (node (lf 352291) (lf 1153055660864077932) (lf 352291) (lf 352291)) (lf 5436465229) (lf 1153056760913395896) (lf 105565599039546)) (node (lf 11476983951) (lf 5973385289) (lf 3391797) (lf 1099000915631702052)) (node (lf 1531963) (lf 7852630117) (lf 878288798956634136) (lf 855781789896425492)))) (node (node (node (node (lf 1138821) (lf 130852890460196) (lf 1138821) (lf 1138821)) (lf 69823350956091) (lf 1908841) (lf 11544059948)) (node (node (lf 1677893637) (lf 7010564478907416199204) (lf 1677893637) (lf 1677893637)) (lf 57729259970569) (lf 132507192107185) (lf 9371765731446508404766)) (node (lf 12416589991) (lf 123709085556937) (lf 141304358985967) (lf 139651399532616)) (node (lf 92487031319406406267060242) (lf 1007643) (lf 3391821) (lf 17180983304))) (node (node (node (lf 4630585349) (lf 134151828045866) (lf 4630585349) (lf 4630585349)) (lf 12819325111) (lf 7449976939) (lf 954870336271843392)) (node (node (lf 1253401) (lf 9002839863767970807850) (lf 1253401) (lf 1253401)) (lf 12249124497688531386436) (lf 16443662549) (lf 139648580960286)) (node (lf 1044936280432214152) (lf 102762089264516544363790356) (lf 3187075) (lf 139652204838996)) (node (lf 7852040213) (lf 1826975) (lf 3408225) (lf 11408850964))) (node (node (node (lf 9740205143286557491204) (lf 17181327410) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 175926222979120) (lf 1080994218402152652) (lf 1008922877850550356)) (node (node (lf 3959676955) (lf 7674674294856513683506) (lf 3959676955) (lf 3959676955)) (lf 100949364644899552838074382) (lf 17249001717) (lf 102266795671606)) (node (lf 1417381) (lf 2023641) (lf 3440927) (lf 14161412144)) (node (lf 4362543159) (lf 1876131) (lf 3449251) (lf 1098968476816801812))) (node (node (node (lf 1171471) (lf 130855843250256) (lf 1171471) (lf 1171471)) (lf 97926681115941660810297348) (lf 16175194319) (lf 7084369463003828371480)) (node (lf 1400995) (lf 6510223439) (lf 2056315) (lf 113262180548666)) (node (lf 1071961176731369638) (lf 5973286937) (lf 3522871) (lf 1099000916973879352)) (node (lf 11585104751532957909018) (lf 15906709733) (lf 10939990040) (lf 140749434142740)))) (node (node (node (node (lf 1138823) (lf 96768163708966) (lf 1138823) (lf 1138823)) (lf 34638576148511) (lf 1621357445551800392) (lf 900827140072210486)) (node (node (lf 3691192343) (lf 1153019372147982372) (lf 3691192343) (lf 3691192343)) (lf 114912455598217) (lf 141303419347153) (lf 9371783745845017919518)) (node (lf 12416589989) (lf 1008921229322191048) (lf 9445881521099197104318) (lf 116561923440716)) (node (lf 1089971177395601554) (lf 2056395) (lf 3359055) (lf 93468018163726))) (node (node (node (lf 13221568645) (lf 104465416306736) (lf 13221568645) (lf 13221568645)) (lf 17114325179) (lf 16846266603) (lf 12886237248)) (node (node (lf 10330573028832560988180) (lf 6789203556619568693296) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 14027432139) (lf 8523800691) (lf 105564659515436)) (node (lf 1417261) (lf 134154915848402) (lf 3326211) (lf 9530138638)) (node (lf 31339772796951) (lf 1585320401457348696) (lf 3514795) (lf 13153894420))) (node (node (node (lf 2885804043) (lf 129754720993336) (lf 2885804043) (lf 2885804043)) (lf 12953526449) (lf 1080994217999302828) (lf 15033720928)) (node (node (lf 10551960982613777399822) (lf 9003074055346641010738) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 131405532717199) (lf 17248985305) (lf 109963377180726)) (node (lf 12819243179) (lf 1728663) (lf 3178789) (lf 15839420524)) (node (lf 106115288719513) (lf 1925283) (lf 3359103) (lf 1062942977795899412))) (node (node (node (lf 10671480967) (lf 17181769832) (lf 10671480967) (lf 10671480967)) (lf 125908377247941) (lf 9372026984762366017742) (lf 102264782405656)) (node (lf 10773348923200854310916) (lf 6510223437) (lf 17114816755) (lf 139650460008506)) (node (lf 4362477613) (lf 14564368537) (lf 3350935) (lf 792708304429285384)) (node (lf 12550824107) (lf 16443613413) (lf 819744752982736926) (lf 140749836845076)))) (node (node (node (node (lf 1204363) (lf 134151559610406) (lf 1204363) (lf 1204363)) (lf 106115691405471) (lf 1908967) (lf 1144021519950659638)) (node (node (lf 10268893319) (lf 1153022670682914852) (lf 10268893319) (lf 10268893319)) (lf 8560262138234951729288) (lf 8892402629997261095088) (lf 109961766567966)) (node (lf 15637880997) (lf 1080987069898653896) (lf 17249067233) (lf 116562057658446)) (node (lf 3825623061) (lf 6241820749) (lf 3375445) (lf 129751902421006))) (node (node (node (lf 1006706695) (lf 130853695766576) (lf 1006706695) (lf 1006706695)) (lf 140200551833759) (lf 16040943819) (lf 954873085252239432)) (node (node (lf 101165338640520) (lf 7010591507102250238000) (lf 101165338640520) (lf 101165338640520)) (lf 14027432133) (lf 2089207) (lf 116559775957036)) (node (lf 59926672416805) (lf 729111) (lf 3457297) (lf 122607894986772)) (node (lf 101717107957927) (lf 1153045214564909264) (lf 3178857) (lf 2097172))) (node (node (node (lf 11476787339) (lf 127556100358206) (lf 11476787339) (lf 11476787339)) (lf 1597507) (lf 140203907735787) (lf 16107044931)) (node (node (lf 122058542669966) (lf 9003074058645175894072) (lf 122058542669966) (lf 122058542669966)) (lf 8781650092016033906830) (lf 17248886969) (lf 123157516910646)) (node (lf 11879637135) (lf 1630359) (lf 3162411) (lf 1004400584444756004)) (node (lf 12416639129) (lf 8929278100447367282850) (lf 3473791) (lf 828759092217905172))) (node (node (node (lf 5435940873) (lf 17181868148) (lf 5435940873) (lf 5435940873)) (lf 8412670170696942895236) (lf 62129856913457) (lf 116558433779736)) (node (lf 1324114368157466630) (lf 7583965257) (lf 16846250171) (lf 113262583201856)) (node (lf 1450157) (lf 1777865) (lf 3473729) (lf 96766150443016)) (node (lf 12953542829) (lf 16443547813) (lf 954870333990141982) (lf 93469494558756))))) (node (node (node (node (node (lf 90119) (lf 114360215797796) (lf 90119) (lf 90119)) (lf 1564735) (lf 7449927719) (lf 1144021518340046878)) (node (node (lf 149538950479880) (lf 6789194542823244169252) (lf 149538950479880) (lf 149538950479880)) (lf 15503843527) (lf 13577312604388730732592) (lf 6863008537417445982238)) (node (lf 11879637157) (lf 123709085573321) (lf 14093884496544365527102) (lf 112163608428616)) (node (lf 16174817457) (lf 761883) (lf 3195205) (lf 129751499767816))) (node (node (node (lf 7158066364012550996100) (lf 107763548586026) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12953575583) (lf 1974505) (lf 12483584058)) (node (node (lf 12282224791) (lf 9002803834970951778346) (lf 12282224791) (lf 12282224791)) (lf 8634004080183119200394) (lf 16846315699) (lf 123155906297886)) (node (lf 1044931881714614408) (lf 1728659) (lf 17248821441) (lf 139651802185806)) (node (lf 3825508373) (lf 1843423) (lf 3391835) (lf 8781587005880947834894))) (node (node (node (lf 13355786375) (lf 127555295051826) (lf 13355786375) (lf 13355786375)) (lf 175926223028280) (lf 132507057873101) (lf 13691805772)) (node (node (lf 118759605084296) (lf 9003074054247129382960) (lf 118759605084296) (lf 118759605084296)) (lf 100948774286038799349235726) (lf 17114783975) (lf 7084387493895012302902)) (node (lf 11879686309) (lf 103367511432038938879508502) (lf 3424537) (lf 14966620196)) (node (lf 9076653869361651826838) (lf 1925349) (lf 3457393) (lf 855774093314916372))) (node (node (node (lf 1679493) (lf 134153572876356) (lf 1679493) (lf 1679493)) (lf 1613893) (lf 16175194343) (lf 86871619387416)) (node (lf 417827) (lf 53331750412361) (lf 1108019664322756792) (lf 9371810782835944980538)) (node (lf 16040419471) (lf 5973385241) (lf 3359031) (lf 140752454975524)) (node (lf 34638576115755) (lf 7315693637) (lf 878304192119652376) (lf 936846584397053972)))) (node (node (node (node (lf 1204357) (lf 134151425392676) (lf 1204357) (lf 1204357)) (lf 35738356211743) (lf 1621357445551800420) (lf 13087637548)) (node (node (lf 5704458261) (lf 7674647265562168016932) (lf 5704458261) (lf 5704458261)) (lf 57729796874249) (lf 141303419363537) (lf 7084387480700872769566)) (node (lf 11879637129) (lf 132505178579145) (lf 141304358887615) (lf 8265069198701746569292)) (node (lf 133603213631667) (lf 104576584825608356753915930) (lf 3457357) (lf 1153035862943596552))) (node (node (node (lf 4630683653) (lf 17181261866) (lf 4630683653) (lf 4630683653)) (lf 105015911309471) (lf 7315742763) (lf 1008913531800387648)) (node (node (lf 31337759285257) (lf 1153022671085568042) (lf 31337759285257) (lf 31337759285257)) (lf 12249124504285802504266) (lf 16443547861) (lf 8855256905078282829868)) (node (lf 10994736873683535806474) (lf 102762974726248130400632852) (lf 3260675) (lf 131956428636256)) (node (lf 1387172460663029796) (lf 1843297) (lf 3440993) (lf 11811553300))) (node (node (node (lf 110511187370117) (lf 104465953177656) (lf 110511187370117) (lf 110511187370117)) (lf 12953575609) (lf 1080994218402152620) (lf 1080980471888609364)) (node (node (lf 1302559) (lf 8707691962986127622194) (lf 1302559) (lf 1302559)) (lf 114912858267791) (lf 17249001705) (lf 9371783759039157452854)) (node (lf 15906218149) (lf 1777815) (lf 3473695) (lf 14966718512)) (node (lf 3825655833) (lf 1892547) (lf 3187075) (lf 140748494503956))) (node (node (node (lf 5301723147) (lf 129757942218856) (lf 5301723147) (lf 5301723147)) (lf 97926681115943859833552900) (lf 17114718443) (lf 100065759117336)) (node (lf 1466531) (lf 7583965263) (lf 8523833459) (lf 116560715481146)) (node (lf 1071961176731369614) (lf 15101272277) (lf 3359035) (lf 1098994320306765886)) (node (lf 12819325107) (lf 16443580645) (lf 13087473688) (lf 936849882931986452)))) (node (node (node (node (lf 1204359) (lf 97867675353126) (lf 1204359) (lf 1204359)) (lf 69823216705591) (lf 1621357445551784008) (lf 1008913531129298998)) (node (node (lf 3691241495) (lf 7674674287159932289060) (lf 3691241495) (lf 3691241495)) (lf 128107132035209) (lf 141303419347121) (lf 8855301933377975222302)) (node (lf 11879620745) (lf 1080978823360118984) (lf 9445881518900173848766) (lf 8855446073854818779212)) (node (lf 1089973376418857106) (lf 137453853360330) (lf 3440975) (lf 97866064740366))) (node (node (node (lf 1351813) (lf 107763951239216) (lf 1351813) (lf 1351813)) (lf 140200551866527) (lf 15906726091) (lf 13087801408)) (node (node (lf 10330573028832560988168) (lf 8707664940288851722288) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 130305886871749) (lf 8523800679) (lf 109962706092076)) (node (lf 26941055131685) (lf 1098997070630109380) (lf 3350935) (lf 14966439950)) (node (lf 93694038668630720082395158) (lf 1585320401457348688) (lf 3539297) (lf 15570108436))) (node (node (node (lf 1171595) (lf 130854232637496) (lf 1171595) (lf 1171595)) (lf 17248559289) (lf 1957999) (lf 15033983072)) (node (node (lf 10551960982613777367054) (lf 1153051258925187122) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8781650092566125297862) (lf 17248985273) (lf 112162400469046)) (node (lf 11879669903) (lf 2023647) (lf 3162407) (lf 15839518828)) (node (lf 12953526455) (lf 1990851) (lf 3383707) (lf 1098971775351734292))) (node (node (node (lf 13892837519) (lf 130857722298476) (lf 13892837519) (lf 13892837519)) (lf 125907840311429) (lf 1974385) (lf 105563317338136)) (node (lf 15369281669) (lf 7583965261) (lf 17114816747) (lf 109964048269376)) (node (lf 62126769446957) (lf 15101272265) (lf 3375425) (lf 90169080578056)) (node (lf 16845856947) (lf 15906676933) (lf 878301993499017246) (lf 1099008059235991572)))) (node (node (node (node (lf 1335435) (lf 17181229094) (lf 1335435) (lf 1335435)) (lf 140200686117051) (lf 16175145189) (lf 900827140340645946)) (node (node (lf 12282175639) (lf 9003074047650059616292) (lf 12282175639) (lf 12282175639)) (lf 8560262142083443753096) (lf 9445818464106941382832) (lf 112160789856286)) (node (lf 15637717129) (lf 696403) (lf 17249067201) (lf 8855446074954330406990)) (node (lf 7852204083) (lf 794719) (lf 3391829) (lf 130851414065166))) (node (node (node (lf 2617319431) (lf 134152230699056) (lf 2617319431) (lf 2617319431)) (lf 17114325151) (lf 16846250155) (lf 1008916280780783688)) (node (node (lf 118757524684936) (lf 8707691961886615994416) (lf 118757524684936) (lf 118757524684936)) (lf 15906513101) (lf 2023655) (lf 123156845821996)) (node (lf 1351139265060642852) (lf 778263) (lf 3490065) (lf 116011227922452)) (node (lf 7010591510958326464662) (lf 123709958062288) (lf 3211625) (lf 765702099425329172))) (node (node (node (lf 13624270987) (lf 129755123646526) (lf 13624270987) (lf 13624270987)) (lf 565315) (lf 132507192090831) (lf 16107724912)) (node (node (lf 999903581552427150) (lf 1153051259327840312) (lf 999903581552427150) (lf 999903581552427150)) (lf 1712209) (lf 17248755897) (lf 131953610063926)) (node (lf 16040468647) (lf 2023575) (lf 3195179) (lf 950360687451242532)) (node (lf 1581241) (lf 7315726437) (lf 3506559) (lf 1062946276330831892))) (node (node (node (lf 5436219407) (lf 6567806592340562624548) (lf 5436219407) (lf 5436219407)) (lf 1630279) (lf 62129722695761) (lf 123155503644696)) (node (lf 1499303) (lf 7584096337) (lf 1144052310303654074) (lf 116561118134336)) (node (lf 12953460909) (lf 14564270233) (lf 3506497) (lf 97865662087176)) (node (lf 1581243) (lf 15369543845) (lf 1008913529518686238) (lf 96768029491236))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 127554355527716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35738356244535) (lf 16040927463) (lf 927848737165393964)) (node (node (lf 12013723795) (lf 9002803831672416895012) (lf 12013723795) (lf 12013723795)) (lf 1646665) (lf 132507192107241) (lf 7084369466302363254814)) (node (lf 12416508069) (lf 132505178595529) (lf 14093884494345342271550) (lf 9371864833728054919240)) (node (lf 1466419) (lf 1007691) (lf 3293509) (lf 130851011411976))) (node (node (node (lf 1409359877) (lf 127554758180906) (lf 1409359877) (lf 1409359877)) (lf 17114341567) (lf 16175145161) (lf 13087752250)) (node (node (lf 12282159239) (lf 8707664936990316838954) (lf 12282159239) (lf 12282159239)) (lf 1679437) (lf 9224480056519836713138) (lf 131951999451166)) (node (lf 1044936279761125512) (lf 64327135043605) (lf 1157564758318907584) (lf 123159530176596)) (node (lf 7852204069) (lf 1827023) (lf 3318163) (lf 11006148628))) (node (node (node (lf 1122313) (lf 129754318340146) (lf 1122313) (lf 1122313)) (lf 175926223028272) (lf 132507057823949) (lf 13825761358)) (node (node (lf 2080595987) (lf 1153055656837546032) (lf 2080595987) (lf 2080595987)) (lf 100949364644900102929465358) (lf 17114783927) (lf 7822257256844736544822)) (node (lf 1450157) (lf 1777875) (lf 3359007) (lf 14161362986)) (node (lf 9076653868811560468630) (lf 1990885) (lf 3482023) (lf 936838887815544852))) (node (node (node (lf 1679533) (lf 17181474884) (lf 1679533) (lf 1679533)) (lf 46734412161093) (lf 140203907735759) (lf 94568200896536)) (node (lf 1351843) (lf 5436465225) (lf 1153056760108089528) (lf 109963645616186)) (node (lf 12819161231) (lf 6510288969) (lf 3408183) (lf 950363986925699122)) (node (lf 11584834533905444192282) (lf 7315693605) (lf 1008913529116033048) (lf 1062947375842476052)))) (node (node (node (node (lf 1335429) (lf 17181212708) (lf 1335429) (lf 1335429)) (lf 69823350956087) (lf 13282160193960349040712) (lf 1144021519279570988)) (node (node (lf 1237015) (lf 8707664933691781955620) (lf 1237015) (lf 1237015)) (lf 99135754527527676485861384) (lf 132507191877809) (lf 8855274911780210950174)) (node (lf 15637815463) (lf 132506252353741) (lf 9445881521099734106334) (lf 8855365009061525962828)) (node (lf 837769598262853778) (lf 1827019) (lf 3490125) (lf 90169483231246))) (node (node (node (lf 1122437) (lf 97868346441776) (lf 1122437) (lf 1122437)) (lf 140200551866551) (lf 7449960491) (lf 1080969474624847936)) (node (node (lf 10330428896601853558792) (lf 9003074050948594499626) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12249124504285802504260) (lf 134706416615636) (lf 100067101294636)) (node (lf 15772115115) (lf 1098997070630109380) (lf 3285391) (lf 139653010145376)) (node (lf 1499191) (lf 12986944728738600517712) (lf 3473761) (lf 11945787412))) (node (node (node (lf 13490135177) (lf 107764488110136) (lf 13490135177) (lf 13490135177)) (lf 12953575601) (lf 1080994218401956012) (lf 14228414548)) (node (node (lf 10551960965571011592206) (lf 9002839868166017318962) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 131405532717255) (lf 17249001657) (lf 105565330604086)) (node (lf 1941677) (lf 1728711) (lf 3490079) (lf 14161477688)) (node (lf 35737953558553) (lf 1990891) (lf 3219847) (lf 792726996127137812))) (node (node (node (lf 5301854223) (lf 130857453863016) (lf 5301854223) (lf 5301854223)) (lf 117111747322053) (lf 17114718439) (lf 7084387477402337886232)) (node (lf 1351717) (lf 53331750395977) (lf 8523833451) (lf 123157785346106)) (node (lf 1071961176731336846) (lf 14564368585) (lf 3391803) (lf 78074452492296)) (node (lf 12819325099) (lf 15638241477) (lf 1144021517937393688) (lf 1062950674377408532)))) (node (node (node (node (lf 1335431) (lf 101166210285606) (lf 1335431) (lf 1335431)) (lf 69823216705567) (lf 16175145191) (lf 12215148598)) (node (node (lf 10268893331) (lf 8707691955289546227748) (lf 10268893331) (lf 10268893331)) (lf 8560262142083443769540) (lf 141303419117745) (lf 105563719991326)) (node (lf 15637815461) (lf 1080987069898670284) (lf 9408965512754617893054) (lf 123158993305676)) (node (lf 8929061901273685835922) (lf 6510321749) (lf 3457359) (lf 101164599672846))) (node (node (node (lf 1613957) (lf 127555160834096) (lf 1613957) (lf 1613957)) (lf 12819292319) (lf 15906726059) (lf 1144021520621748288)) (node (node (lf 10330573028832560971784) (lf 9002812845468741419056) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 13758980293) (lf 8523800631) (lf 112161729380396)) (node (lf 59926672416811) (lf 729159) (lf 3293449) (lf 116009482878996)) (node (lf 93696104730989123407855654) (lf 1585320401457315920) (lf 3195235) (lf 15838576660))) (node (node (node (lf 1400971) (lf 134152767569976) (lf 1400971) (lf 1400971)) (lf 17248559281) (lf 69826572574799) (lf 16107044899)) (node (node (lf 122056462221454) (lf 1153055656971763762) (lf 122056462221454) (lf 122056462221454)) (lf 8781650092566125297806) (lf 16443449529) (lf 113261912113206)) (node (lf 16040468651) (lf 1826967) (lf 3211559) (lf 2097375)) (node (lf 12416639129) (lf 1990819) (lf 3408255) (lf 140748897206292))) (node (node (node (lf 927828394254614662) (lf 134156257230956) (lf 927828394254614662) (lf 927828394254614662)) (lf 7822338331541218279556) (lf 62129856946281) (lf 112160387203096)) (node (lf 1026915284114751620) (lf 62128917192777) (lf 17114816699) (lf 112163071557696)) (node (lf 7583703085) (lf 1843417) (lf 3408193) (lf 91268592222216)) (node (lf 16845856939) (lf 15906676901) (lf 878307491057238046) (lf 140753863868436)))) (node (node (node (node (lf 1597579) (lf 96768432144426) (lf 1597579) (lf 1597579)) (lf 12953575607) (lf 15638241481) (lf 1008908582051905594)) (node (node (lf 10671546515) (lf 1153055656032239652) (lf 10671546515) (lf 10671546515)) (lf 5302231115) (lf 16846332147) (lf 8265069173412979130398)) (node (lf 12416589961) (lf 1745107) (lf 141304358904001) (lf 123159127523406)) (node (lf 3422855189) (lf 778319) (lf 3473749) (lf 17181032462))) (node (node (node (lf 2617368583) (lf 17181311024) (lf 2617368583) (lf 2617368583)) (lf 9371810785588751548574) (lf 15772246187) (lf 13423108168)) (node (node (lf 118759605084310) (lf 1153022671488221232) (lf 118759605084310) (lf 118759605084310)) (lf 15906480325) (lf 2023607) (lf 131952938975276)) (node (lf 11611234469) (lf 974919) (lf 3522833) (lf 134155384815636)) (node (lf 9076653869361651925158) (lf 140752589668568) (lf 3309929) (lf 792723697592205332))) (node (node (node (lf 13624500363) (lf 130854635290686) (lf 13624500363) (lf 13624500363)) (lf 1614019) (lf 16175194347) (lf 17046986878)) (node (node (lf 303139) (lf 1153055657374416952) (lf 303139) (lf 303139)) (lf 44535523156041) (lf 1153056760913527000) (lf 139650191573046)) (node (lf 12819243151) (lf 9076798002143725928598) (lf 3391789) (lf 1004403882979688484)) (node (lf 12953526425) (lf 7852597349) (lf 3539327) (lf 1098975073886666772))) (node (node (node (lf 5436219401) (lf 6789167521225479897124) (lf 5436219401) (lf 5436219401)) (lf 5302198343) (lf 62129722695729) (lf 131951596797976)) (node (lf 1892519) (lf 114912858317001) (lf 2089087) (lf 123158187999296)) (node (lf 16174686381) (lf 1777817) (lf 3522881) (lf 101164197019656)) (node (lf 1532077) (lf 9003074085041038983332) (lf 1080971123556745246) (lf 97867541135396))))) (node (node (node (node (node (lf 1106053) (lf 129753378816036) (lf 1106053) (lf 1106053)) (lf 35738356244511) (lf 9076870068535266164902) (lf 1080971124496269356)) (node (node (lf 46730922074131) (lf 6789203550022498926628) (lf 46730922074131) (lf 46730922074131)) (lf 57729796874309) (lf 141303419363565) (lf 100066161770526)) (node (lf 11208532105) (lf 132506252353743) (lf 115457101795695841518534718) (lf 113263120072776)) (node (lf 3959873587) (lf 614427) (lf 3375433) (lf 134149546344456))) (node (node (node (lf 2483101701) (lf 129753781469226) (lf 2483101701) (lf 2483101701)) (lf 140200686117023) (lf 1908937) (lf 1144021520219095098)) (node (node (lf 6715326495144419672198) (lf 8707691958588081111082) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 100344827939109294114947140) (lf 2007157) (lf 9372026940224896368670)) (node (lf 1044936280432230536) (lf 102762974726248130400632900) (lf 3162371) (lf 131955623329876)) (node (lf 7852204053) (lf 2089183) (lf 3375457) (lf 11140382740))) (node (node (node (lf 4899151881) (lf 134152364916786) (lf 4899151881) (lf 4899151881)) (lf 1441187619047669808) (lf 132507057627309) (lf 13826023502)) (node (node (lf 2080595979) (lf 7010591508201761865778) (lf 2080595979) (lf 2080595979)) (lf 100949364644900102929432590) (lf 16577781943) (lf 8264979114614571089974)) (node (lf 15906250925) (lf 1777863) (lf 3408159) (lf 14966669354)) (node (lf 1515577) (lf 1876163) (lf 3506545) (lf 1062939679260966932))) (node (node (node (lf 112161729888388) (lf 129756331606096) (lf 112161729888388) (lf 112161729888388)) (lf 97926681079912863791333380) (lf 17114734831) (lf 6863008534118911098904)) (node (lf 1368227) (lf 62128917192783) (lf 1153055660596461752) (lf 112162668904506)) (node (lf 16040583311) (lf 6510288921) (lf 3424567) (lf 140752455090226)) (node (lf 11585104751532957909034) (lf 7852564549) (lf 1080971123154092056) (lf 1098976173398310932)))) (node (node (node (node (lf 1597573) (lf 93469628776486) (lf 1597573) (lf 1597573)) (lf 69823350956063) (lf 1621353597059760200) (lf 878307492667850806)) (node (node (lf 2080579607) (lf 9002812838871671652388) (lf 2080579607) (lf 2080579607)) (lf 114912455614601) (lf 141303419347177) (lf 102265185058846)) (node (lf 12416508041) (lf 132506252353737) (lf 9445881521099733975230) (lf 113263388508236)) (node (lf 1089973376620322978) (lf 1728715) (lf 3539277) (lf 91268994875406))) (node (node (node (lf 11074084997) (lf 101166881374256) (lf 11074084997) (lf 11074084997)) (lf 12819325087) (lf 16040960235) (lf 1080971125838446656)) (node (node (lf 10330573011789929414664) (lf 1153055656434892842) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 130306155323595) (lf 2023543) (lf 102266124582956)) (node (lf 8633913990596238000266) (lf 118761551708356) (lf 3293443) (lf 139654083887216)) (node (lf 31339772796967) (lf 12986944728738600517712) (lf 3490145) (lf 12348489748))) (node (node (node (lf 900803497552822404) (lf 127555697705016) (lf 900803497552822404) (lf 900803497552822404)) (lf 17248559295) (lf 1067481769849749676) (lf 14228676692)) (node (node (lf 10551960982613777399830) (lf 1153022671622438962) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 113813078204559) (lf 17248985321) (lf 9371810780636921724982)) (node (lf 11879669927) (lf 2023635) (lf 3522847) (lf 14966833214)) (node (lf 4362543129) (lf 1925315) (lf 3416479) (lf 828755793682972692))) (node (node (node (lf 10671480971) (lf 134155988795496) (lf 10671480971) (lf 10671480971)) (lf 125907840344261) (lf 17114718415) (lf 7822257240352062128152)) (node (lf 6778363941) (lf 62128917192781) (lf 8523833403) (lf 131953878499386)) (node (lf 1450033) (lf 1777877) (lf 3506491) (lf 9126969352)) (node (lf 16845889723) (lf 15638241445) (lf 878296495940796446) (lf 1098979471933243412)))) (node (node (node (node (lf 1597575) (lf 129753513033766) (lf 1597575) (lf 1597575)) (lf 69823216672799) (lf 15638257865) (lf 13087719478)) (node (node (lf 10671562903) (lf 9002839860469435924516) (lf 10671562903) (lf 10671562903)) (lf 8560226109437932765320) (lf 9445818464107210014896) (lf 9371810767442782191646)) (node (lf 12416491657) (lf 1080987069898670280) (lf 17249067249) (lf 139651667968076)) (node (lf 3825623077) (lf 6510321741) (lf 3539279) (lf 114358739402766))) (node (node (node (lf 13221798021) (lf 129754184122416) (lf 13221798021) (lf 13221798021)) (lf 17114325175) (lf 16846282987) (lf 918844288233209928)) (node (node (lf 101715094462601) (lf 1153019372953288752) (lf 101715094462601) (lf 101715094462601)) (lf 15906480331) (lf 2023667) (lf 113261241024556)) (node (lf 59926403964965) (lf 974937) (lf 3375377) (lf 122606552645652)) (node (lf 93696104730989123407855638) (lf 141302345441489) (lf 3342691) (lf 16375513108))) (node (node (node (lf 1663115) (lf 17181376568) (lf 1663115) (lf 1663115)) (lf 1153027620231119024) (lf 69826438291535) (lf 16107462768)) (node (node (lf 122058542669974) (lf 8707908139066776682552) (lf 122058542669974) (lf 122058542669974)) (lf 8781650092566125265038) (lf 17248887001) (lf 116560447045686)) (node (lf 12819243175) (lf 2023623) (lf 3326247) (lf 950357388916310052)) (node (lf 1515703) (lf 1597603) (lf 3441023) (lf 801737494051029012))) (node (node (node (lf 3288457225) (lf 17181802604) (lf 3288457225) (lf 3288457225)) (lf 8412634141899923931268) (lf 62129856946225) (lf 113259898847256)) (node (lf 1324087979878400006) (lf 6510223433) (lf 16846315707) (lf 8265069192104676802624)) (node (lf 7583834161) (lf 15101272217) (lf 3440961) (lf 93467615510536)) (node (lf 1126004372998078634) (lf 16443547845) (lf 900827138461597726) (lf 91270471270436)))) (node (node (node (node (lf 1335443) (lf 97867943788586) (lf 1335443) (lf 1335443)) (lf 106115691372703) (lf 1908965) (lf 1080966176089964602)) (node (node (lf 12282159251) (lf 6567833617236861780010) (lf 12282159251) (lf 12282159251)) (lf 13893214411) (lf 16443662515) (lf 113260301500446)) (node (lf 15637881009) (lf 1728707) (lf 17248952545) (lf 131955220676686)) (node (lf 7852154917) (lf 1040479) (lf 3359063) (lf 7674638246268285353998))) (node (node (node (lf 9597689991) (lf 101167015591986) (lf 9597689991) (lf 9597689991)) (lf 1581121) (lf 1941613) (lf 13423370312)) (node (node (lf 972878684850667656) (lf 8560145030894435418160) (lf 972878684850667656) (lf 972878684850667656)) (lf 1062963875027697860) (lf 17114783987) (lf 9372026947921477763116)) (node (lf 1417387) (lf 581655) (lf 3375385) (lf 17181696020)) (node (lf 9076653869361651925142) (lf 843877) (lf 3342697) (lf 801730896981164052))) (node (node (node (lf 1417355) (lf 17181425726) (lf 1417355) (lf 1417355)) (lf 1630403) (lf 140203907735783) (lf 17047249022)) (node (node (lf 319523) (lf 1153052360450097232) (lf 319523) (lf 319523)) (lf 53331750412365) (lf 1153056760913526968) (lf 8855301948771138011194)) (node (lf 16040468623) (lf 6510288981) (lf 3277107) (lf 1098994318561935396)) (node (lf 1515673) (lf 7047258181) (lf 1597475) (lf 828760191729549332))) (node (node (node (lf 149538950479886) (lf 9002776810074652622884) (lf 149538950479886) (lf 149538950479886)) (lf 13893181639) (lf 13577312605488510795824) (lf 139648178307096)) (node (lf 15503646887) (lf 123709085573325) (lf 14093884496544902529118) (lf 131954281152576)) (node (lf 1581233) (lf 761931) (lf 3547567) (lf 107761266884616)) (node (lf 1581229) (lf 7449944167) (lf 10940039198) (lf 101166076067876))))))
set_option maxRecDepth 524288 in
private def p15336 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10e628b892886570e5419543b5806610e21d0c39b126d03461d080d081ef037c07b418987360ed2071c0e3031103e606f80f882570384095426784b6099a134c25b04d10b0e1ce82c2864f0c6c19343b387360eca1cfc39f0a0103361d080cc81a70e840694503873e140a27fc39f09fd141e1cf850685930e7416442c7873a0b1a160c39d05810b161ce82c48a7716c429d43c18b9a0f022c1c5cd0b0516262e2858a8a73171429c438b8b9e0e2a2b8c5cf0b1115862e785608abb173c2ae456b8ba615aa29ac5710b7d14c62d2853487cf172c1f343c18b6a0f021c5c5a307150d0e2d08342800b14c4002452b8a5600124d0c093019f0e84067499f86ce0ebe1cd83ae933b00640c9499b812e035a282c39f0a090b5e18282d6924f0764493426b805609aa482c0eb120914461d3851084f3097413c44a5864212921ddc3a307750ee61d183b8865f0c7419742a384c20a8a13ac25d04e909de12e8276825f03a409742d5874a0b52169c3a505a50b661d282d88a2b0e9c28a450d874e14320c9c0eb032506560758194832303ac0c8418d81d606320c7c0eb031d23b604d88ec81ab0ea406a40d78752035a06cc3a901b1143e1d3850e8a270e9c289430986e60c220a0c0e90281240e074890281b70ea406d4959874e080c4ac4999811e022c0584997819a0e1c1614995874a09fc1ae428d817a02e41ad804509c6102414649938ada151a184c3a306120eea2c6c5b10b190c361d1830c932312e428b892d874e13d449643b187360ec24c7c3a1011e033a4c6c5430165262e2b9824493130cdc0de42d788d20b5a2e8c5d3073e17442804951874e25424c3c4ef073e084c25a8500925f24bc4c2c339066e030a16bc3a900e60b5a194c31b065123964c182488acb0e842b244e189721382297c0050b4a14ba2e4c3a10b91167e04780b08b230e8410b88e48aff0e9c2cf453d8afe14f205ac5d30b2102b605a83390159246e1d1891a930702c44c0c5430aed246618e891892ff16cc2be82488b8717142e1497d8ae6091a48fc3a1123d24d6103808f123b090c48e893081870e7c06141bd873e24d20ddc1bb06b606f2061c0c3019d24f604d83710179245e1d4893c8b3f08b448b4565819e247412341b7819206dc0f485650adb173c2b645638ba6158a261c5d30b3e0d0a25fc4bf09860f6249fc389127d15f62bf857c92f717642cac5c50b2925e602380b292ef0ea411980d692df0e8c4b74975811602ba4b9c321072525c6078802292df028c11a80d692ab011c3bc430d861a0ee249bc36505ee0eba2d7c35306b6086406b45458ae615ec2e985b10a8a16bc4aa80ce8b9324dc04785b3019e153e2bf854e8acf17242b3496d8b56150e2e48542897712ec25b83d892d70dd4198491f923e033a4b4c5730af6174c2d885450b5e033c1c183b092670834499894092cf0ea411780d692cb0ea448dc22f1235258e1d3822701ad24ee49d8544928b13cc27883d886670c74199454d8a9a25141224961874e13d4119851486630c74198495f87d2112a196c31d065925762d885ae91df23bc058495b874e08ec4acc4670a25255e27a82009253106c494495586720ec24a9c4a9095611ac23683d892a3119c286494f86fa02f24a6c1cb036d24be1cf892e9277174c2d3421f8752087c49d492f8762169c2e985450ba224ba493c37d124d15a62bf85689297239c4a4c243128f16bc4a2c5b10af5104e1d183750825250e2e985d092830e7c25a820d0a0124fe1cf84b5042e140249ec22b1277028c06b493981fe071249bc367076124d628089338ba2174c2b98242877b0e8c1de49318742081c06480ce8827148c1de432b86360d7c195841311cd24be06783410a0124b6118850e843713d425c83a70a36086c287492b812e02f2494c4b9074e10541ec84f308b21432493c09b0179249618e84ab086e0f62491c1c9048524862d8854c923f090c48ec5450ba615ca48dc09701ad24061d18900923309b4197491789ea1314287491581d2015409f812e828310d402a8141025d244e1f8844e92230f34225490f81d6127c0c845858b4a1612486c5530aa11e2e15b83928b6f0ad41c944e784b60c9413444df89be0d24273455f890e112a293c3ef01e90f9e293800484d7096c1f3832504d50ace15983928aa7172c2a94533890e1e2a294c5290aa510ce1e085330b6d04062188433072502961ec802302020f6401184c7014a070a294c5290b72102a2adc5550b9a156a296c52d0abd242e1fc890981ca242207ac0e501e9242601980f4920f097401b83fb04ed0cce1b783328ab3172c2ac4905893e064a481c43d00ba04ba480c36b077511460a6844d889a0f0c22848ff81c200f407c48fd8ba6151247dc03b080203e247cc3a3063a0dac1ae48f787460dd428f83bc89f30e9416b429b89f213dc1ec429785360d1c14b443981ca0fec07a4437887210dc1c9459b86f60302209c5a90823173c2cd43bf88260efc20848f590020444419433b86820cec28048f387460c0c16bc27f05ad144627a851091e30a7c15f48ef8a8a174c29f48ed83b20df406040c38a0215342d885da8173030c1a580b891d707241028187036d23a6026829891cf0e6c1af83950761239604980ce91c70e6c17d836707690eb61cb839b05e20d9c1d640f180ae0e4a06ec0dd01e1) (q (ReplayFast.packedGroup 6 0x1c244da86e489f3011c3684305860a13e24dbc22513c50a66110851d13e10a5e14c89b7052d0b5616a82d904fe0c624b6c393086e11bc15146cb86e20cc2348c96d142d0d261a4834b03cd1a2610582070d951a0e34186890d2128fe0b88248947b083c48f8389037928ee1798441055a120c2c6c58d0b8d28e609783c301e9283612f831f06b9230e00c8323141922b6220847e82af056c0ab8514914724a4198487f90fe228c09c81331159228e461813711450d161a283510179272e1a489ca838303ac07381c08d13081c3444a1986e228621c5c31b07320e2a2f9c237098a026c0ea85ca8be317c42f98022946f17fc3008022943328a419883f7143209da51ac22f01b113e623484f894670dcc18183ba94170d1c1dd432987320ca2344c20504121a2202cc05914151a2e106868a8b5f08cc2d74a2d874e28ca50dc36b065d15be22a8a1b0a050b460f4856f0ada24842ea8a2c80b7016c1684a33863e097c1be84b906b928c61b383630c9128be30586430882196a306c1870f7d181e1b5832c8c0b181430684550c0d1fbe27d83928f931efc3f781970f9117461ca85d086f7097412f837b053128b60648a2b842a0e7e1cf88e98682033a453c8bb114e04e445048bb826604dc45d442586f6097412f842511d1288e2628a22939308544e44a2986e20cba4fbc25d04be27da513c36f065d28961be831f04be12f4511c09b06b927163d6819f0f49172628b89c4883f0c142d241e781f608a40e141e583ce0e240f244198832107a231c3810712172222ec46308ba0f6247dc0fb0381037e06f88fa92770e5c497490d8e861d2c099874691a725fc473474f8e861d4c09c874a81ef243407b46e38dc61d3a466c06d0e651b8e1d383a9119a234c34586978dc61a5a469c8cd074e0ea434286cf0d870854361442b885604aa2e7c4b50b9d23361d488cd0d07083c10682090d0523361d383a9119a1b2c1038688919b0e9c1d4820504161a42345c21704261a2a201c03b08051b8e10886e2919300f407c4403880603e245bc3b303120dfc19a82c29127103429a855691170ddc1de41b586fa13920d9c1b5068206ca013c133004e03723f5c27d05c60b0a3e2c7c50fd6224c0ce88c88fc7068c0cc88808f8b1f143f181a311151f160cb81990f8922ce45981a303322232459c895033a232a452c7b9101a068c42b446188c20a0c169489f853e0c042228271057d16261b0858890e70d940c4486d866a0cfc1d7893b019d20e6439883908fa21b22d6c5c30b5921fe43f889b026a2212447c19f0fe9078e0f1882a910f05fc12b487b826e1ed23f3c8b7112204e446947df8fbe1f9c459813311191f9e09a813711011f7e452889f027221ea3dfc7df0fce223c0d387be8fcf06940d187e68fbf23343ef81a9110d28861628a1f86fe0eba177c39705de0eba50ec0e701ca048a01bc037065d27ae4f583b094370e1416044a1831e128c250850e923303f4203436d86da246250cc035065d028606b809d0696028406c832f00a600d40114a058066281250bc3670761285627785d094270d2c1ac82989327264c0f4409d813a035a2d7c4f50b5e143a508c4550a0924de0508936941f011c0564a0d85460e4a2c4c39904ca1622505c12f02c613cc28a4a0987f203d24fcc9f9016123be04788ef131d281e1c083b08ba317441d74a0587ea052c07a4a03812202c2194c265065115a62b485dc94030dcc1de49ff85f60eca4fec20b012627ee1cd82428ba317442d349f98a8616ac47349f786f2108414a49f58012013a4f9c07305b127c626289e293df02bc059819903d127b647389eb88b6169a4f4c30105a9279e00c800b00cd2796130839293c7119c28949e18b6614f404049df937e1aba270c22508de144a202c50f0a26138427284f309e210141f583d893bb011c35949db928a14324d0c8e7042203242d388fd134124be064821509de24ba4ecc0fb0241138628d84e093af11bc35b49b980da26e416249d5884e13924e9c06d019926d606489b48b9f024c2e74589864e162415649c1938203324e8c95d0761273e0368796939b13d428a412581f6049225bc27f05a5129625b84a493970d6c05e49c980da03424e3c27d0b7d01c61be842303be1392037c06f00e2008a2cec301053e1672478c30111e1271625c850c8317062c252441f883e0f624e1c5950b59030604b80c093830cfc16149bf842203244d049bd88aa26ee16382c5067e26e61c380cc936f09fc18a42b5863a0e4c1978035056a15224dac215131d15162a185449367014c03349b1861e0dcc1dd49af814608d406b49ad814603522e7c0c90b9d26ae11d89a989ea143a4d3c5950a9524fe11a85ca8b270e1427f459187120e7a2a4c0f100cd116e47e8943127e1642150c2a108b60b4a2a2c5490b2615124bac36312e9269601680670022013a168c43705a20a8a4d1c091039602ca1e0c40b078216ea018c03104e9265e1f884e292d30fc422543b986ea147c1dc459d88d20b522c4c5890b3924de04e802292530fdc13b4925853e0b4a2e9c3750775173e2778211018517361c382c28b9703ec0e145c58166150c2d581888b7f0a7416045b581f606ea2d8c4bd09c5169613f82948b4700c419745a180860d72146c37d0519162e25489248a8b0e744cb439b873625a2280c39b0a89) (ReplayFast.packedGroup 6 0x9da29dc53b0af514a604a894e837703ac07381ba81f314a407c443d841e023c21e429f874a0a7a1c8c23b00e614541c882d906b2036a2cdc04d0b3525b65168634869f0e9c27a8393046213d41a78a79139a05540fb43218642064a2d0c3a71445026604c85a088a3068441642bb857611423b3c0950ecd14261d3850912d929de01283dd05120c9413489b99372103a27fc1f10325101605a89430b7e0cf427f42d189de032410a82d0824f146c20240fb830203ec4ec8a77024d2ace4e88244877308241214307860e0ee2496c4b90a3224b2558c43909e21722557c51911152ab611d899a940f0ddc1dd45918ae6281c2808943066e1642555c0a301ad240611a8900955307344994985930a28ac2d34947839e0d9c4a38242954f083c474898a8acb07242b24445888a0f6250dc5a31435144e25c8512954b06740d0880a95432a844064a03839a280a4bcc36912f12406051807301b509de3658a2907ee0dc405c827712012a8e11a899a83c7217c0f188488fd31fa40d1819d119d1fa63f881970fd12a863dc819d10912a7e0c6808501751f0622a87c092c7025c4b14a4f8446095a4bdc49f031d1fd61ef80df04ce160c2aa443b887604ba0dfc3a9137906162d385b30ad615f40f48243030a06fa0f3c4bd03ae079a3e0c0b512860b120e8c1d11279171e4cd824b1255169651384ac8b2f1f040d088968b2705f422e84968a0f127452784ac85fb0bf42d24335872e0bc41d942c18b82171c05a895d076606241bf833505810cfe3fa88dd03462272163c31d064212b2162c2c7058a0cf42c942c985d223c42d38a9f0b2d034606980d1067e0d041c38389059225ec28343af8b4e0eba286c4f50a190026005800903e204f409783cd032527261ba8519077901c625c851700e11e6e0bb897f13fd107622a879a8677083c19d41c1813612f40e041d98a3612e427041c183b2070220bc41d082e25124c2c0c909de26140c4433b928623f419d43af81a6034419c83ae91e302d447e88f09273152c49c89bb8b2a0cd41634597876606241bf8596936f01b447e80b50b9a080c28984531375269e17486898b9a169c4d34683839e24d2260c6890d05062e260818a86530d84194486d8972146c4db42c3842a032403682e9139221b41614a9386ca0bdc0368a92951f127c2564a2b8192250c47e84ef145528860498a20934f01b41748a8f03120e0c1bf833501a2269c52345978672165a54fc3830765165e036859705892a762378a84913f01b41748a8f0766080c2d3851511fa02d4229889e95372a3436e4a9982ea1ac254bc1c9048d2a5653685b294fb116c53e4a9384fa0b0a19dc0d101a60e2419d487385ee21ca548c2e90b992a3e17483b30b9a169a546c1d9097a026c0f34a8b839228f2544c1cf03961b324fec1c913f92a1e1b7835c950b08c44e64a8388ce1722474c8fd1286140c282838911d12a0624f83f90959281e10785730af60e6c4a1895d140e0cea53fc1c91265287e0eb8a1e94fb169c1d94a7b87e212b2138ca0904e203d253cc3230642064253bc02f141115be282833d0add298628b84b90846137250bc42313b127ae1b381cd13f9263e29f854311fa16ac4c7492192ba24844c7ca170706263a061c367011e085c25a89eb08c60e0c0614a21896a030a50fc4bd08460d2427145cd816a23f403680d301a20cfc2e649e9811e034a4f2c2fb128d27061738947928e06220dfc1c7037d26f618f89e4869b0bec0c4429f853e0d3416c46ab82ee05c43554461853e27a2150c31d074a0a7c18084610541171617b80470b8925ce03689bc913f227c4b949b98b0616ea4b9c2e9137123c603689ba890705d424148ad82ea22b244fc33f058d12de14f82fd096d0b0e2a588fd0b2a169c50f82c28543227c530426f86020a7c23083a504fe0a844b9844504de23c24b9c3d9053625ca1d7c383075d25c614e806d1381033606689b9070602d42d3899e9273152c47e85950b4e28823b3c351013225c2114c22912711a4607d876685eb0bd40c4427987f609e22cfc8ef0b3e0e0c34848a391460cba4e8c9d10af529d6049820b01a529ce4a388e694e303ac07381c48d13083c34445ad8b5a12022cbc5970a9e0332537c49308991596049856484e309c41994a4b89ea292a536c57d048929ae0bb8244938f05c4122454d93020922067c54d019d0b7616e89c6941709b4514434d869a0e4a492c2ff14162492534c2ff0775295603282009497119c52a422d898a08b452546c3842e1b0a52dc29d14b505b611480fb030205b221ec06d053a10f205fc5a3017d299e262822d1399075604d804d03aa166a532c173115910f606989a714b50a8e21e82a294c705dc1244a6185360e4a52fc45313992976036807e94b70b84161474d8e9a0e4a52cc1730491295e29b808094ab131411b851493c7131411b89e28fdf14e404042ab85e61104155438b853a0e2a3b3c22902d91d8e1e983cf04c21fba39fc7630e7e06743b34a3b82ea28ea529c0470f11120e220848294a302ac3c34a4f87860f1427d4a1b86d60cc44948a1a84ef0a442d18276855b07fc22642a985520dfc1564a4d91661fb2525c46f139929260ff844d10e9291e03682c2838721443da80ab0f05027e0dd81c3013e064a522c8b30fda1f1c521c1970fc9290602a806693e3))) (q (ReplayFast.packedGroup 6 0x25e4359842702fe04a21cdc367011e0e6c0ed82430d610efe04586b9075f0dbc19842c5811e0d9c4fd40fb82ee1af40eb8a1f084603ea152c1e70136073c332428b8b4e23f44df821b0d5d0a1e1ad809b012e1ab434089bf0d5e13d4542889f13ad09d635789870d59099e13386b3082608044d886bd04ea104c358427584ea281c51982db0d6e25943408279841e034213acaaf0d8109ae04b80d481a31154162806d01a1099e13386b284d301cc51a42678cca099c2098373146609a435883bb05b61adc13586ad135e1a04047806d01a6272416286c084d705dc0e682470ae6250c4e486c108aa12d4282426994021ac413485190d8109a6106820f0d5a26bc340426793621af2131c0a3097a24fa12dc1cf133106de13e843c836b01b4172827d011e15144bc4037806e28220c1c06d15262a441d7415b8306293a053c0170042029c506415989720de420b84e4824f12e455881b4821312e409341038d5a084c35740e180da23c452b40df86c6153a03cc187036d015e4bc86b280570fa4242844a804b10bc244896880271d2c03c8131004a080400988010e861d0401581f3032500ae3a5807900ae20843d281990ff900963a58079004a04d401587fa80f3015c009810700f1021e055877e80f3213409880331412218c0d387b080af004c01281350e9604c402b890907f623d202bc10307b61fec400803500f2200c15c806700ae014c07081090fee100406f85570a6a021c142840e810f09d4494896b11460c641888347091a0b6203cc08708f60f6c14580790f1a05643fb815b02be20220adc3ff081a1d1c2dc41038206056a0c9c0350b6e1522081c111076a20ca009c025026a1d2c09880130206056c088826b1069056e3fd811f1009040e009874b0206208440282630f4a06643fe805107d6042e24f85a48207004c014813100662824437884f034e1eca014c13104d5004e01281350e9600a4144801301c3038408881170ef103863fd8087823a1dca009c0290512009409a874b00261e943b7804982261eaa009c74b009200a41448773050e208440187430e820a14098805103321ff424f802d010e0ac41c981f30326063c0098927009d021e0168067134a0064493890e80a3069c405404980520a240128135103e012447780490226069c3be40499076044c3c3402b84aa2032014c0250e960124014802b0f4a014409a811304f1014609a843f0ef1012601281350e9604c4024840100a21fec4088033020a0f82028c049080204c40288111020620540198a091032069c3d340518e96012420083ff02b5012601281350e9604c402487fb087e00cc13c8a09107629dc3d5404980920efc1f1813100a2040c3c7840f0066014c2dd80670b0620b2028c74b00920efc3c681590fed012622883e304b60094070874b00a223fc27385b90b7616f42c1853104d2099c152807b021600e402483e7010e1e9c08187a489cf0f8c207415b8fee056c404410b82161dd408187728217042c08987f688a30f8c2aa87530aad0efe08c83e3004a04d43a5813104f210fc1df82a51372099a21fc1310ff600bc08b83e1941220bc41d81a70f550efe089878d005a26ca13cc1310ee61de408880330efa28243c381a70edd0466200828900520f8c3fa80df0882224a012c11910461d2c3fc8025103e04540898103105220943bb880f080229dc3d440258e961fe408c882307c600941428131103a00cc504882912120fbc412847d077e16ec2c187a904e300ac27341198e961fe4083c131076900963a587f9004a044440f88290e8a1ea2012c1310e961fe401981070eee1ea40128823120e09c413c402582621d2c3fc8033103a282441483e1004a16142de81190e8909ae1f789088233041408c880f104a1004144847d0819009601281310e961fe40198a0910520f8427382890a4e2092083c74b0ff210fc098802f023620941ed887b103a11f45048829020e203c200840b0b7216ec2a9858311921e4401f8451009e1b2c15282790f5209ac411487b8e96044c3fc482d854a099a3a5c1370e9620b43d4474b826e1d2c41484d310551d2e21f81a90e9521960f98200905b03b40d188218ffe04dc410481f8262242a3a9c5830a6a099c220840c8e9721ec3d44749864a219207cc40101f10d5e1ab84dc8e8f154c06f4745834e208203ec11109bd01ee22881310e8e24343a2807d00f60404227407d8e9204cc3a0407b80f61eac09987a480f70fc403d883b03521fea03dc131089a04cc03e8773005a01ea03ec07d0e9501ee0988133089a019c029878d00f61d2e401849110191d163a3890d026211443a287f90f52040422783f1035220a23a3ca0508a304c422887470ea61d444138133100e00cc3da854900ce282400c8875105a06844224747826204e409a87f90e8e1d1401980670a920064504882d0e96207a416c1f30946064a3a5c7a9034220a2228c131103a20dc3a58749026e1fec01980670a9200643d58033105a242450483c51076064c22848ef834e20ba416c7ab006607cc504882d034220ea2e5c4bd0b95153e10380c911dd152e10788e8858b153c2ee854b0b2a01b422a82c494f30de425e81d713a929ce016804e935324dc1ae45c786e2171a112c519097226a2093c22503ba0df40934a2394e60ee2477c1cf011623ba4a7c6cb09a6) (q (ReplayFast.packedGroup 6 0x172a162c6890592085422986190a36144a111c689044617c214cc1a3107d09ee0538221882618ca053c2210bd6029c14c83a3144a185a053c29904f60b1411080a7155e173c32f40a7835a0dd41d180a70972173c2f642998532194a171c31f0ec50b5e1ba83a9063e0ef428c8762858b191c14c85fb0442178416285fd002e00740078021074628942f88205047e07841e783cb155e180c238823d08aa2172162c51f11150a6613d82990c010afe0e4894a856b08241384299856a0a6432f8a2d011a24c447e85a711ce0974514864e8533081c323898505ce0a6432d42b5844217aa13dc22104f60a942f5427b83c20f3c1e9827a854b025c51642998c8e0b8c16d89f70c7d0a2e18789f685130dd428f830c844308840f083cf07a61a0c300827b89f606fa138c4ef08aa140a110c2210d061802110c4b90152191c0078017139209c4329861704420de4027827b0c7e0ba40238287862e1e0213fc25d04c20afa13dc4b90a2e256a138c205039a2724137894b0ca509be123864e84c7061c10288c6848f0dbc12e832e846f073c51142278f7e1f240cc819d112d072e1af808b0122072c4fc4225897a08861d480a31419079e353806d0e41078e080895e83a30f74144827082b3261c2eb85670253084c25a81d0821301cc1894103839e030e123898112f102c60bb820d077e25f202cc10300af02c435780590d62015c35681090cca075c13186830d0102c602c86b10212199402b86ad039e079c0eb826301621a0202cc27b00ae1ab4305860900b21b0406186b3044213140e9851b02b2143a061c0570d5a016436084c5043e1a0406481090cca023c1b382990d7a0bd42d388fd13a61adc28d84e080b3015c356821f0d0203240848665011e0d9c4978a2b136a13bc10a8397072a14fc2a386b50d7215b41b689dd13dd015e06180570d76016434081090cca072c09440c380b21a04084866500ae1aec06186c10422082c357821b0d61016602c810380ae1aea02cc1ad044a1ac411380590d8207ec0814059844a1ac4113820301ae0d6c06c81ad0a3616bc25086af00b2078a113c2250d6208dc25a86c1044e146c42f42378212199411286b106ce08dc35e82fb04fd08de0848665044a1ac41b3826f0d8208dc13fc1890b4e158c0e8827b83f61aba137c2270a3a217a11bc1090cca072c04883670c1618242e282f105d21acc35a86b7096e09bc22986af0a0a15a40e842258212199411286c1041a08da112c27b0212199410286af06ce182c304822509721af44b088e30b56150c1628a0284f704243328237844a1af417d894683a302440c3894c821308dc35681d100ae1aec473827b0d82169c4a189870d5e04244b2868084f704245568680846f0424340899b021208d4340410983a2015c35d88e70b4e23f408486ad08b626fc36086af04620a2c3588a7500da1adc237822d89722732084c27b02121abc0fd81d100ae1aec47385b30afa169c358822d0d82083c19d854b00d2114c1528247030b05bc348410984f6026c0e880570d76239c1ca80c9125e1b0411b84c508de145427481090d62081c0c2410980ae1aec0e88395125e1b043058609021109ee0e880570d76239c2d383950c16182435b8a9104f61abc49782070d820424358427b80ae1aec35b82c908a6074447385a71522299c360820f03f61ac20e8c0570d761ae418e8371056a1a0416b86b505e20cd42d388fd016a09fc35781d10d6e2a44036829d148e09ec0fd86b114ea083c35685a10d81074602b86bb056a1a0416b86b5066a169c35c81d10d660dc418e82870d82116c356809b097a2652143c0570d760b5c35a83350b4e23f41cb86b903a21acc1b8831d050e12e44ca427f80ae1aec15a868105ae1ad419a85a7016a23f417883970d7207443598371063a032449789bf12e21b0435686b704fe168216bc6b903a2282c35942b58d720ea41b885c713360ad40f7820083a3015c35d88730b4e23f4146868105ae07440fd89df0d590b5e14686810d62077c02b86bb06ca24f44fe86ac851b0dc413cc1df1255089602b86bb039e089425c851712b204a44ad868084ef145c4f142258d82015c35d81cf03ce1ab40618681041a251c17486b705ae11a403986b308c20bb435a41e78d82015c35d8367044a1a0405189010d6e0ba40c485b30afa0ee40f386ae844b015c35d820f025103ee515898a81a70bac13c405788261ac402b88f70d79015e133823f06ea05dc17c83bb01a6272434086c101f609e435b805705fe15cc2c385370b32091c0e382250cca09d60238082844b1ad413382770d720e641b08265064e129c14640d391ee1af44e486c101a603ee11282090d5d034e0bb847306ea26bc1de86ad13921b040698573152d034e29186bd12860efc35b805701a61a0202bc6b108b628ac02b86ad0d5e0a9407d40d380e628d44d6827480af1ac422d8a2b0d5a1abc1528a8d0cca023c0698056877f250c05a845505d615ba112c203044a1b041cd85230d62083c1068681122e1ab21cdc3750779095e0e982568163023c1b3860b0c1212e4542846708de1af435b82e7031216ac2a180b1058b022c1df89530d71034e47e88e901a6114c034806d11e61ada07dc53f0a86116c2bb86ad01f6091a094c3670b3e022c35c808f131e02cc02283bf06de00dc1cd82c50d62) (ReplayFast.packedGroup 6 0x46c07a88368237004c41340f58266201a017c02f0236282426f4009825e002407a4037806e0cb218bc8a710fa04d444a430f85ce04d43e3430d827222cc5218a4c854f1fa415387ca861713bc0648215132626d217ec43b07250bd617a82fd0fb2067445842fd8346065c3eb42f591061f8c3de42ef83521f6409987ce85330cfc14c81a5034e1f2a14cc7f103522262097c3c3078a2674097418f831e0a643f0418f832e06643e14019831e06341e68019025d04de09b87da85db22ec45042e78fa21f3409c87ba85bb0bec4f088e285af0f241ea84ac858b13d40fb42638392098a161c19703362272160c0c9040e1404121427986fa09e2153c89903322242151c36f054612ac26e42a584da0bf2151c3ed07d60cb20e0c1c10c290a660d18888852b12ac4b5428b86460c82018c29100610a261fd8033029203d2143c3f909c509f61f882c684f70c741c942598676169a095c42d0806156c095422983ae063a112c20f0b210886103898484370da42e2421986d6286a015c42f0055051e0a38a6e80b70e3c02d405d80ba0a8a052c1bb014907e6175897283bb0bcc45641bf85e6120a0c5c4c7045103de10786c281bb05dc067824506722792001c4f703150006001800101ee03720dbc19d034222720d8c3a907260d4406b4195879a0f0c25641839072060c23b847910d5060e41b8475106904a60ce8298819b25dc1ad896080e311bc1c8405780ae180409480cd00e2191c0c181b1032a189c0db82770c4106de28c83a3144a178c25e806d05d605dc4db85370102011c53c861a832b06c40ca865e836303340c186470362196c1d18a2505160a242f58643036e18fa0d8c0d30c8d060e0c1861681a30bac0684195925a03320c1c0710c4a0334496865f02f712d40498a8a80af015c329812902f6272432f417b85ae0dd4112864712ca05ec30b85eb01630734058417b91ee196a094c221019b015c329407583fa016202bc0cd00e2191c02b80750252114c32382c90c0104a617486010c4a04a432f81fb0c66083c34441298972145c286407580ea191c0388625025212e417486010d120b241018a5e82530eac32382e9032901d61d58315002e007403a864700e20f3c1e58625043611c40d883c7079e112417487a10f4628bc32d847702f61e7a02bc0cd0c8e0b0c09481bf03060ba432f86430cb6115416088ad03f2015a0c1c2c30a4208640c141bf8c66033409482c30c8e0ba41d582590cbe177c321829d072e0ecc2d385a9128615c40ca8473037e185c25a820d1282141427584ed08ae08bc211818103ba22fc0b881fd00ad07761e083df07b60a9a0cac65f0a4a065432d41298586191c17483ab04ba097c10d84b904f60a944b083150cb618cc32185eb08a605dc1b381290582120431f840906f20a520dfc3d3078e08941b784ad143d060e0ed8886819b03340df8647030606c603686008307005c00e81bf00ea191c1618733144a06c411381830c321ccc51282e90d121e74164820f08aa183c29086da830706c400b801d037e01d432382e90f2e0eac0ee8183062d07763ce82e90a421a2410b820b0c6906c600b801d037e01d43998a25001e0f4c01085f104fa28b40ee81df0f2a06c40c8879284fb005c00e81bf00ea1ccc5128021001e17c4161808d044e077600b801d00ea1cc4323839d0c0612d40ee82870bee09f41b28343098616542d387eb06fe0e820eec6030c8e0f3c1e585fd08e210720dfc965058503362f5825d037e289c06682c30c7e245c323827d05860e74439822706ce07ec30b85ab0a86169c048897903ba073418d862883bb02440e684c3096a18d20dfc0cd050e0b0c0df8227075609741e983c703f6289c29281f3095a1ee442481a110f1033600b801d00ea191c17483ab001e0334027806503ba0c5c4e7860083bb0ba4162806d03ba1db2162c5f70bde011c3c087890a4212542fa81710ef103361e782c3044e0a1c00b801d00ea191c130831f078e0194300806d019a2334302839308961e640fa8012858701c43124287861627da13dc4b90a2e26aa113c4f5074e26f2111c19d0ffd0336047806d05d224e4066412985de270c16e40a780d20352038c0a70c6601c41438227025209ec0078017009e191c174821f04450a1e094851b09720a1a113c129097209ec053862b0a36089c143c37903b62752113c27b0252029c315864700e217940078017009e18ec1728047044721b4143421f8bd60776023863e832b191c1e783cb08e61154238831511bd04a613d86530c8e029c038865f04ba18cc2f58129072a289c327412986ce0ba40078021003a005c4cf82c30b4e28dc2b1821f0252185a0adc2270f7e066c0cf859680e3056c0ee81e100420f4c03881ad032a097400783c7145207fc07a84ad0c19056e038827b014e191c12e862b05d2056c2fa809712da13bc25a8213145218a41af85d082b718ac17482110d1101c61be80a70c8e007400b80710c1e289411285f500ea2332038c27b00e208740ad4183809a109c1bd415b8406191c0078021003a005c30982e9044501c60ee827b0c8e003c010801d002e0b9c30982e9058a1484038842502b6186430885f1042a060a162c64704f60b9c30982e903ba003c1e78021003a0f2c00b86db058a17c44b180970c3211c42cd8455062e21a2173c1dd0136)))) (q (q (ReplayFast.packedGroup 6 0x4ee20980050e02212c08dc3c50d2903de07b811a825705d44174125813a0aa208dc68b0d09040e17f85d281f70bac2e640c784620b12002c005068e031a077c65d00dd03b603780730c89031e002851f11da281c55780c3018e1aa436e820b039203b40fe805902e609042b985750ae205cc10582db0b9a0ee43918383070e0bfc155871681db2abc47686dd03921aa4069c0930416247437840c791da031c0fe805901c6033e06983ed02e6033c122845b0ae5033e0b980cf14da163a071c20d041e1a1a069c173140e034c343820d048215cc2ba8943077e15c44a0869f07020e1417f82ab0d35034e0b9820f048215cc2ba857108b6033e50382db01a61b5418182ff0da2286436986d70882046a063c8ed155e0ddc11f84c1047a2a7c06780c7039203ec36440cf8d1e1a1c0ef8262818f090c2b98a2b08b61b22061caaf0d4a1cbc0bd86da81030bac3e0400581da0014053808080ff174c16d83dd0af214e403f40a783fa01640e785d305b628fc29d805902e20f7403f4081800a03b406185190ba60b6c1ba8177010201ac3918a3314d21c2438b80470ef2051c3c1844102f101ae03581cd018d01ae0bb82490aee15e42a1853900d60c2438482e5014e25e2035c177049215dc2a18573016a15ac2b186f1047e174c16d8717016601ac063c96f0db901ae0488205030e23ac0d981e5066e0cf44d18a5b0b7e01ac09540b382620802040c177016203145198081039a10fc1048a6b0af214e413a89af0da1020605880c5146605dc12485770af2150c29c80b30dca011c4bc8081014f023405340b382ee09242bb85430ae6250c10484ef130e06f41a08337016625bc27c40c58dd213bc554896f0da902c605880c70ae629ac10182090189031e4a183bf056a080c062caab0d91030e00280ed0a3e1bbc28c872f007313bc554896f0db5001628c80ed000a00e406186a9039e07f402c8a590af214e42bb8543011e05cc4bc87090ba628cc16d8a5d0e45030e0fe80590a3e174c16d80c3039e29642bc85c3018a1a7c17f8a33089a1a6c34c8441008e1e0a062c17308aa299423f869b00260c2434c8047087a05543c240c380b205cc047820f01a6033c5358383070e15d42b882ab0206030c17f8a330e05030e38783090e0d00e607683ff01da00140e78177049202242b98935041213bc1df81bd0d3e0d045198038811305dc124857311fa1a3c047820f01a62a9c4f480c30dd2114c03488f313e100e60618698800b147c1d186550cb21a9404785190e5e083c34186ef03fa01640e783570886090c51e8389018a031c39385730aea15dc19b84b1096a12cc1f1831d11fa152c2b08543016602244f4896b052a00e425384cf09a60f84295852f000a14b42de80e3035603bc219840b0852235a076c51f0cfa146433f80cd03fa01640b980ed122e19ac25a81c9041a09042b98a35128601cc1e040ed80b206c433a840d0cc6083c33e805902e609142b985750af2116c2ae85c30cd604ec0df81d701da102409241b18cc619f402c817301a62a9c33b84531249033633f867d0ce2033411985dd0afa08240bb8241039206c2119c987036326bc33540cd81f6198a02dc4f5046603340d8805b01b1111604588e4836b1be40da86f28887083c0e7808b06ae0e241f1443f92de1b2221ec17112a90d2e06b834b077510be0098782810b02140c6442d86b2101a008c01113e9106e25f841a84f709ec2564425863a2a1a210c3a91351107e49b80d4883b05c43174079812601e220dc40713b500ae098802a84b70d8c12d44178486152c2b9440f81920ee21fcc3c50e0105e60bc805887b70fe433f421587b6085439743db8d261a9c104868c842b083c10a86de878b085410786e085cf11f41ed80f884af0f14488413784ae0b9c0998136861f004c3da427189de0c3c2ea8270881b19f4220867488071bfc22086f48803085c510437f82fa0dfa1eec06914690e3612f83dc83ef13d40fb405b871a016a108c45f08b2119402b83d880f3084403c41278a2e049a1aac3550ecd0ffe1fc86a887f7073c53143dd878e0f4c1ee40fb82ee03ea16cc25f04c20b621fcc6830de10fbe1b784ab083613721f6c1c90d0d0d5e047835687d70db438b43e988ca17221f3c94906690f8e0de824306820cdc4c143e18202112a07dc20f01f50f7618b826113e6015a1e5c42106f2107a1bdc1cd06f50f06508867684771fbc2bc40db839a15345014071847601c404e8057055101c611d807100e60d6c06d41f7846607da158c2b107250ef60e4866a8773082c2b242e5808e0b9404043ab8aee0d044c6439d83ba1634155431585aa0c521c8c45501c10dae1b589fe871f0ba425a820d077e284422a85a70bb226ec1a6438b88861112143c3ef050d0b6616c805686ff111c24b437b841a0d9c1218aa9070227421b5c17715290d860bb897e86af073c48f4271842a09c202ec1f500ba0e4a1a3c377012e02ea1a1c3d10792157a19fc829101604cc41d42c38586233c44881a511a90ce60d488b4865b1cd43ab81a10ebd0c9e3ac873703421d82190c87903521ee2161c2c31132067c46e42d384be0984169805686370d1c1ab431788d2015c22e430f873a0e2a12bc30f0f7904be18b812e843b087412b42ed80262142154c06f01b104be17688828237099415440f58026) (q (ReplayFast.packedGroup 6 0x9ac4cd807f02ce057403783c907a218b42248182804700140038a07002200c416d8377002a148c0fe851f00460c0c37f86b10806113437d86f30dea05d41cc8265147623042c48409023a129c4e584e28047004428f8007140e00140268312802314642918a550a46005428f8011000e1bfc00281fd0d621c0450382ff05b6011437c81750721001e2918007002a19ca008c52314aa148c00a8005000e004448d86948023008c33040078a46005400886f50a3e1bfc0548005008a0bcc28c83750ba600e437d85a3000e00b451988a2805b1a5438086f9010211541fc80e103fa2a62003c523002a146438082f3000a0e8c003802d14660a4414783810df2181c22a84c9080a10942e080a303ba04ac0fe86b08073005429180a90a3e004428c87010dea1bfc002804506c60e64045802d0d2a023c057853f0a8223f405a841103f20ca437c8a330de500b629180150e0200140038a330df200b435881fd135e04aa016c29d08aa0e72008c0050152008c28f80150a46011434a808f0a320dd438085d3005a06ac29f80d112ea12f400886fa805b005429186ff11fa02d40fc81030df1008e1848006802b146400a40118b460db4008804e802b010c0bb802d0072008c00a89270d521bc420786dc807300e40028023005a281c28f8015007e01ae084826a807f0e8c171826b140e0ddc025828f00fe03ba01cc065005a148c100402d83fa00e40168023002a0014021804500b21aa438b803f0181010e28f80150e5d00e600280150046281c16d851f005a07f4081803902ee0114354872300da010c01fc20b153500e602286bf0d4e079c0b8804304162a3436d402d9236008e28f8015004600b41ff80cc805b008c28f8015000a001c519872f019a01ac3914023802a001402281fd0cfe00fc02c4015802a029c1d180050a460ddc01c8a33124e29a410c820109fa0b8c016814900be077c1a280bd1396026404a808500460f241ea84ad02b500e60448015140e001428f80b106260a44514828f0526012c02b852309fa00e41bb83a3124e130411e80b7017a272c271850705ae0d5205bc0b7099a134c1ae876b05161cec0d087648113147c00a8a0701620c4c0fe828504ce00e449380888163029c2918a54814f07f400a851f00720164546808981c6033c061407f812e0c8c1ae84cd125500e601c801504d601a44cd8203140e0b6c00280450a3e01fc37784ef14fe249c36d407f82ee010e11d82448073246c00ac52309fa147c01c8015000a0114066807f09fa010c0e78088808713bc104804280ff085435286ef01920d5a01cc005000e13f44d88a33002a033401c80b1018900e601c86ee8087073c06a401583fa00140228059002a00fe2e982db039e05c405c8a3e802b07f402c851f002a0014022867d0cc606c410780c10ce90056002800706e60eec148832f000a001c4d8891703fa00fc00a8041839e0ef200ac28504ce05cc00a807f048100fe053867c802b080c10680d70d561b5c335808d06c61112008c041008623e2003c007002e29ca003ca730022001c00a803f083d03564c48243075606f2060c17305e6091405cc53b010501de38086e10d2a173c3664053819209c2002c519000a104c05c8053018226bc0e3807703fa04aa05cc413000a147c37f85190182104c002811b1466104c0fe8053038e001405c87010dc21bcc34a80d50ce5046e0fe811a8183104c28f800500a603040e380b9089a1ac420181c7038619ca060c0650181046e08d808081ab28ac185808f008e0da429f8199015d030620980050a3e1bfc209800500a608040e380c100ee245c068ca890ce5030600284130a320dd453485d305b61ac402981c7017219cc18481750e021bcc34a86f9008e0e42040c7010d2a034437c407786ee0302029c51900a6104c002851f0dfd014e28f841301aa174c16d807709b2134c002812502de05143588201146a259c034805300e6015c0df80810e0104964b583470ba60aec09281fd0d6205d441b840306121bec33986f30116011c3b8412587460804171805f00c2052450e8123024a059420f4081827611fc2e080810df104ee22a86f882571c040e6867281ef2a9442381a90ff9035603b841309b2001406a81fd029a05140eb823d01ee216c418847d10b1035603b84130a3e134c00285d305761ac40ba81df01aa20dc088880710ea06a43da40d588061a540d5867280ef147c0028413027606d406a814d0a3e0014209813b036a03540a288510efa20bc23b807710a6059c3ca40d586ea0e8c358812b02a2057406a835106b606cc17641e3850e24220dac005082606d40fe86b102ea147c2e9813b03de0e8c0f1844d055e1d320f1c82f02a20bb20dac413000a1c04209800504021b8434a81490f5e088c16841ab86120bfc0da413b8826001428f83a30276266c1a580d701b20edc1a8835b035607f40d986b100a618cc3188673126e070c0318402835704ec20980050e022aac4cd884b0356073637081590d9906fe20180630c6224da0d5c66d042619a207bc0f70d2e1b3a08dc11b0e0104ee42584130276001438081fd0826001428f81bf0356113418481030d2a06d433941ab83fa1ac40d585b503e20bb20dfc8ed035506ce0f1899707c106ae34a82170d9904ee209813b028a080209dc13b082600140fe812b0d61) (ReplayFast.packedGroup 6 0x16402f813300de014c454406f8266068c02987d280bf07fc02c87ff0f4a069c19f400b88620f0c502800b057a0adc0bf81ff04ae01640fd85a5121a056c14583928017017c0ff80590026002c0ff806f07862422037c1fb122901ae0d0885480bf0ab443b81ff0016242c035404f809e017c46581a111b101ae12982ad10a20ab45248065834e1ed202fc04f034e0664468404f8fe61f940cd87ec804307fc0fd804c801707ec005802103fe279c12a8251120a0a62005c1ff00b2002c15680f4808f069c43f400b804207fc48a83cd09fe002c5204021855a011c027802104aa0a9a010c1ff00420162027c1ff00b2094407a4047809e011c0ff8251055a01643a78915078607fc163804c808f07fc02c82ad00ca017c0aa815312060014023406583fe0194035806f03321d6c026406f8eae0132035c1ff0e6a0132032c75d0eb2066439b405f861a0bd2027c1ff009e0c9c196804c809f07fc02c82ad009e056c12987e7036e223a027c25104aa0b0a023c2d5062a011c3e2404d9206015417e4047809a011c17082e90e25013617582f305f61c2a023c71b05e21c32022c04d1225006e0098866801b003400d4015863a064a006c00d008a0054311804f0bd2017c2ff8065008e07040e4809313fa090c48f83650af600b41c1863d12ba197450583b309ea19041f482df0c89019607480eb0406083c162865c80bf013c13c85e8809f073c02280150c46003402785ff13d6185452580430cb9013e00a8623008a039c075804f06f6185411580a3097a071200ac04500be17a434180150bfd017e02f82790bfd017e103806a808f01141ea80e5079203ac256864d02b6071c4a5401f80ca0162006c00d008a188c00f85ff008e1974016820f0486073c0e4805e808f03a407580c6803f195c117899b018a17a2006c007008a007c006806f0cae00542f4826b155a2a8c03480ed0cba0e3c30a401586ce073c0578615008e028c11a865d14e213bc104801480df17fc34182070bd201ae05a81c080bf07042f4405786c20d32027c0e901d607dc32e4047898a039c07582390146071200dc01b0c61011600286508037006c127825503fe03a40738045068605a2022c01b04a609540ff805901d203940758021825e1f7c0cc81368037076c022801b03f603940738121000a07fc02c83d501d200341e480eb02b61694211842712520ae415e87c50fbe061c0104045808a092c07280eb054d011630a81d30375006e00383d507a2007c006801b0792093412880a50c2a094407380eb00dd008630e82fb0c3d007602f8058802f22f4455813511b5003e10682be800f003c3298007060e015a007c045003a003c00b80070106013c010865f0c7e145c5294045803a003c00b80070106013c02b8045060218fc10f82d304fe0bdc299404584ba289c03f802106ce02541d885ab0a86001c04180450c6e02f43884045808a001c023806b0bf1011e010801d001e005c0038083009e0974043804704ca1dfa043c0070c7e020e02b825d079501fe0228007018201ac2fa4045804203043198367041e248423185db0a06114c16982d905b601a412c8188800f001c010c01d0bd5001e002865b00420304032800702ee18ca003c65304de0d8c1a685b30a7a0bec041865305f609bc1b18395010e114c03f8409000e09740228047052e18fa043c653000e097416982d9063201a416e8045084e0a5a003c0c10c66196c00e800f002e0de4027836f0042001c31c804705f21e040328318800f0074007801706f2013c00384a709a21354529878910ae18ec055832a800f0074007801706f2013c12e800709b6021c0e787ae810f02341928087109902365288854804303043198005048e030402c8021003a015c1d2831f04be030c2f286491462022c0e780db049223943098577011a12f42a1835d015a0de4023863a8187091c00e80c100b2008406685e70186192a066c01d0bd6031647185b30afa0fea061c39506c6073c4bf83b0818307ec02b83a505c6076402b401d803a01941e783c70182098418f8057074a030c2258393044e0df4534805903f607d429280228187015c00e8065074a0b8c02b81d90401019e440888503421ef2010c1750839007612e8a2907a60f1c25683d300ae0e9451280210322007400780670292077c0ad40c180ae0c0423482d2815f08140c382430ae615ec2b5895d015e0ec2001c1d70005010e016820f0485000e0018349008502fe1ca836a817b073c0458a0e81730d7c1ca83b10b56150c12d409d813a00fc06c40b7840e02d604981c9123902c62778a7e815f0e0c1c081e8815315cc2bd80b512ba22da03bc0770f5d029e1b880be806f0ed401b40998702100204ac397072a1c42044c6ed0db21cb40ac867a80f313bc25a807881031ff40cc87fe80ff16b41d84077834a1e92037c857109206bc40d406b87ae0e32029c1a505dd013613e810080871064271403f80e6015c037402d841e00b201cc15d02ce1262016c573044a23f44a1838307020e7a011c01310ed0016002839a802b12bc0de4011839e083c20b40078f721d2443c40058a320044003894f000e281c00880150a46008c28f800500d6249c03b40058a3e008c0038a0706ee004400a8523000a0e8c0258a3305260a3c01687010dea1b8437f86fb0df2014c34a402d80ae))) (q (ReplayFast.packedGroup 6 0x2de39b81a70eb902b600284230a49011e0978047026d002e129848f001502ae1188524815321d40d28806814f0b2c1478310813f266c101839506be259450a86e0813702cc0f880f4807720f443b8871103600ec3c4405b80c2016c0594093924e1b32047c81f01c500ee01d82e6811b1484005408b802621aa043c3f1057a042a026c04d01c9011602280e8805f045c017400980120382041c12501d102060fa810280f314a4487406780ce01e43eb819f0fb901e60ce833880db03dc4e287b680d30df4495403f86ba0c8c01f404386422032019c2fb05d6001434e80110ded00560bf8179002605540a880150222075c00c80b3030208b4016c0050a4a2a8200cc1f1003100560bc8013005a00cc0a780148067054402a815502f2001440f803301de137c0c0822d0a4900b608f810d022a00560bc801300a201fc24f81f100320a2c0a8809f06a60132008c02d002a0044064820700f201a4036801103c208fc03c802d0d0619ac36584a9095625ec0598015040e032c00680db062e020411e86dd0442010c16d818f01d604c2040c06d0022078411f8079005a1a0c33586cb095212ac0068317016600540438517015a04a40e386d3072e0b02036c02d002a004410380790dae252c0168079002a004436b8395125e1b7406f866b0192081c00681c7015a01a606e86da805b00444938683005900de0d3830e805b00440f0823f01660054064820701ba19f413b801f07b624ec33a401580221a0c002867b124e0202008c015124e004200ac07900da00b425c801500f200dc54e86d4806f0b244d38453040608b2016c01500ea01e436e820f005a271a00ac0790d9200442f986f100f20044069823f0166010c00a837d041e00b4122816f038e1b24375809b097a02fc47d86ef084616c454089d8802b010c0e386cb14521b2404d81d5014e007c494401180f2020c00880370dae005403481cf00860d9c01b80750e5215fc2628517153a1c9c38c89c114b101a633c8037802a01e405c866b002a00dc05c867f14ce131454e8453059219da01bc8e70b4e02e41ca835f00f2083c474833b1566114c335806903090056002872500ea001433d8081000a023c0e7825b01160d8c2a188e50aee05cc121872b041e024a008c0830022083c0468037002a024e0028a4b0e590046041808d006e00540088005002a19ea008c1cf048615cc47e89e900d20014525872d0022114c0b6408d802a020603c806d800a1b6201bc01500f2001436c8005002a19ec0e7823f000a00341d780370a4a02ac533403783ae215a00ac0370126080c0e7804306ce023400a80570e5d005601b81cf008601e40498203011a1b7425e836f001a02dc5138331002a0fdc0f9808101fe062c20a842c802b00dc0e780430126080c0468075144e01b439183a5002901b60e78075147e0ba403680a8816f0dbc0068a2706620fdc2548316811b08b41d3800d08da023201bc0370cfe0c741d380790cd6299c21b84c5001a02ac001403780f2083c021802d048a071c0b7836f0cd601d40b98037142e19f2052c10107e60362041c67101a6020c06286ee8107034c04180a5041e1bc2052c0930ce1020e11f80b304ee020a049c367011e073c4fd40838a2e01e400286c70cce020c05c86c480f3082c0e480fb00ea01e408480b70276024c4f5894b014a19ba041c00d09722544278808709e600141518083042203f4063812901b60a0414183110935024e05b810901f601d40e4820b13fa252c1b286eb0416024c48f8383048615ec4ae83b30dca282c17886e6827702dc08480fb00ea0724049820b123e0e0c1b586ee814b0dbc25c800d0a2e29841f784a9010e03a405241098392024c105891d01f601d4069c0050dd901e607d807503920014069807900861bb2069c0fb00ea072406940fb847e04240598991047e03ec0b8820b152e15cc08483b907060dac54880b309722a7438f410981f6082c0b88a970ae623f453a80690af625741dc8383005a0dac54883a10e461cbc182859d066a1c12046c36f011a0cc207dc00502761cac0b9823f02f61cb4084820b152e0ee42b9857507060e1c47e80fb0ae20aac53a871d0e2a01a4237829e827708fc0bd80050e5a042454140ad88ce02b206bc3f501ad04c62118498809b04c4026400982620022022c131008900560988014806f04c401b405983fe0162095c13103c504a61bf8058805f04c4017401982620062093c13110c904960988912804b04c401241218262064a08dc131121104260988956820704c421d40a5814a0162077c131147103b6098890281d7052c02c40e9829a0162073c14900b1039609f805881c7050c02c406180c20162070c13d00b1036e0be805881b304c422740d78262112a06ac03f0181033e35280cd800a2ab429240078e8e1602001c0070005031e003841a8187001c21040c1800e107a05ec007071502d600384ba815b001c09340ab800e254a052c0070b25028e00382a08143001c20c4095800e0282046c0070b15021e00384388107001c4a24081800e0a6a03bc00707b1014603b808103460142040c85503521ffa03fc07f0252020203fc7ad0f5e065c3d2407780ee1eda037c3f1151d017e166816a8017002c029c1fb0281002e502817f03fe002c4b481ff00b2017c3fd882f00a6068c3ee405f83fe) (q (ReplayFast.packedGroup 6 0x654001800d00de29ec13e80830e7e12743c54011800600345028042801f01d4001800f0666041c021400f801e07ec03a8127144e0c74001800d0eaa012a006c00d00e9003e0018075103e2a82006c003000e008a005c059000e000c0118a05114a094400540098006003400488a4801b0024003800301ce044c502801701ce2814089881f001a069c008800f009100460738a050226207c032800c801f039c5028113103e00340d38007000604d43ea400d800e000c45788e1026a2312005c007000620ac006880c8013075c00181170012002c4068007105625ec08e8075001b04cc41e400b8006045c55040098006045c021400781ca003400380090302002c001800d03da0554288800f03e200b2007c08f00110036059800b82fe00260058009000e02ca004c81f00160024059400b80a6002a004c1f10011002e0018055010207ec076891507860f3410e811b0032002c39f827a801724541e1811b00ce00dc09c8327065a0132003c00703e201b2003c1f103ea129403a8007001a000c21a83f501ae108c18d800e800f01d40f881f5094a04b4001802f001a028400584df020a001a007c317016a246403b400b822a01f2004c0031541001e001803a800b010c001c00304a60234001825302fe0164002805100fe03d43a7849f09fe0c8c0104005903e002c0048013001d000e0018007000a207c005800900262814007c02b05d9002e035800b0f6e0664423400b8336069c3d640078006039c0018117020a002c083881f000e00240088a05001d004600887b30f4e1dbc08c87b08023026400881a11032011c3c340118ef6204c08c8840801f21143da81a110e9001e40f81070016004c502830f011610bc40b887510c2001c0e8400581ce000e00280e5000a01d400a828b01d2000c00f801b099a136c0eb8229031a02141e684a3003a000c007800b047a142c008401d8dc60d741c988c3059e017a00dc005000601d400a800b0035004628b81830021006e02889d912f5005600d807e800b000c00a801b0006005400287410e8602cc0f8809b03e61e2c03d4015816601fc00a8050800b001400dc4d300d9001600d8133016607c426980048037000c3fd87ab034606a441784d3107500560f8809b121a021c02240118dfe00443524005905206a43d4400382f20604002852501660074116846b02be12e454e815509ea055c0068015003600940a38003056e0d3a00dc00f016613d41d3800b01161d443cc881701e20484284803d10c20ac41ef801b006603e200ec0b303d600740148015148a134c01b4029903e044400a804e803b02cc00284930155003e00784d3099a00a400e80b3045e0ea4006800b12ce09a451a8095013a0d441ac8031006a121c01c81f503e205842528407017a017201cc0b3045e003404e818100c601ea01ac1810932018c0b1807a80630d6426984cd0302002c0028491091600c40b4810f00c600d45098310806300340fa81f1025a0584252840700ee03cc1fe82730062048a00ec0e900520604007800d00160014030801d01ce007c06a809d01820c8c0b28039099a136c09180a70185003e4d7803f00821c0400780410ce6015c03481cc80af001437e86cd03961bea020c041007e00a4007800b00ae19fc002872d0dba016c0e5872880b7001439680a90de201d40488a3f043615ec384895d075a0faa02bc05b00ad01a6006822f0129016e002805b01121b6403a820d02e2060411788b880b70dec02d86d7046e234c364817100e9016e1bd800d06de016c101809480b7251c1f382e905ee1b4c36a82a50da1015e00680050cf619ac1068923126602c44a5857b070219c433c895d07660ba41788677014619d2020c00f135e0104068404b8566029201fc51700530014292800d00e2018c02d400f80520044002804b007e003c29280cf0d460d7c00880050d4601a402b400f809600fc28b892700221aa400880050d46003c343403f819a259401f404b800a012c2928aad0022012c06780050a4a1a843518a2900d2015c3cd8365072e1a64136869a80d300440e485f30d0d012e008851700961a843548069124e1a1a034c011000a1a8c0e4820d12460f9c2bd869b12ba282c43986988097266c1468aa30dae00fc0e4807503da004c0b881df10a2124c417403f84d6025c4cd83a906fa00340058005016603a401c807300d202ec52a84cd0622029c025803e8053001437e809f0d2a01e438080ad0de6024c4f680290df60bc450586f4815b1c0400286fd05ee00a40494079800a1bf404f84b90d2a249c36680ad0df61b2c51484d300f20a2403f40ad872a268437084f5153a227c37c409f924e0a3437d826b000a1bf43668aad0e0212d4039809f05d21be2054c367015d026643781a1108501ae41f806b0f5d011e08c8862801307c40044037806e011c468819d0fe5011e0d4819f0fc900de44d87c703422232015c03710e900a653e83830131002e26784d90052002c073815a8053133c014800b09b2056a005c4cf0056094c0fd828b0016002405b804c801700ac005817f04a601642678029008d00ae26c802b099e0142015c0e7015a136426584d7099e02cc0f881eb045a00ac054812b008d02a605680b3022a07ac116802b03e2136426782ed002602a205bc0b70ed21d840d1873c816f02dc0d281a90e71) (ReplayFast.packedGroup 2 0xb001e039c0078179000620340028007000600044154005800620f2000c011001e0014074800d0012000c3c48aa112f606b40dc881b10ee0f9401385510ab200042154011801a02cc00180e71149003e059800d802201d440f800f0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15336 : (runProg 6 (evenMask 217) (s15336,get4 s15336 0) p15336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h84 h87 h90 h94 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15336 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7300 u16 16) u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R u94 (R Z1567 u90 90) 94) u126 126),(R u49 Z2579 49),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z7423,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,(R u107 Z1818 107),(R Z2865 u64 64),(R (R Z5220 u62 62) u126 126)⟩,⟨Z982,Z2078,(R Z3234 u64 64),(R (R Z5788 u62 62) u126 126)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R u45 Z2300 45),Z3632,(R (R Z6773 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z7322 u16 16) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1605,(R u124 Z2671 124),Z4540⟩,⟨⟨(R u107 Z556 107),Z7568,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u109 Z1930 109),(R u113 Z2934 113),(R (R Z5301 u62 62) u126 126)⟩,⟨(R u84 Z1037 84),(R u109 (R u107 Z2140 107) 109),(R u124 Z3308 124),Z5849⟩,⟨(R u26 Z1317 26),(R u45 (R u43 Z2395 43) 45),Z3721,Z7159⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7346 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1647 u30 30) u64 64),Z2750,(R (R Z4642 u62 62) u126 126)⟩,⟨⟨(R Z616 u80 80),Z7669,(R Z616 u80 80),(R Z616 u80 80)⟩,Z2017,(R u107 Z3041 107),(R (R Z5508 u62 62) u126 126)⟩,⟨(R u70 Z1131 70),(R u43 Z2224 43),Z3433,(R (R Z6234 u16 16) u80 80)⟩,⟨Z1410,(R u49 Z2505 49),Z3826,(R Z7192 u74 74)⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z7379 u16 16) u80 80),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,(R u113 (R u65 Z1723 65) 113),Z2819,Z4927⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7851 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u8 Z2053 8),(R u124 Z3101 124),(R (R Z5715 u62 62) u126 126)⟩,⟨(R u87 Z1186 87),(R u43 Z2244 43),Z3564,Z6344⟩,⟨Z1466,(R u49 Z2527 49),Z4056,(R Z7240 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7304 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1576,Z2628,(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R u26 Z473 26),Z7436,(R u26 Z473 26),(R u26 Z473 26)⟩,Z1853,Z2870,Z5257⟩,⟨(R u84 Z1020 84),Z2086,Z3239,(R (R Z5816 u62 62) u126 126)⟩,⟨Z1280,(R u45 Z2311 45),Z3672,(R (R (R Z6778 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7330 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u87 Z1609 87),(R u49 Z2682 49),Z4568⟩,⟨⟨Z565,Z7595,Z565,Z565⟩,(R Z1966 u6 6),(R u124 Z2975 124),(R (R Z5312 u62 62) u126 126)⟩,⟨(R u84 Z1041 84),Z2177,Z3318,(R (R Z5862 u62 62) u126 126)⟩,⟨(R u26 Z1327 26),(R u109 (R u107 Z2421 107) 109),Z3759,(R (R (R Z7175 u16 16) u74 74) u80 80)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z165 u20 20),(R Z165 u20 20)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z2781 u126 126),Z4676⟩,⟨⟨(R u45 Z634 45),Z7691,(R u45 Z634 45),(R u45 Z634 45)⟩,Z2022,(R u124 Z3079 124),(R (R Z5661 u62 62) u126 126)⟩,⟨(R u94 (R u70 Z1138 70) 94),(R u107 Z2229 107),Z3463,(R (R Z6246 u16 16) u80 80)⟩,⟨(R u26 Z1414 26),(R u113 Z2510 113),Z3861,(R Z7200 u74 74)⟩⟩,⟨⟨⟨Z300,(R (R Z7385 u16 16) u80 80),Z300,Z300⟩,Z1755,(R u87 Z2823 87),Z4992⟩,⟨(R u113 (R u65 Z875 65) 113),(R u8 Z2058 8),Z3105,(R (R Z5736 u62 62) u126 126)⟩,⟨(R u87 Z1196 87),(R u43 Z2251 43),Z3579,Z6564⟩,⟨(R Z1489 u30 30),(R u113 Z2549 113),(R (R Z4114 u62 62) u126 126),(R (R Z7247 u64 64) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7308 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1584,(R (R Z2653 u20 20) u60 60),Z4480⟩,⟨⟨(R u43 Z522 43),(R Z7443 u64 64),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1876,Z2880,Z5267⟩,⟨(R u84 Z1026 84),(R Z2097 u72 72),Z3261,(R (R Z5826 u62 62) u126 126)⟩,⟨(R Z1304 u90 90),(R u109 Z2325 109),Z3680,(R (R Z7055 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7335 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u87 Z1613 87),(R u113 Z2712 113),(R (R Z4582 u62 62) u126 126)⟩,⟨⟨(R Z588 u16 16),Z7633,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u70 Z1973 70),(R u43 Z3011 43),(R (R Z5471 u62 62) u126 126)⟩,⟨Z1095,(R (R Z2204 u74 74) u110 110),Z3327,(R (R Z6105 u16 16) u80 80)⟩,⟨Z1363,(R (R Z2458 u16 16) u64 64),Z3763,(R (R (R Z7181 u16 16) u74 74) u80 80)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z7358 u16 16) u80 80),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u94 Z1662 94),(R Z2786 u126 126),(R (R Z4702 u62 62) u126 126)⟩,⟨⟨(R Z748 u16 16),Z7728,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2038,(R u124 Z3090 124),(R (R Z5678 u62 62) u126 126)⟩,⟨(R u87 Z1176 87),(R u107 Z2234 107),Z3488,(R (R Z6278 u16 16) u80 80)⟩,⟨Z1445,(R u113 Z2517 113),Z3880,(R Z7223 u74 74)⟩⟩,⟨⟨⟨(R u87 Z343 87),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1774,Z2834,(R (R Z5010 u62 62) u126 126)⟩,⟨(R Z906 u20 20),(R u8 Z2064 8),(R u109 Z3143 109),(R (R Z5752 u62 62) u126 126)⟩,⟨(R u8 Z1215 8),(R u107 Z2272 107),Z3613,(R Z6752 u74 74)⟩,⟨(R u94 Z1497 94),(R u113 Z2553 113),Z4206,(R (R Z7256 u64 64) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7318 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1601,(R u124 (R u84 Z2663 84) 124),Z4512⟩,⟨⟨(R u107 Z547 107),(R Z7452 u64 64),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1887,Z2889,(R (R Z5283 u62 62) u126 126)⟩,⟨(R u84 Z1030 84),(R Z2101 u72 72),(R u124 Z3296 124),(R (R Z5841 u62 62) u126 126)⟩,⟨(R u26 Z1310 26),(R u45 Z2334 45),Z3707,(R (R Z7064 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7340 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1617,(R u113 Z2719 113),Z4600⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z7644,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,(R u70 Z1982 70),(R u124 (R u107 Z3031 107) 124),(R (R Z5497 u62 62) u126 126)⟩,⟨Z1108,(R u43 Z2214 43),Z3395,(R Z6196 u74 74)⟩,⟨Z1388,(R Z2482 u110 110),Z3793,(R (R (R (R Z7187 u16 16) u64 64) u74 74) u80 80)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7372 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1678,Z2815,(R (R Z4715 u62 62) u126 126)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z7764,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2048,(R u124 Z3096 124),(R (R Z5700 u62 62) u126 126)⟩,⟨(R u87 Z1180 87),(R u107 Z2239 107),Z3517,Z6308⟩,⟨(R u124 Z1449 124),(R u113 Z2521 113),Z3884,(R Z7228 u74 74)⟩⟩,⟨⟨⟨(R u8 Z360 8),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u8 Z360 8),(R u8 Z360 8)⟩,Z1781,Z2847,(R (R Z5045 u62 62) u126 126)⟩,⟨(R (R Z959 u20 20) u23 23),(R u8 Z2068 8),(R u109 Z3151 109),(R (R Z5772 u62 62) u126 126)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R u124 (R u107 Z2276 107) 124),Z3617,(R (R Z6767 u16 16) u80 80)⟩,⟨(R u94 Z1547 94),(R u113 Z2557 113),Z4232,(R (R Z7294 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7301 u16 16) u80 80),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1572,(R u49 Z2588 49),Z4252⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z7424,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,(R u107 Z1827 107),(R Z2866 u64 64),Z5247⟩,⟨(R u84 Z1016 84),Z2080,(R Z3235 u64 64),(R (R Z5794 u62 62) u126 126)⟩,⟨(R u87 Z1236 87),(R u45 Z2301 45),Z3633,(R (R Z6775 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7325 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u87 Z1606 87),(R u124 (R u84 Z2672 84) 124),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨(R u107 Z557 107),Z7576,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1939,(R u113 Z2937 113),(R (R Z5305 u62 62) u126 126)⟩,⟨(R u84 Z1038 84),(R u109 (R u107 Z2141 107) 109),(R u124 Z3309 124),(R (R Z5852 u62 62) u126 126)⟩,⟨(R u26 Z1321 26),(R u109 (R u107 Z2409 107) 109),Z3735,Z7160⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7348 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2763,(R (R Z4644 u62 62) u126 126)⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z7683,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z2018,(R u107 Z3042 107),Z5653⟩,⟨(R u70 Z1133 70),(R u43 Z2225 43),Z3434,(R (R Z6236 u16 16) u80 80)⟩,⟨Z1411,(R u113 Z2507 113),Z3829,(R Z7194 u74 74)⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z7381 u16 16) u80 80),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,Z1731,(R u87 Z2820 87),(R (R Z4935 u62 62) u126 126)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2054,(R u124 Z3102 124),Z5716⟩,⟨(R u87 Z1190 87),(R u43 Z2246 43),Z3572,(R Z6348 u64 64)⟩,⟨Z1477,(R u49 Z2528 49),Z4080,(R Z7242 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7305 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1578,(R (R Z2650 u20 20) u60 60),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨(R u26 Z475 26),Z7438,(R u26 Z475 26),(R u26 Z475 26)⟩,Z1856,Z2874,Z5258⟩,⟨(R u84 Z1021 84),Z2087,Z3246,Z5818⟩,⟨Z1293,(R u45 Z2312 45),Z3675,(R Z6873 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1610,(R u49 Z2688 49),Z4572⟩,⟨⟨Z579,(R Z7596 u64 64),Z579,Z579⟩,(R Z1967 u6 6),(R u124 Z2986 124),Z5450⟩,⟨(R Z1065 u23 23),Z2178,Z3323,(R (R Z5864 u62 62) u126 126)⟩,⟨(R (R u26 Z1329 26) u30 30),Z2435,Z3760,(R (R (R Z7176 u16 16) u74 74) u80 80)⟩⟩,⟨⟨⟨Z182,(R (R Z7354 u16 16) u80 80),Z182,Z182⟩,(R u94 Z1652 94),(R Z2782 u126 126),Z4680⟩,⟨⟨Z724,Z7693,Z724,Z724⟩,Z2029,(R u124 Z3083 124),Z5662⟩,⟨(R u70 Z1140 70),(R u107 Z2230 107),Z3464,(R (R Z6248 u16 16) u80 80)⟩,⟨(R u26 Z1416 26),(R u113 Z2513 113),Z3866,(R (R Z7201 u64 64) u74 74)⟩⟩,⟨⟨⟨(R u8 Z304 8),(R (R Z7388 u16 16) u80 80),(R u8 Z304 8),(R u8 Z304 8)⟩,Z1756,(R u87 Z2828 87),(R (R Z5000 u62 62) u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u8 Z2059 8),(R u45 Z3117 45),(R (R Z5741 u62 62) u126 126)⟩,⟨(R u87 Z1198 87),(R u107 Z2269 107),Z3589,Z6622⟩,⟨(R u94 Z1493 94),(R u113 Z2550 113),(R (R Z4116 u62 62) u126 126),(R Z7251 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7309 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1585,(R (R Z2654 u20 20) u60 60),Z4496⟩,⟨⟨(R u43 Z531 43),Z7447,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1882,Z2881,Z5273⟩,⟨(R u84 Z1027 84),(R Z2098 u72 72),Z3262,Z5828⟩,⟨(R Z1305 u90 90),(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3683,(R (R Z7057 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z7336 u16 16) u80 80),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1614,(R u113 Z2713 113),(R (R Z4584 u62 62) u126 126)⟩,⟨⟨(R Z590 u16 16),Z7639,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1975,(R u43 Z3016 43),(R (R Z5479 u62 62) u126 126)⟩,⟨Z1096,(R Z2205 u74 74),Z3328,(R (R Z6108 u16 16) u80 80)⟩,⟨Z1381,(R (R Z2459 u16 16) u64 64),Z3764,(R (R (R Z7183 u16 16) u74 74) u80 80)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z7359 u16 16) u80 80),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R u94 Z1664 94),Z2787,(R (R Z4704 u62 62) u126 126)⟩,⟨⟨(R Z749 u16 16),(R Z7729 u64 64),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2043,(R u124 Z3091 124),(R (R Z5685 u62 62) u126 126)⟩,⟨(R u87 Z1177 87),(R u107 Z2236 107),Z3498,(R (R Z6280 u16 16) u80 80)⟩,⟨(R u124 Z1446 124),(R u113 Z2518 113),Z3881,(R Z7225 u74 74)⟩⟩,⟨⟨⟨(R u87 Z346 87),(R (R Z7392 u16 16) u80 80),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1776,Z2840,(R (R Z5019 u62 62) u126 126)⟩,⟨(R u84 Z925 84),(R u8 Z2065 8),(R u109 Z3145 109),(R (R Z5759 u62 62) u126 126)⟩,⟨Z1216,(R u107 Z2273 107),Z3614,(R (R Z6764 u16 16) u80 80)⟩,⟨(R u94 Z1499 94),(R u113 Z2554 113),Z4208,(R Z7288 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1602,(R u124 Z2665 124),Z4520⟩,⟨⟨(R u107 Z548 107),Z7484,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1889,Z2891,(R (R Z5290 u62 62) u126 126)⟩,⟨(R u84 Z1031 84),(R u45 (R u43 Z2103 43) 45),(R u124 Z3297 124),Z5843⟩,⟨(R u26 Z1311 26),(R u45 (R u43 Z2383 43) 45),Z3708,(R (R Z7065 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7341 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u87 Z1618 87),(R u113 Z2725 113),Z4604⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z7648,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,(R u70 Z1985 70),(R u124 (R u107 Z3033 107) 124),(R (R Z5501 u62 62) u126 126)⟩,⟨(R (R Z1121 u6 6) u30 30),(R u43 Z2221 43),Z3397,(R Z6202 u74 74)⟩,⟨Z1407,(R (R Z2483 u80 80) u110 110),Z3794,(R Z7189 u74 74)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7373 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u49 (R u1 Z1688 1) 49),Z2816,(R (R Z4716 u62 62) u126 126)⟩,⟨⟨(R Z776 u77 77),(R Z7765 u64 64),(R Z776 u77 77),(R Z776 u77 77)⟩,Z2049,(R u124 Z3097 124),(R (R Z5703 u62 62) u126 126)⟩,⟨(R u87 Z1181 87),(R u107 Z2240 107),Z3519,Z6310⟩,⟨(R u124 (R u84 Z1457 84) 124),(R u49 Z2523 49),Z3885,(R Z7234 u74 74)⟩⟩,⟨⟨⟨(R u8 Z363 8),Z7412,(R u8 Z363 8),(R u8 Z363 8)⟩,Z1784,Z2852,(R (R Z5049 u62 62) u126 126)⟩,⟨(R u87 (R u84 Z967 84) 87),(R u8 Z2069 8),(R Z3153 u126 126),(R (R Z5777 u62 62) u126 126)⟩,⟨(R u87 Z1229 87),(R u107 Z2277 107),Z3618,(R (R Z6768 u16 16) u80 80)⟩,⟨(R u94 (R u78 Z1548 78) 94),(R u113 Z2558 113),Z4236,(R (R Z7295 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7302 u16 16) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1573,(R u113 Z2602 113),Z4344⟩,⟨⟨(R u65 Z446 65),Z7432,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1837,Z2867,Z5248⟩,⟨(R u84 Z1017 84),Z2081,(R Z3236 u64 64),Z5795⟩,⟨Z1254,(R u45 Z2309 45),Z3639,(R (R Z6776 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7327 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u87 Z1607 87),(R u84 Z2673 84),(R (R Z4548 u62 62) u126 126)⟩,⟨⟨(R u107 Z558 107),Z7584,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1943,Z2942,(R (R Z5308 u62 62) u126 126)⟩,⟨(R u84 Z1039 84),Z2175,(R Z3314 u126 126),(R (R Z5855 u62 62) u126 126)⟩,⟨(R u26 Z1322 26),(R u109 (R u107 Z2419 107) 109),Z3756,(R (R (R Z7173 u16 16) u74 74) u80 80)⟩⟩,⟨⟨⟨Z141,(R (R Z7349 u16 16) u80 80),Z141,Z141⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2772,(R (R Z4666 u62 62) u126 126)⟩,⟨⟨(R u45 Z631 45),(R Z7687 u64 64),(R u45 Z631 45),(R u45 Z631 45)⟩,Z2020,(R u107 Z3044 107),Z5657⟩,⟨(R u94 (R u70 Z1135 70) 94),(R u107 Z2226 107),Z3460,(R (R Z6242 u16 16) u80 80)⟩,⟨Z1412,(R u113 Z2508 113),Z3830,(R Z7196 u74 74)⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,Z1742,Z2821,(R (R Z4964 u62 62) u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u8 Z2056 8),(R u124 Z3103 124),(R (R Z5723 u62 62) u126 126)⟩,⟨(R u87 Z1191 87),(R u43 Z2247 43),Z3574,Z6502⟩,⟨(R Z1487 u30 30),(R u49 Z2529 49),Z4104,(R Z7244 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1579,(R Z2651 u20 20),Z4368⟩,⟨⟨Z512,Z7440,Z512,Z512⟩,Z1863,Z2876,Z5264⟩,⟨(R u84 Z1022 84),Z2089,Z3258,Z5819⟩,⟨(R Z1301 u90 90),(R u109 Z2319 109),Z3677,(R (R Z7053 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z7332 u16 16) u80 80),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1611,(R u49 Z2694 49),Z4574⟩,⟨⟨(R Z586 u16 16),Z7628,(R Z586 u16 16),(R Z586 u16 16)⟩,(R Z1969 u6 6),(R (R Z2997 u90 90) u126 126),(R (R Z5452 u62 62) u126 126)⟩,⟨(R u87 Z1083 87),(R Z2202 u110 110),Z3324,(R (R Z5868 u62 62) u126 126)⟩,⟨Z1360,(R Z2456 u64 64),Z3761,(R (R (R Z7177 u16 16) u74 74) u80 80)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z7355 u16 16) u80 80),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u94 Z1653 94),(R Z2784 u126 126),(R (R Z4686 u62 62) u126 126)⟩,⟨⟨(R Z746 u16 16),Z7695,(R Z746 u16 16),(R Z746 u16 16)⟩,Z2034,(R u124 Z3085 124),(R (R Z5670 u62 62) u126 126)⟩,⟨(R u94 (R u70 Z1141 70) 94),(R u107 Z2232 107),Z3465,(R (R Z6254 u16 16) u80 80)⟩,⟨Z1419,(R u113 Z2515 113),Z3868,(R Z7215 u74 74)⟩⟩,⟨⟨⟨(R u8 Z309 8),(R (R Z7389 u16 16) u80 80),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1768,(R u87 Z2831 87),Z5002⟩,⟨Z883,Z2060,(R u45 Z3119 45),(R (R Z5745 u62 62) u126 126)⟩,⟨(R u87 Z1199 87),(R u107 Z2270 107),Z3591,(R (R Z6732 u16 16) u80 80)⟩,⟨(R u94 Z1494 94),(R u113 Z2551 113),Z4120,(R Z7253 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7310 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1588,(R u124 Z2659 124),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨(R u107 Z542 107),Z7449,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1884,Z2886,(R (R Z5275 u62 62) u126 126)⟩,⟨(R u84 Z1028 84),(R Z2099 u72 72),Z3263,(R (R Z5830 u62 62) u126 126)⟩,⟨Z1306,(R u45 Z2330 45),Z3684,(R (R Z7058 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z7338 u16 16) u80 80),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u87 Z1615 87),(R u113 Z2714 113),Z4588⟩,⟨⟨(R Z591 u16 16),Z7641,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u70 Z1976 70),(R u43 Z3018 43),(R (R Z5486 u62 62) u126 126)⟩,⟨Z1099,(R u43 Z2212 43),Z3357,(R Z6174 u74 74)⟩,⟨Z1382,(R (R Z2460 u16 16) u64 64),Z3767,(R (R (R Z7184 u16 16) u74 74) u80 80)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z7360 u16 16) u80 80),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R u94 Z1666 94),Z2795,(R (R Z4713 u62 62) u126 126)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z7732 u64 64),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2046,(R u124 Z3094 124),(R (R Z5691 u62 62) u126 126)⟩,⟨(R u87 Z1178 87),(R u107 Z2237 107),Z3500,(R (R (R Z6292 u16 16) u64 64) u80 80)⟩,⟨(R u84 Z1447 84),(R u113 Z2519 113),Z3882,(R (R Z7226 u64 64) u74 74)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R Z7393 u16 16) u80 80),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1779,Z2841,(R (R Z5034 u62 62) u126 126)⟩,⟨(R Z934 u90 90),Z2066,(R u109 Z3147 109),(R (R Z5766 u62 62) u126 126)⟩,⟨(R u8 Z1217 8),(R u124 (R u107 Z2274 107) 124),Z3615,(R (R Z6765 u16 16) u80 80)⟩,⟨(R u94 Z1501 94),(R u113 Z2555 113),Z4216,(R (R Z7292 u64 64) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7320 u16 16) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u87 Z1603 87),(R u124 Z2668 124),Z4534⟩,⟨⟨(R u107 Z551 107),(R Z7488 u64 64),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u45 Z1892 45),(R u113 Z2924 113),Z5293⟩,⟨(R u84 Z1032 84),(R u109 (R u107 Z2129 107) 109),Z3299,(R (R Z5845 u62 62) u126 126)⟩,⟨(R u26 Z1315 26),(R u45 (R u43 Z2393 43) 45),Z3712,(R (R (R Z7067 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1621,(R u113 Z2726 113),(R (R Z4614 u62 62) u126 126)⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R Z7651 u64 64),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,(R u70 Z1988 70),(R u124 (R u107 Z3035 107) 124),(R (R Z5504 u62 62) u126 126)⟩,⟨(R u94 Z1126 94),(R u43 Z2222 43),Z3399,(R Z6228 u74 74)⟩,⟨Z1408,(R (R Z2484 u80 80) u110 110),Z3799,(R Z7190 u74 74)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7374 u16 16) u80 80),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u87 Z2817 87),(R (R Z4730 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7768 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2050,(R u124 Z3099 124),(R (R Z5707 u62 62) u126 126)⟩,⟨(R u87 Z1182 87),(R u107 Z2241 107),Z3528,Z6312⟩,⟨(R u124 Z1458 124),(R u49 Z2524 49),Z3886,(R Z7236 u74 74)⟩⟩,⟨⟨⟨(R u8 Z372 8),Z7413,(R u8 Z372 8),(R u8 Z372 8)⟩,(R u43 Z1789 43),Z2853,(R (R Z5052 u62 62) u126 126)⟩,⟨(R u87 (R u84 Z969 84) 87),Z2076,Z3211,(R (R Z5781 u62 62) u126 126)⟩,⟨(R u87 Z1231 87),(R u124 (R u107 Z2278 107) 124),Z3619,(R (R Z6769 u16 16) u80 80)⟩,⟨(R u94 (R u78 Z1553 78) 94),Z2574,Z4240,(R (R Z7296 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7303 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1575,Z2626,Z4356⟩,⟨⟨Z463,Z7434,Z463,Z463⟩,Z1849,Z2868,(R (R Z5256 u62 62) u126 126)⟩,⟨(R u84 Z1018 84),Z2083,Z3237,(R (R Z5800 u62 62) u126 126)⟩,⟨(R u26 Z1255 26),(R u45 Z2310 45),Z3652,(R (R Z6777 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7328 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1608,(R u124 (R u84 Z2674 84) 124),Z4552⟩,⟨⟨Z559,Z7593,Z559,Z559⟩,Z1964,Z2946,Z5309⟩,⟨(R u84 Z1040 84),Z2176,Z3317,(R (R Z5858 u62 62) u126 126)⟩,⟨(R u26 Z1323 26),(R u109 (R u107 Z2420 107) 109),Z3758,(R (R (R Z7174 u16 16) u74 74) u80 80)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z7351 u16 16) u80 80),(R u8 Z159 8),(R u8 Z159 8)⟩,(R (R Z1650 u16 16) u64 64),Z2776,(R (R Z4668 u62 62) u126 126)⟩,⟨⟨(R u45 Z633 45),Z7689,(R u45 Z633 45),(R u45 Z633 45)⟩,Z2021,(R u107 Z3045 107),Z5658⟩,⟨(R u94 Z1136 94),(R u107 Z2228 107),Z3462,(R (R Z6244 u16 16) u80 80)⟩,⟨Z1413,(R u113 Z2509 113),Z3831,(R Z7198 u74 74)⟩⟩,⟨⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z7384 u16 16) u80 80),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,Z1754,(R u87 Z2822 87),Z4991⟩,⟨(R u113 (R u65 Z872 65) 113),Z2057,(R u124 Z3104 124),(R (R Z5730 u62 62) u126 126)⟩,⟨(R u87 Z1194 87),(R u43 Z2249 43),Z3575,(R Z6532 u64 64)⟩,⟨(R Z1488 u30 30),(R u49 Z2530 49),Z4108,(R Z7246 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7307 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1582,(R (R Z2652 u20 20) u60 60),Z4476⟩,⟨⟨(R u43 Z519 43),Z7442,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1870,Z2877,(R (R Z5266 u62 62) u126 126)⟩,⟨(R u84 Z1023 84),Z2092,Z3260,(R (R Z5821 u62 62) u126 126)⟩,⟨(R Z1302 u90 90),(R u109 Z2322 109),Z3679,(R (R Z7054 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7333 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u87 Z1612 87),(R u113 Z2708 113),Z4576⟩,⟨⟨(R Z587 u16 16),(R Z7632 u64 64),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1972,Z2999,(R (R Z5462 u62 62) u126 126)⟩,⟨Z1093,(R (R Z2203 u74 74) u110 110),Z3325,(R (R Z5871 u62 62) u126 126)⟩,⟨Z1362,(R Z2457 u16 16),Z3762,(R (R (R Z7178 u16 16) u74 74) u80 80)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7357 u16 16) u80 80),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u94 Z1655 94),(R Z2785 u126 126),(R (R Z4688 u62 62) u126 126)⟩,⟨⟨(R Z747 u16 16),(R Z7696 u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2035,(R u124 Z3089 124),Z5671⟩,⟨(R u87 Z1175 87),(R u107 Z2233 107),Z3467,(R (R Z6264 u16 16) u80 80)⟩,⟨(R u26 Z1425 26),(R u113 Z2516 113),Z3875,(R Z7217 u74 74)⟩⟩,⟨⟨⟨(R u87 Z340 87),(R (R Z7390 u16 16) u80 80),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1769,(R u87 Z2833 87),Z5006⟩,⟨(R u26 Z901 26),Z2063,(R u45 Z3121 45),(R (R Z5748 u62 62) u126 126)⟩,⟨Z1201,(R u124 (R u107 Z2271 107) 124),Z3595,(R (R (R Z6748 u16 16) u74 74) u80 80)⟩,⟨(R u94 Z1496 94),(R u113 Z2552 113),Z4196,(R Z7255 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7316 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1591,(R u124 Z2662 124),(R (R Z4508 u62 62) u126 126)⟩,⟨⟨(R u107 Z545 107),Z7451,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1886,Z2888,Z5276⟩,⟨(R u84 Z1029 84),(R Z2100 u72 72),(R u124 Z3295 124),(R (R Z5837 u62 62) u126 126)⟩,⟨(R u26 Z1309 26),(R u45 Z2331 45),Z3688,(R (R Z7062 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7339 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u87 Z1616 87),(R u113 Z2718 113),Z4592⟩,⟨⟨Z599,(R Z7642 u64 64),Z599,Z599⟩,(R u70 Z1979 70),(R u124 (R u107 Z3028 107) 124),(R (R Z5492 u62 62) u126 126)⟩,⟨Z1102,(R u43 Z2213 43),Z3392,(R Z6176 u74 74)⟩,⟨Z1383,Z2478,Z3774,(R (R (R Z7186 u16 16) u74 74) u80 80)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,(R Z1676 u80 80),Z2804,(R (R Z4714 u62 62) u126 126)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z7759,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z2047,(R u124 Z3095 124),(R (R Z5696 u62 62) u126 126)⟩,⟨(R u87 Z1179 87),(R u107 Z2238 107),Z3506,Z6306⟩,⟨(R u124 (R u84 Z1448 84) 124),(R u113 Z2520 113),Z3883,(R Z7227 u74 74)⟩⟩,⟨⟨⟨(R u8 Z359 8),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1780,Z2844,(R (R Z5040 u62 62) u126 126)⟩,⟨(R (R Z957 u20 20) u23 23),(R u8 Z2067 8),(R u109 Z3150 109),Z5769⟩,⟨(R u8 Z1221 8),(R u107 Z2275 107),Z3616,(R (R Z6766 u16 16) u80 80)⟩,⟨(R Z1518 u77 77),(R u113 Z2556 113),Z4220,(R (R Z7293 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7321 u16 16) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1604,(R u124 (R u84 Z2669 84) 124),Z4538⟩,⟨⟨(R u107 Z554 107),Z7567,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u109 Z1918 109),(R u113 Z2928 113),(R (R Z5296 u62 62) u126 126)⟩,⟨(R u84 Z1033 84),(R u109 (R u107 Z2139 107) 109),(R u124 Z3307 124),(R (R Z5848 u62 62) u126 126)⟩,⟨(R u26 Z1316 26),(R u45 (R u43 Z2394 43) 45),Z3716,Z7112⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7343 u16 16) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1625,Z2734,(R (R Z4616 u62 62) u126 126)⟩,⟨⟨(R Z615 u74 74),Z7662,(R Z615 u74 74),(R Z615 u74 74)⟩,(R Z1990 u110 110),(R u107 Z3037 107),Z5505⟩,⟨(R u94 (R u70 Z1129 70) 94),(R u43 Z2223 43),Z3432,(R (R Z6232 u64 64) u74 74)⟩,⟨Z1409,(R u49 Z2490 49),Z3800,(R Z7191 u74 74)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,(R u113 (R u65 Z1720 65) 113),Z2818,(R (R Z4732 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7841 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2051,(R u124 Z3100 124),Z5713⟩,⟨(R u87 Z1184 87),(R u43 Z2243 43),Z3559,Z6342⟩,⟨(R u124 (R u84 Z1459 84) 124),(R u49 Z2525 49),(R (R Z3966 u62 62) u126 126),(R Z7238 u74 74)⟩⟩,⟨⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z7421,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,(R u107 Z1815 107),(R Z2864 u64 64),(R (R Z5056 u62 62) u126 126)⟩,⟨(R u87 Z980 87),Z2077,(R Z3232 u64 64),(R (R Z5784 u62 62) u126 126)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R u45 Z2299 45),Z3620,(R (R Z6772 u16 16) u80 80)⟩,⟨(R u94 (R u78 Z1559 78) 94),(R u49 Z2576 49),(R (R Z4246 u62 62) u126 126),(R (R Z7297 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15336 ok15336)
