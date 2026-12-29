import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30519 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207143) (lf 3589) (lf 3589)) (node (lf 19528687036428) (lf 12527362665496) (lf 19528687036428) (lf 19528687036428)) (node (lf 17205419664554) (lf 26875039808) (lf 17205419664554) (lf 17205419664554)) (node (lf 48671) (lf 23664304176) (lf 48671) (lf 48671))) (node (node (lf 4757210232804084740) (lf 209233) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 15828072088710) (lf 26862452764) (lf 15828072088710) (lf 15828072088710)) (node (lf 60661447) (lf 55385102) (lf 60661447) (lf 60661447)) (node (lf 62771943) (lf 13492660766768) (lf 62771943) (lf 62771943))) (node (node (lf 73231) (lf 26212364312) (lf 73231) (lf 73231)) (node (lf 10562739784406028) (lf 12529507523624) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 6020685853485730830) (lf 62504558) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 62511280)) (node (node (lf 11416119827) (lf 10877021469712) (lf 11416119827) (lf 11416119827)) (node (lf 24609384083) (lf 27669332014) (lf 24609384083) (lf 24609384083)) (node (lf 114375) (lf 42014732) (lf 114375) (lf 114375)) (lf 62049))) (node (node (node (lf 99979) (lf 207153) (lf 99979) (lf 99979)) (node (lf 7824008685366414) (lf 14588961663000) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8471211567) (lf 34124394560) (lf 8471211567) (lf 8471211567)) (node (lf 51747) (lf 6203878945082404) (lf 51747) (lf 51747))) (node (node (lf 27022144137) (lf 221531) (lf 27022144137) (lf 27022144137)) (node (lf 44388005) (lf 27680349212) (lf 44388005) (lf 44388005)) (node (lf 31325523593) (lf 29976772656) (lf 31325523593) (lf 31325523593)) (node (lf 61197001) (lf 61921360) (lf 61197001) (lf 61197001))) (node (node (lf 27824823947) (lf 42762286) (lf 27824823947) (lf 27824823947)) (node (lf 16241464264844) (lf 14591099699240) (lf 16241464264844) (lf 16241464264844)) (node (lf 13040392777) (lf 6905913366551560) (lf 13040392777) (lf 13040392777)) (lf 30714421)) (node (node (lf 14592728181394) (lf 14175560031248) (lf 14592728181394) (lf 14592728181394)) (node (lf 15717393941) (lf 12531135441972) (lf 15717393941) (lf 15717393941)) (node (lf 31765017) (lf 15961736388620) (lf 31765017) (lf 31765017)) (lf 200969))) (node (node (node (lf 39129733) (lf 219451) (lf 39129733) (lf 39129733)) (node (lf 87715) (lf 14041341775900) (lf 87715) (lf 87715)) (node (lf 17480431529118) (lf 15421648453716) (lf 17480431529118) (lf 17480431529118)) (node (lf 120515) (lf 8176265381054500) (lf 120515) (lf 120515))) (node (node (lf 53287563) (lf 209261) (lf 53287563) (lf 53287563)) (node (lf 61170345) (lf 12803044301854) (lf 61170345) (lf 61170345)) (node (lf 61710027) (lf 16383598451748) (lf 61710027) (lf 61710027)) (lf 8812479994762410)) (node (node (lf 10876099081) (lf 28496930880) (lf 10876099081) (lf 10876099081)) (node (lf 14910510607) (lf 23116930092) (lf 14910510607) (lf 14910510607)) (node (lf 6128138514200037396) (lf 8174200038640648) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 64868023)) (node (node (lf 48053911) (lf 7191375148781584) (lf 48053911) (lf 48053911)) (node (lf 10915272581735462) (lf 12806267106358) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 114397) (lf 25538624526) (lf 114397) (lf 114397)) (lf 218385))) (node (node (node (lf 39654023) (lf 213321) (lf 39654023) (lf 39654023)) (node (lf 8033879178167428) (lf 30089960476) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 27567426181) (lf 16247762769928) (lf 27567426181) (lf 27567426181)) (node (lf 62247653) (lf 23935345706) (lf 62247653) (lf 62247653))) (node (node (lf 4829408839209325572) (lf 212349) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 12804953031818) (lf 14039999610910) (lf 12804953031818) (lf 12804953031818)) (node (lf 31863445133) (lf 58548272) (lf 31863445133) (lf 31863445133)) (lf 12886153763527726)) (node (node (lf 23798817421) (lf 30115950688) (lf 23798817421) (lf 23798817421)) (node (lf 10699422554935312) (lf 14179329154092) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 42567) (lf 32784836616) (lf 42567) (lf 42567)) (lf 130687)) (node (node (lf 56967833) (lf 20432566296) (lf 56967833) (lf 56967833)) (node (lf 48059033) (lf 14043757707322) (lf 48059033) (lf 48059033)) (node (lf 25475669) (lf 32787982356) (lf 25475669) (lf 25475669)) (lf 220445)))) (node (node (node (node (lf 4650039322884967428) (lf 199979) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10069198377858062) (lf 12802255254552) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8809174868251802) (lf 15420568410176) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 114335) (lf 49889342) (lf 114335) (lf 114335))) (node (node (lf 4758337233298133508) (lf 217429) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 6587436581) (lf 30089969692) (lf 6587436581) (lf 6587436581)) (node (lf 14112034373) (lf 16385203297294) (lf 14112034373) (lf 14112034373)) (node (lf 62770887) (lf 32795846706) (lf 62770887) (lf 62770887))) (node (node (lf 10611335695) (lf 30107549724) (lf 10611335695) (lf 10611335695)) (node (lf 23264578189) (lf 15415736556584) (lf 23264578189) (lf 23264578189)) (node (lf 32132402831) (lf 16248993536104) (lf 32132402831) (lf 32132402831)) (lf 64875251)) (node (node (lf 11415071237) (lf 7048438636105744) (lf 11415071237) (lf 11415071237)) (node (lf 25146779283) (lf 34124365870) (lf 25146779283) (lf 25146779283)) (node (lf 126615) (lf 22316862476) (lf 126615) (lf 126615)) (lf 197891))) (node (node (node (lf 68101) (lf 205107) (lf 68101) (lf 68101)) (node (lf 30241272465) (lf 21218475036) (lf 30241272465) (lf 30241272465)) (node (lf 17062196783) (lf 14595404113992) (lf 17062196783) (lf 17062196783)) (node (lf 54851) (lf 22860026916) (lf 54851) (lf 54851))) (node (node (lf 7048439726935172) (lf 220075) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 23800925833) (lf 30096277532) (lf 23800925833) (lf 23800925833)) (node (lf 31329718921) (lf 114336) (lf 31329718921) (lf 31329718921)) (node (lf 120427) (lf 32004693096) (lf 120427) (lf 120427))) (node (node (lf 14175577117830) (lf 34142485550) (lf 14175577117830) (lf 14175577117830)) (node (lf 14911036971) (lf 7473128226723880) (lf 14911036971) (lf 14911036971)) (node (lf 11827525788405776) (lf 12116138418184) (lf 11827525788405776) (lf 11827525788405776)) (lf 32946899156)) (node (node (lf 6565395) (lf 12388864649232) (lf 6565395) (lf 6565395)) (node (lf 47539877) (lf 14042952400948) (lf 47539877) (lf 47539877)) (node (lf 59093705) (lf 21512101902) (lf 59093705) (lf 59093705)) (lf 199949))) (node (node (node (lf 43326085) (lf 213313) (lf 43326085) (lf 43326085)) (node (lf 5263726381306497570) (lf 17477328719900) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 42966744112) (lf 15343269451784) (lf 42966744112) (lf 42966744112)) (node (lf 8530729332999330) (lf 6697147621204006) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 44906123) (lf 218023) (lf 44906123) (lf 44906123)) (node (lf 87595) (lf 17475986545694) (lf 87595) (lf 87595)) (node (lf 10891859469) (lf 58543142) (lf 10891859469) (lf 10891859469)) (lf 62248653)) (node (node (lf 9575649051678728) (lf 30115938368) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 5444222897855681550) (lf 12530061700140) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 32941386437) (lf 11700585649160) (lf 32941386437) (lf 32941386437)) (lf 128635)) (node (node (lf 9857674860046344) (lf 14587887921168) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 48064167) (lf 14043220836406) (lf 48064167) (lf 48064167)) (node (lf 113307) (lf 31712663566) (lf 113307) (lf 113307)) (lf 206101))) (node (node (node (lf 43851399) (lf 212301) (lf 43851399) (lf 43851399)) (node (lf 7394316839) (lf 24175994908) (lf 7394316839) (lf 7394316839)) (node (lf 30791801541) (lf 28361955340) (lf 30791801541) (lf 30791801541)) (node (lf 64346853) (lf 31183130666) (lf 64346853) (lf 64346853))) (node (node (lf 23257750155) (lf 221565) (lf 23257750155) (lf 23257750155)) (node (lf 16105366963338) (lf 21237891102) (lf 16105366963338) (lf 16105366963338)) (node (lf 31867640461) (lf 55409726) (lf 31867640461) (lf 31867640461)) (lf 62770895)) (node (node (lf 12114126772360) (lf 10464695169040) (lf 12114126772360) (lf 12114126772360)) (node (lf 46488233) (lf 12805997094958) (lf 46488233) (lf 46488233)) (node (lf 48663) (lf 8386955540200456) (lf 48663) (lf 48663)) (lf 34290392767)) (node (node (lf 15481371) (lf 10878109891608) (lf 15481371) (lf 15481371)) (node (lf 47796376) (lf 24995987514) (lf 47796376) (lf 47796376)) (node (lf 47701) (lf 11704364717092) (lf 47701) (lf 47701)) (lf 217375)))) (node (node (node (node (lf 83589) (lf 208171) (lf 83589) (lf 83589)) (node (lf 25677872795) (lf 14588952215576) (lf 25677872795) (lf 25677872795)) (node (lf 8740697631) (lf 15420836846656) (lf 8740697631) (lf 8740697631)) (node (lf 30257297624) (lf 61948012) (lf 30257297624) (lf 30257297624))) (node (node (lf 20573393541) (lf 213335) (lf 20573393541) (lf 20573393541)) (node (lf 14105727527) (lf 14183076237340) (lf 14105727527) (lf 14105727527)) (node (lf 10890807817) (lf 58533908) (lf 10890807817) (lf 10890807817)) (node (lf 8671741968485542) (lf 31725246526) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 4865508142411944966) (lf 26213908510) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 31856089765) (lf 12392085874728) (lf 31856089765) (lf 31856089765)) (node (lf 16385086164110) (lf 5005819820644360) (lf 16385086164110) (lf 16385086164110)) (lf 65922739)) (node (node (lf 4974933052512019460) (lf 8948394743058448) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 6556824359486610) (lf 14183613110318) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 23374409) (lf 25538100236) (lf 23374409) (lf 23374409)) (lf 205711))) (node (node (node (lf 18092549) (lf 212277) (lf 18092549) (lf 18092549)) (node (lf 15414813339792) (lf 14039999593500) (lf 15414813339792) (lf 15414813339792)) (node (lf 17062194719) (lf 7895482965728332) (lf 17062194719) (lf 17062194719)) (node (lf 120549) (lf 23933772836) (lf 120549) (lf 120549))) (node (node (lf 3938827) (lf 199017) (lf 3938827) (lf 3938827)) (node (lf 31317118601) (lf 11566095290398) (lf 31317118601) (lf 31317118601)) (node (lf 8177644761352328) (lf 32002359406) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62773995) (lf 16793889448004) (lf 62773995) (lf 62773995))) (node (node (lf 74257) (lf 24470388790) (lf 74257) (lf 74257)) (node (lf 8468585999) (lf 7895478133890088) (lf 8468585999) (lf 8468585999)) (node (lf 58963) (lf 5851894024521736) (lf 58963) (lf 58963)) (lf 32943220916)) (node (node (lf 14433815) (lf 12801181512720) (lf 14433815) (lf 14433815)) (node (lf 47532693) (lf 24190681140) (lf 47532693) (lf 47532693)) (node (lf 48733) (lf 22317386766) (lf 48733) (lf 48733)) (lf 200975))) (node (node (node (lf 51726981) (lf 222127) (lf 51726981) (lf 51726981)) (node (lf 24338846373) (lf 24172846108) (lf 24338846373) (lf 24338846373)) (node (lf 104131) (lf 15346490689544) (lf 104131) (lf 104131)) (node (lf 27576901) (lf 43556902) (lf 27576901) (lf 27576901))) (node (node (lf 3896777227) (lf 211321) (lf 3896777227) (lf 3896777227)) (node (lf 5370334616419582986) (lf 6556821374921758) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 10891856397) (lf 55399466) (lf 10891856397) (lf 10891856397)) (lf 62233261)) (node (node (lf 19499129481) (lf 26894725192) (lf 19499129481) (lf 19499129481)) (node (lf 6589012497) (lf 14041878659116) (lf 6589012497) (lf 6589012497)) (node (lf 8600134121530516) (lf 8174887233413128) (lf 8600134121530516) (lf 8600134121530516)) (lf 66975475)) (node (node (lf 19253271209992) (lf 11565283686424) (lf 19253271209992) (lf 19253271209992)) (node (lf 48058007) (lf 24459116598) (lf 48058007) (lf 48058007)) (node (lf 108235) (lf 42018836) (lf 108235) (lf 108235)) (lf 217369))) (node (node (node (lf 70153) (lf 210255) (lf 70153) (lf 70153)) (node (lf 5299825684777029154) (lf 14043220831260) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8036632260609156) (lf 28356681740) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342693) (lf 8176266186360874) (lf 64342693) (lf 64342693))) (node (node (lf 27560059533) (lf 19344930832) (lf 27560059533) (lf 27560059533)) (node (lf 14642600491) (lf 14177450105886) (lf 14642600491) (lf 14642600491)) (node (lf 16247378252940) (lf 42576) (lf 16247378252940) (lf 16247378252940)) (lf 17486886587598)) (node (node (lf 6040083) (lf 11564209944592) (lf 6040083) (lf 6040083)) (node (lf 91699) (lf 24444431406) (lf 91699) (lf 91699)) (node (lf 111315) (lf 6202226456402956) (lf 111315) (lf 111315)) (lf 17556546632894)) (node (node (lf 49102491) (lf 11840167893016) (lf 49102491) (lf 49102491)) (node (lf 11052161375425562) (lf 14181208202298) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 47645) (lf 12116950016038) (lf 47645) (lf 47645)) (lf 199973)))) (node (node (node (node (lf 83591) (lf 220463) (lf 83591) (lf 83591)) (node (lf 7821947101064334) (lf 13764327936024) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17062723127) (lf 28485658688) (lf 17062723127) (lf 17062723127)) (node (lf 30257295520) (lf 16244145182788) (lf 30257295520) (lf 30257295520))) (node (node (lf 27022135941) (lf 212315) (lf 27022135941) (lf 27022135941)) (node (lf 14103628297) (lf 14183613110300) (lf 14103628297) (lf 14103628297)) (node (lf 5911824443228325896) (lf 29974151206) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12674634408839208) (lf 31189946436) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27821153931) (lf 26216529960) (lf 27821153931) (lf 27821153931)) (node (lf 16241464267940) (lf 8949634914874408) (lf 16241464267940) (lf 16241464267940)) (node (lf 10892384785) (lf 9639001331720) (lf 10892384785) (lf 10892384785)) (lf 31779429)) (node (node (lf 28628560517) (lf 7259819748120592) (lf 28628560517) (lf 28628560517)) (node (lf 8527424342803602) (lf 28485658670) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 31769177) (lf 31712139276) (lf 31769177) (lf 31769177)) (lf 220075))) (node (node (node (lf 9710085) (lf 214327) (lf 9710085) (lf 9710085)) (node (lf 22051) (lf 17475986537500) (lf 22051) (lf 22051)) (node (lf 34275686047) (lf 17482160599116) (lf 34275686047) (lf 34275686047)) (node (lf 120551) (lf 31181557796) (lf 120551) (lf 120551))) (node (node (lf 19682827) (lf 199021) (lf 19682827) (lf 19682827)) (node (lf 44386953) (lf 11840973199390) (lf 44386953) (lf 44386953)) (node (lf 20748875) (lf 58542116) (lf 20748875) (lf 20748875)) (lf 62772939)) (node (node (lf 6581132809) (lf 26894700608) (lf 6581132809) (lf 6581132809)) (node (lf 6319525391) (lf 15415742873640) (lf 6319525391) (lf 6319525391)) (node (lf 108179) (lf 5992768952880136) (lf 108179) (lf 108179)) (lf 66973427)) (node (node (lf 48050839) (lf 14587878473744) (lf 48050839) (lf 48050839)) (node (lf 16791892478100) (lf 14180402895924) (lf 16791892478100) (lf 16791892478100)) (node (lf 42523) (lf 6697144399978510) (lf 42523) (lf 42523)) (lf 211217))) (node (node (node (lf 10228231) (lf 204101) (lf 10228231) (lf 10228231)) (node (lf 24338844293) (lf 26862443548) (lf 24338844293) (lf 24338844293)) (node (lf 5840188786643076100) (lf 55382024) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625445) (lf 32792700966) (lf 28625445) (lf 28625445))) (node (node (lf 10342375949) (lf 221561) (lf 10342375949) (lf 10342375949)) (node (lf 5372024291182003210) (lf 12803045880862) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5984022775292528652) (lf 15972893773866) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 17074789935)) (node (node (lf 23794622089) (lf 28505337940) (lf 23794622089) (lf 23794622089)) (node (lf 6588486161) (lf 23116939308) (lf 6588486161) (lf 6588486161)) (node (lf 48729) (lf 35692552) (lf 48729) (lf 48729)) (lf 65918651)) (node (node (lf 42283669) (lf 13764315330584) (lf 42283669) (lf 42283669)) (node (lf 33201942183) (lf 14592988194870) (lf 33201942183) (lf 33201942183)) (node (lf 104091) (lf 23661142036) (lf 104091) (lf 104091)) (lf 212253))) (node (node (node (lf 5509489161) (lf 218447) (lf 5509489161) (lf 5509489161)) (node (lf 31052354215) (lf 14181197181980) (lf 31052354215) (lf 31052354215)) (node (lf 19172871) (lf 14521858541582) (lf 19172871) (lf 19172871)) (node (lf 29151847) (lf 31184703536) (lf 29151847) (lf 29151847))) (node (node (lf 7189451020506244) (lf 20417889816) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 6588484109) (lf 17475986583582) (lf 6588484109) (lf 6588484109)) (node (lf 14919441935) (lf 60931688) (lf 14919441935) (lf 14919441935)) (lf 62247601)) (node (node (lf 7400970914441363) (lf 13763241588752) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5514450355327091730) (lf 24995984430) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 111255) (lf 10189294020620) (lf 111255) (lf 111255)) (lf 65089)) (node (node (lf 19520230533132) (lf 20417895448) (lf 19520230533132) (lf 19520230533132)) (node (lf 25684698795) (lf 14045636759616) (lf 25684698795) (lf 25684698795)) (node (lf 114271) (lf 44646442) (lf 114271) (lf 114271)) (lf 197927))))) (node (node (node (node (node (lf 5637) (lf 208167) (lf 5637) (lf 5637)) (node (lf 81439) (lf 12527377345560) (lf 81439) (lf 81439)) (node (lf 17205419664538) (lf 17481623703616) (lf 17205419664538) (lf 17205419664538)) (node (lf 115423) (lf 16241460828208) (lf 115423) (lf 115423))) (node (node (lf 4758337232222555140) (lf 211285) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8104935117636742) (lf 27400372252) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 54365831) (lf 58530830) (lf 54365831) (lf 54365831)) (node (lf 64869095) (lf 25548061746) (lf 64869095) (lf 64869095))) (node (node (lf 6312697351) (lf 42753052) (lf 6312697351) (lf 6312697351)) (node (lf 23801976485) (lf 12804386479144) (lf 23801976485) (lf 23801976485)) (node (lf 6020685853350202382) (lf 64071284) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 62509232)) (node (node (lf 3898878469) (lf 10877036149776) (lf 3898878469) (lf 3898878469)) (node (lf 32662973107) (lf 28476211246) (lf 32662973107) (lf 32662973107)) (node (lf 114327) (lf 13490529011724) (lf 114327) (lf 114327)) (lf 62017))) (node (node (node (lf 83603) (lf 197939) (lf 83603) (lf 83603)) (node (lf 21650813585) (lf 15413595389976) (lf 21650813585) (lf 21650813585)) (node (lf 8471211551) (lf 7895344989902920) (lf 8471211551) (lf 8471211551)) (node (lf 54887) (lf 22323153956) (lf 54887) (lf 54887))) (node (node (lf 5921439234722948) (lf 207763) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 22726658697) (lf 17482429013020) (lf 22726658697) (lf 22726658697)) (node (lf 31329718981) (lf 82003) (lf 31329718981) (lf 31329718981)) (node (lf 61196969) (lf 62446672) (lf 61196969) (lf 61196969))) (node (node (lf 27824823943) (lf 51150894) (lf 27824823943) (lf 27824823943)) (node (lf 6589011495) (lf 15415736565800) (lf 6589011495) (lf 6589011495)) (node (lf 10891858449) (lf 19899885576) (lf 10891858449) (lf 10891858449)) (lf 6705586425683814452)) (node (node (lf 14592727393412) (lf 15412515331088) (lf 14592727393412) (lf 14592727393412)) (node (lf 15717386773) (lf 12805998670900) (lf 15717386773) (lf 15717386773)) (node (lf 59093717) (lf 16786373255180) (lf 59093717) (lf 59093717)) (lf 201993))) (node (node (node (lf 43324037) (lf 220475) (lf 43324037) (lf 43324037)) (node (lf 91811) (lf 14591099686940) (lf 91811) (lf 91811)) (node (lf 34141467806) (lf 17483234340948) (lf 34141467806) (lf 34141467806)) (node (lf 120483) (lf 15964957614116) (lf 120483) (lf 120483))) (node (node (lf 40705675) (lf 197999) (lf 40705675) (lf 40705675)) (node (lf 31319216777) (lf 21223201822) (lf 31319216777) (lf 31319216777)) (node (lf 54367883) (lf 15347303863334) (lf 54367883) (lf 54367883)) (lf 121453)) (node (node (lf 10884489741) (lf 28476212800) (lf 10884489741) (lf 10884489741)) (node (lf 14914706983) (lf 12392608065580) (lf 14914706983) (lf 14914706983)) (node (lf 6128983214411523092) (lf 6204150064894984) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 17487962426550)) (node (node (lf 48049799) (lf 7262018771392528) (lf 48049799) (lf 48049799)) (node (lf 10915272581735446) (lf 12806281786422) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 113363) (lf 26343933966) (lf 113363) (lf 113363)) (lf 220433))) (node (node (node (lf 43848327) (lf 214345) (lf 43848327) (lf 43848327)) (node (lf 8034428933981316) (lf 31480860) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 30791799493) (lf 16797518587912) (lf 30791799493) (lf 30791799493)) (node (lf 64344805) (lf 25545964586) (lf 64344805) (lf 64344805))) (node (node (lf 4830534739116168196) (lf 213919) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 16105367230114) (lf 14177439088670) (lf 16105367230114) (lf 16105367230114)) (node (lf 31867640517) (lf 15349990849584) (lf 31867640517) (lf 31867640517)) (lf 66969323)) (node (node (lf 23798817417) (lf 17484863044704) (lf 23798817417) (lf 23798817417)) (node (lf 10700453750263824) (lf 14591646017580) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 61011) (lf 6909211901459464) (lf 61011) (lf 61011)) (lf 33349183)) (node (node (lf 56963721) (lf 17475181230104) (lf 56963721) (lf 56963721)) (node (lf 47534745) (lf 14181197185082) (lf 47534745) (lf 47534745)) (node (lf 49757) (lf 13488902670356) (lf 49757) (lf 49757)) (lf 210207)))) (node (node (node (node (lf 69253) (lf 203051) (lf 69253) (lf 69253)) (node (lf 10069198377856014) (lf 13764315349016) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 97855) (lf 27411912768) (lf 97855) (lf 97855)) (node (lf 115297) (lf 51462212) (lf 115297) (lf 115297))) (node (node (lf 20573393543) (lf 218453) (lf 20573393543) (lf 20573393543)) (node (lf 5513169417) (lf 31490076) (lf 5513169417) (lf 5513169417)) (node (lf 9816541705) (lf 14521860114452) (lf 9816541705) (lf 9816541705)) (node (lf 62770855) (lf 26356516926) (lf 62770855) (lf 62770855))) (node (node (lf 10615529999) (lf 42790940) (lf 10615529999) (lf 10615529999)) (node (lf 31855040165) (lf 22580059176) (lf 31855040165) (lf 31855040165)) (node (lf 16385086166214) (lf 16798746208360) (lf 16385086166214) (lf 16385086166214)) (lf 65923827)) (node (node (lf 11422413333) (lf 7259544870211600) (lf 11422413333) (lf 11422413333)) (node (lf 32664022707) (lf 14183076237358) (lf 32664022707) (lf 32664022707)) (node (lf 8670640303869078) (lf 22853735436) (lf 8670640303869078) (lf 8670640303869078)) (lf 199939))) (node (node (node (lf 3412485) (lf 207155) (lf 3412485) (lf 3412485)) (node (lf 21650550928) (lf 12528165338140) (lf 21650550928) (lf 21650550928)) (node (lf 17062196767) (lf 15420037840968) (lf 17062196767) (lf 17062196767)) (node (lf 58947) (lf 23665336356) (lf 58947) (lf 58947))) (node (node (lf 7048439728771718) (lf 202083) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31319216807) (lf 17484844941340) (lf 31319216807) (lf 31319216807)) (node (lf 15971962424516) (lf 29980442686) (lf 15971962424516) (lf 15971962424516)) (node (lf 29153899) (lf 32005741676) (lf 29153899) (lf 29153899))) (node (node (lf 14177456430730) (lf 24201953332) (lf 14177456430730) (lf 14177456430730)) (node (lf 8468586023) (lf 7895340694935592) (lf 8468586023) (lf 8468586023)) (node (lf 11828556983734288) (lf 42012680) (lf 11828556983734288) (lf 11828556983734288)) (lf 32946899124)) (node (node (lf 8139287) (lf 12526288923664) (lf 8139287) (lf 8139287)) (node (lf 47539861) (lf 14180391878708) (lf 47539861) (lf 47539861)) (node (lf 59093657) (lf 16239308625934) (lf 59093657) (lf 59093657)) (lf 203021))) (node (node (node (lf 51714693) (lf 215361) (lf 51714693) (lf 51714693)) (node (lf 5263725831013024772) (lf 23102248988) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 35395) (lf 15344343197704) (lf 35395) (lf 35395)) (node (lf 117349) (lf 8174891259944998) (lf 117349) (lf 117349))) (node (node (lf 53302923) (lf 205173) (lf 53302923) (lf 53302923)) (node (lf 7931189803) (lf 6556683935967262) (lf 7931189803) (lf 7931189803)) (node (lf 14649955909) (lf 15349988228134) (lf 14649955909) (lf 14649955909)) (lf 62248621)) (node (node (lf 9575653213215756) (lf 42790976) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 5444222897855679502) (lf 12804924929068) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 32939281045) (lf 8385581150655496) (lf 32939281045) (lf 32939281045)) (lf 65147)) (node (node (lf 19253271211028) (lf 15412521648144) (lf 19253271211028) (lf 19253271211028)) (node (lf 50163367) (lf 14180660314166) (lf 50163367) (lf 50163367)) (node (lf 114379) (lf 31981100046) (lf 114379) (lf 114379)) (lf 211225))) (node (node (node (lf 52240007) (lf 215373) (lf 52240007) (lf 52240007)) (node (lf 7394315783) (lf 24190674972) (lf 7394315783) (lf 7394315783)) (node (lf 8036632798268098) (lf 15346760174604) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245573) (lf 31720003626) (lf 62245573) (lf 62245573))) (node (node (lf 27552717451) (lf 211867) (lf 27552717451) (lf 27552717451)) (node (lf 88621) (lf 17475986554910) (lf 88621) (lf 88621)) (node (lf 16247378252996) (lf 58555454) (lf 16247378252996) (lf 16247378252996)) (lf 66969295)) (node (node (lf 12116140825740) (lf 10464704606224) (lf 12116140825740) (lf 12116140825740)) (node (lf 46488209) (lf 24175994926) (lf 46488209) (lf 46488209)) (node (lf 36375) (lf 8176261622958088) (lf 36375) (lf 36375)) (lf 17557085609182)) (node (node (lf 15482395) (lf 11565289984024) (lf 15482395) (lf 15482395)) (node (lf 47272088) (lf 17479744651322) (lf 47272088) (lf 47272088)) (node (lf 24422941) (lf 12116681580580) (lf 24422941) (lf 24422941)) (lf 218399)))) (node (node (node (node (lf 99973) (lf 211245) (lf 99973) (lf 99973)) (node (lf 21650812559) (lf 15413589082136) (lf 21650812559) (lf 21650812559)) (node (lf 17062723131) (lf 27680349248) (lf 17062723131) (lf 17062723131)) (node (lf 15491736383648) (lf 62472302) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 22720877189) (lf 214359) (lf 22720877189) (lf 22720877189)) (node (lf 14103629321) (lf 14595394670620) (lf 14103629321) (lf 14103629321)) (node (lf 14112033289) (lf 15972888006676) (lf 14112033289) (lf 14112033289)) (node (lf 119401) (lf 31993683006) (lf 119401) (lf 119401))) (node (node (lf 4866634042318787590) (lf 21918969886) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 31856089741) (lf 8949360036965416) (lf 31856089741) (lf 31856089741)) (node (lf 8389164117101710) (lf 11013942417416) (lf 8389164117101710) (lf 8389164117101710)) (lf 8813030826419378)) (node (node (lf 24333593235) (lf 11839089432592) (lf 24333593235) (lf 24333593235)) (node (lf 8527424343074466) (lf 27411912750) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 31765077) (lf 26343409676) (lf 31765077) (lf 31765077)) (lf 206083))) (node (node (node (lf 5511685) (lf 214325) (lf 5511685) (lf 5511685)) (node (lf 30107054224) (lf 14177439071260) (lf 30107054224) (lf 30107054224)) (node (lf 17062190623) (lf 14183624121420) (lf 17062190623) (lf 17062190623)) (node (lf 124645) (lf 25544391716) (lf 124645) (lf 124645))) (node (node (lf 11278859) (lf 201065) (lf 11278859) (lf 11278859)) (node (lf 46486181) (lf 7892865451577374) (lf 46486181) (lf 46486181)) (node (lf 15971962424456) (lf 15346766466084) (lf 15971962424456) (lf 15971962424456)) (node (lf 65919723) (lf 8319481066606660) (lf 65919723) (lf 65919723))) (node (node (lf 2285640201) (lf 26220228662) (lf 2285640201) (lf 2285640201)) (node (lf 14914708015) (lf 8951009304419368) (lf 14914708015) (lf 14914708015)) (node (lf 109267) (lf 6203737748031496) (lf 109267) (lf 109267)) (lf 126583)) (node (node (lf 14429703) (lf 13763241607184) (lf 14429703) (lf 14429703)) (node (lf 64318117) (lf 17478939344948) (lf 64318117) (lf 64318117)) (node (lf 63069) (lf 6204150870201358) (lf 63069) (lf 63069)) (lf 203023))) (node (node (node (lf 6907426824589445) (lf 198981) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 23264053893) (lf 24441805852) (lf 23264053893) (lf 23264053893)) (node (lf 100933) (lf 15346759126024) (lf 100933) (lf 100933)) (node (lf 27576869) (lf 31182082086) (lf 27576869) (lf 27576869))) (node (node (lf 10342373899) (lf 213369) (lf 10342373899) (lf 10342373899)) (node (lf 5372024291182269986) (lf 12528167971870) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 14651005453) (lf 58545194) (lf 14651005453) (lf 14651005453)) (lf 16317982808236)) (node (node (lf 21647138445) (lf 27431596108) (lf 21647138445) (lf 21647138445)) (node (lf 8737021481) (lf 14179318136876) (lf 8737021481) (lf 8737021481)) (node (lf 8599858840176788) (lf 8385993467518984) (lf 8599858840176788) (lf 8599858840176788)) (lf 66975467)) (node (node (lf 21649239689) (lf 20413167640) (lf 21649239689) (lf 21649239689)) (node (lf 64843431) (lf 17479207780406) (lf 64843431) (lf 64843431)) (node (lf 128723) (lf 21513674772) (lf 128723) (lf 128723)) (lf 218393))) (node (node (node (lf 5507387911) (lf 213327) (lf 5507387911) (lf 5507387911)) (node (lf 5299825134215644166) (lf 24459111452) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8036632797480068) (lf 15972885909516) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60132005) (lf 25547537456) (lf 60132005) (lf 60132005))) (node (node (lf 27560057477) (lf 19344949264) (lf 27560057477) (lf 27560057477)) (node (lf 6051088909) (lf 8951007962242078) (lf 6051088909) (lf 6051088909)) (node (lf 8318657665534092) (lf 108112) (lf 8318657665534092) (lf 8318657665534092)) (lf 62773993)) (node (node (lf 13380115) (lf 19339425808) (lf 13380115) (lf 13380115)) (node (lf 7933291059) (lf 24459111470) (lf 7933291059) (lf 7933291059)) (node (lf 114393) (lf 19095624716) (lf 114393) (lf 114393)) (lf 8989227831901374)) (node (node (lf 49100435) (lf 7048714587756568) (lf 49100435) (lf 49100435)) (node (lf 11056284949046314) (lf 14593525065786) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 59095765) (lf 43597862) (lf 59095765) (lf 59095765)) (lf 202021)))) (node (node (node (node (lf 99975) (lf 198961) (lf 99975) (lf 99975)) (node (lf 7824008820896918) (lf 14039205845016) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8740691487) (lf 17483234322496) (lf 8740691487) (lf 8740691487)) (node (lf 52837) (lf 31717382224) (lf 52837) (lf 52837))) (node (node (lf 22722978441) (lf 215387) (lf 22722978441) (lf 22722978441)) (node (lf 14105727497) (lf 27411912732) (lf 14105727497) (lf 14105727497)) (node (lf 5912387943877872648) (lf 29975199786) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12673603213496360) (lf 31726819396) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 21378702983) (lf 26217578540) (lf 21378702983) (lf 21378702983)) (node (lf 8315629705185420) (lf 13766462832680) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 13040393801) (lf 11014210853896) (lf 13040393801) (lf 13040393801)) (lf 31779413)) (node (node (lf 28635902613) (lf 11839108831248) (lf 28635902613) (lf 28635902613)) (node (lf 92725) (lf 30096277550) (lf 92725) (lf 92725)) (node (lf 25473561) (lf 31980575756) (lf 25473561) (lf 25473561)) (lf 222127))) (node (node (node (lf 18098693) (lf 210235) (lf 18098693) (lf 18098693)) (node (lf 26147) (lf 22560657436) (lf 26147) (lf 26147)) (node (lf 34275683999) (lf 14596209420366) (lf 34275683999) (lf 34275683999)) (node (lf 124647) (lf 31718430756) (lf 124647) (lf 124647))) (node (node (lf 37558923) (lf 200045) (lf 37558923) (lf 37558923)) (node (lf 61166245) (lf 11840987879454) (lf 61166245) (lf 61166245)) (node (lf 54368971) (lf 14525353983012) (lf 54368971) (lf 54368971)) (lf 62772907)) (node (node (lf 10876100105) (lf 27431573568) (lf 10876100105) (lf 10876100105)) (node (lf 14910510631) (lf 8952246255009832) (lf 14910510631) (lf 14910510631)) (node (lf 109141) (lf 6203875186985992) (lf 109141) (lf 109141)) (lf 64874167)) (node (node (lf 41758355) (lf 15412515340304) (lf 41758355) (lf 41758355)) (node (lf 93751) (lf 14592719759412) (lf 93751) (lf 93751)) (node (lf 38427) (lf 12113707819022) (lf 38427) (lf 38427)) (lf 213265))) (node (node (node (lf 10231303) (lf 206149) (lf 10231303) (lf 10231303)) (node (lf 30783396517) (lf 27400363036) (lf 30783396517) (lf 30783396517)) (node (lf 5840189336398889988) (lf 58527752) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30722629) (lf 8598065800838182) (lf 30722629) (lf 30722629))) (node (node (lf 10346570253) (lf 199555) (lf 10346570253) (lf 10346570253)) (node (lf 25144153739) (lf 12803060560926) (lf 25144153739) (lf 25144153739)) (node (lf 5984586550283113484) (lf 16385210637354) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 12886153764588590)) (node (node (lf 23798817423) (lf 30096277539) (lf 23798817423) (lf 23798817423)) (node (lf 8737018385) (lf 17477865603116) (lf 8737018385) (lf 8737018385)) (node (lf 45639) (lf 31174217736) (lf 45639) (lf 45639)) (lf 17488499299514)) (node (node (lf 40184457) (lf 14039194286104) (lf 40184457) (lf 40184457)) (node (lf 8668436843023510) (lf 15417621921846) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 128667) (lf 23929578516) (lf 128667) (lf 128667)) (lf 215325))) (node (node (node (lf 9804456457) (lf 221519) (lf 9804456457) (lf 9804456457)) (node (lf 31052353159) (lf 14593515615260) (lf 31052353159) (lf 31052353159)) (node (lf 54366919) (lf 15346760698894) (lf 54366919) (lf 54366919)) (node (lf 27577895) (lf 31721576496) (lf 27577895) (lf 27577895))) (node (node (lf 14041896524426) (lf 21917368344) (lf 14041896524426) (lf 14041896524426)) (node (lf 14642600485) (lf 11842315376680) (lf 14642600485) (lf 14642600485)) (node (lf 6020685853485732934) (lf 61974124) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 62511336)) (node (node (lf 76309) (lf 14175560022032) (lf 76309) (lf 76309)) (node (lf 5516420680164066322) (lf 17479744648238) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 108231) (lf 11428944694284) (lf 108231) (lf 108231)) (lf 33354337)) (node (node (lf 9998687764228108) (lf 20432575512) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25684694683) (lf 14183076237376) (lf 25684694683) (lf 25684694683)) (node (lf 49759) (lf 16240655521834) (lf 49759) (lf 49759)) (lf 200999))))) (node (node (node (node (node (lf 5639) (lf 214313) (lf 5639) (lf 5639)) (node (lf 10069194215795726) (lf 12802240574488) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17205419660442) (lf 14183613110336) (lf 17205419660442) (lf 17205419660442)) (node (lf 114383) (lf 16791216646192) (lf 114383) (lf 114383))) (node (node (lf 4758337233296296964) (lf 212309) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 15829951136902) (lf 27669331996) (lf 15829951136902) (lf 15829951136902)) (node (lf 8106588688450694) (lf 15349981936654) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61198023) (lf 31722100786) (lf 61198023) (lf 61198023))) (node (node (lf 10607664647) (lf 24201947164) (lf 10607664647) (lf 10607664647)) (node (lf 23801976461) (lf 22565379112) (lf 23801976461) (lf 23801976461)) (node (lf 27836386959) (lf 64077428) (lf 27836386959) (lf 27836386959)) (lf 61984944)) (node (node (lf 7121154581) (lf 11564211523600) (lf 7121154581) (lf 7121154581)) (node (lf 25146254995) (lf 30089969710) (lf 25146254995) (lf 25146254995)) (node (lf 126663) (lf 21511577612) (lf 126663) (lf 126663)) (lf 49729))) (node (node (node (lf 99987) (lf 199987) (lf 99987) (lf 99987)) (node (lf 30241275545) (lf 17475181277208) (lf 30241275545) (lf 30241275545)) (node (lf 17062196791) (lf 14045648296008) (lf 17062196791) (lf 17062196791)) (node (lf 58983) (lf 11429465836580) (lf 58983) (lf 58983))) (node (node (lf 7047339141565572) (lf 211297) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31317118629) (lf 28485658652) (lf 31317118629) (lf 31317118629)) (node (lf 29178038921) (lf 108192) (lf 29178038921) (lf 29178038921)) (node (lf 61182633) (lf 64022608) (lf 61182633) (lf 61182633))) (node (node (lf 10877042234502) (lf 30115938350) (lf 10877042234502) (lf 10877042234502)) (node (lf 8468586027) (lf 22580068392) (lf 8468586027) (lf 8468586027)) (node (lf 13040392721) (lf 11291504691208) (lf 13040392721) (lf 13040392721)) (lf 32947153589)) (node (node (lf 14592728181380) (lf 19358833680) (lf 14592728181380) (lf 14592728181380)) (node (lf 21181182010388) (lf 12806013350964) (lf 21181182010388) (lf 21181182010388)) (node (lf 56994505) (lf 12116139991054) (lf 56994505) (lf 56994505)) (lf 206089))) (node (node (node (lf 51712645) (lf 209815) (lf 51712645) (lf 51712645)) (node (lf 84517) (lf 15415736553500) (lf 84517) (lf 84517)) (node (lf 34141465758) (lf 17484844953696) (lf 34141465758) (lf 34141465758)) (node (lf 124611) (lf 22860551206) (lf 124611) (lf 124611))) (node (node (lf 44899979) (lf 205711) (lf 44899979) (lf 44899979)) (node (lf 61166217) (lf 13765120646174) (lf 61166217) (lf 61166217)) (node (lf 8247326714725514) (lf 15348109172774) (lf 8247326714725514) (lf 8247326714725514)) (lf 28613165)) (node (node (lf 10884489737) (lf 28505319488) (lf 10884489737) (lf 10884489737)) (node (lf 14910508559) (lf 12392622745644) (lf 14910508559) (lf 14910508559)) (node (lf 6128982939130169364) (lf 22852686856) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 31779433)) (node (node (lf 78361) (lf 14038132103184) (lf 78361) (lf 78361)) (node (lf 10915272581729302) (lf 8949636793922614) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 113355) (lf 37265422) (lf 113355) (lf 113355)) (lf 198933))) (node (node (node (lf 52236935) (lf 216393) (lf 52236935) (lf 52236935)) (node (lf 8034429470852228) (lf 34124356636) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 28641168005) (lf 15343538936844) (lf 28641168005) (lf 28641168005)) (node (lf 61196997) (lf 26351274026) (lf 61196997) (lf 61196997))) (node (node (lf 4830535838627795972) (lf 215421) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 16103487915146) (lf 14589757521950) (lf 16103487915146) (lf 16103487915146)) (node (lf 29715958413) (lf 55403570) (lf 29715958413) (lf 29715958413)) (lf 62772943)) (node (node (lf 6203464102779016) (lf 34134097016) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 10700453749739536) (lf 15416279744556) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 42519) (lf 13074975194120) (lf 42519) (lf 42519)) (lf 6885977045520137278)) (node (node (lf 7610840062175368) (lf 10878095211544) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 47802536) (lf 14593515618362) (lf 47802536) (lf 47802536)) (node (lf 25475613) (lf 16787446997012) (lf 25475613) (lf 25475613)) (lf 213279)))) (node (node (node (node (lf 71301) (lf 204075) (lf 71301) (lf 71301)) (node (lf 5155429569463331854) (lf 14039194304536) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740697655) (lf 17482160576576) (lf 8740697655) (lf 8740697655)) (node (lf 12391577405141072) (lf 82000) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 22720877191) (lf 221525) (lf 22720877191) (lf 22720877191)) (node (lf 14103629349) (lf 34124365852) (lf 14103629349) (lf 14103629349)) (node (lf 14112034313) (lf 15347299144724) (lf 14112034313) (lf 14112034313)) (node (lf 64868007) (lf 49848382) (lf 64868007) (lf 64868007))) (node (node (lf 10611334663) (lf 51179548) (lf 10611334663) (lf 10611334663)) (node (lf 31855040141) (lf 17477328722984) (lf 31855040141) (lf 31855040141)) (node (lf 15283559959694) (lf 16798749354088) (lf 15283559959694) (lf 15283559959694)) (lf 64349875)) (node (node (lf 11422415381) (lf 7892863572529168) (lf 11422415381) (lf 11422415381)) (node (lf 32662972051) (lf 26875039790) (lf 32662972051) (lf 32662972051)) (node (lf 111193) (lf 23659044876) (lf 111193) (lf 111193)) (lf 201987))) (node (node (node (lf 5509637) (lf 208179) (lf 5509637) (lf 5509637)) (node (lf 30107057304) (lf 12803044293660) (lf 30107057304) (lf 30107057304)) (node (lf 8470158879) (lf 8952250549977160) (lf 8470158879) (lf 8470158879)) (node (lf 6381115388755739682) (lf 6697147352768548) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7048439728771716) (lf 207203) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 44387977) (lf 34124394524) (lf 44387977) (lf 44387977)) (node (lf 14870436743304) (lf 41985616) (lf 14870436743304) (lf 14870436743304)) (node (lf 28628523) (lf 32811051116) (lf 28628523) (lf 28628523))) (node (node (lf 14177456430726) (lf 24190674979) (lf 14177456430726) (lf 14177456430726)) (node (lf 6589009423) (lf 14041353328680) (lf 6589009423) (lf 6589009423)) (node (lf 11828556983210000) (lf 21510529032) (lf 11828556983210000) (lf 11828556983210000)) (lf 32946890932)) (node (node (lf 6565383) (lf 12526303603728) (lf 6565383) (lf 6565383)) (node (lf 24340417173) (lf 14592710311988) (lf 24340417173) (lf 24340417173)) (node (lf 56988313) (lf 22048950286) (lf 56988313) (lf 56988313)) (lf 206093))) (node (node (node (lf 43330181) (lf 217409) (lf 43330181) (lf 43330181)) (node (lf 5263726380768838660) (lf 14041878648860) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 101059) (lf 29972566024) (lf 101059) (lf 101059)) (node (lf 28627557) (lf 25544916006) (lf 28627557) (lf 28627557))) (node (node (lf 7118946179815563) (lf 207221) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 7931188747) (lf 12390729017374) (lf 7931188747) (lf 7931188747)) (node (lf 10354461197) (lf 29974110246) (lf 10354461197) (lf 10354461197)) (lf 62245581)) (node (node (lf 9575653213215752) (lf 51179584) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 90673) (lf 12804939609132) (lf 90673) (lf 90673)) (node (lf 8600134121530564) (lf 23657996296) (lf 8600134121530564) (lf 8600134121530564)) (lf 63035)) (node (node (lf 9857674860046344) (lf 17474107535376) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 50163351) (lf 14592978747446) (lf 50163351) (lf 50163351)) (node (lf 128735) (lf 32786409486) (lf 128735) (lf 128735)) (lf 213273))) (node (node (node (lf 43855495) (lf 216397) (lf 43855495) (lf 43855495)) (node (lf 13838868007) (lf 12806265531420) (lf 13838868007) (lf 13838868007)) (node (lf 7473132551373956) (lf 55384076) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245541) (lf 31988440106) (lf 62245541) (lf 62245541))) (node (node (lf 27560057483) (lf 217471) (lf 27560057483) (lf 27560057483)) (node (lf 6588487205) (lf 8950595645378590) (lf 6588487205) (lf 6588487205)) (node (lf 15145852569740) (lf 55412804) (lf 15145852569740) (lf 15145852569740)) (lf 34288293583)) (node (node (lf 12116140825736) (lf 10464719286288) (lf 12116140825736) (lf 12116140825736)) (node (lf 46486161) (lf 24190674990) (lf 46486161) (lf 46486161)) (node (lf 60951) (lf 15961199517704) (lf 60951) (lf 60951)) (lf 17557085600958)) (node (node (lf 41760403) (lf 7189177199251480) (lf 41760403) (lf 41760403)) (node (lf 95803) (lf 13768891338810) (lf 95803) (lf 95803)) (node (lf 47693) (lf 43073572) (lf 47693) (lf 47693)) (lf 220447)))) (node (node (node (node (lf 71303) (lf 219437) (lf 71303) (lf 71303)) (node (lf 25677872783) (lf 20432584728) (lf 25677872783) (lf 25677872783)) (node (lf 8740695599) (lf 17482429013056) (lf 8740695599) (lf 8740695599)) (node (lf 15491736383648) (lf 64045172) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 27015844485) (lf 221527) (lf 27015844485) (lf 27015844485)) (node (lf 6587435529) (lf 26875039772) (lf 6587435529) (lf 6587435529)) (node (lf 14114132489) (lf 16247765915668) (lf 14114132489) (lf 14114132489)) (node (lf 16267907625) (lf 32798992446) (lf 16267907625) (lf 16267907625))) (node (node (lf 4866635141830415366) (lf 26213937182) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 31855037069) (lf 7894103744345128) (lf 31855037069) (lf 31855037069)) (node (lf 10892384841) (lf 6202088480577544) (lf 10892384841) (lf 10892384841)) (lf 125557)) (node (node (lf 28628560531) (lf 6556132301101072) (lf 28628560531) (lf 28628560531)) (node (lf 8527149196461202) (lf 27680349230) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 23374361) (lf 36741132) (lf 23374361) (lf 23374361)) (lf 207763))) (node (node (node (lf 9705989) (lf 219445) (lf 9705989) (lf 9705989)) (node (lf 18979) (lf 14589757504540) (lf 18979) (lf 18979)) (node (lf 25684700831) (lf 14595940984908) (lf 25684700831) (lf 25684700831)) (node (lf 117443) (lf 26349701156) (lf 117443) (lf 117443))) (node (node (lf 11279883) (lf 207209) (lf 11279883) (lf 11279883)) (node (lf 23800924809) (lf 11566109970462) (lf 23800924809) (lf 23800924809)) (node (lf 15971962423432) (lf 15348108648484) (lf 15971962423432) (lf 15971962423432)) (lf 62248619)) (node (node (lf 6581132813) (lf 26221248570) (lf 6581132813) (lf 6581132813)) (node (lf 14911036943) (lf 14591109146664) (lf 14911036943) (lf 14911036943)) (node (lf 108227) (lf 22047377416) (lf 108227) (lf 108227)) (lf 31780407)) (node (node (lf 40185491) (lf 14038120562704) (lf 40185491) (lf 40185491)) (node (lf 64318101) (lf 13768086032436) (lf 64318101) (lf 64318101)) (node (lf 47643) (lf 22854259726) (lf 47643) (lf 47643)) (lf 206095))) (node (node (node (lf 69127) (lf 200005) (lf 69127) (lf 69127)) (node (lf 30781297317) (lf 24979725340) (lf 30781297317) (lf 30781297317)) (node (lf 11428729413) (lf 15347295998984) (lf 11428729413) (lf 11428729413)) (node (lf 30726757) (lf 31718955046) (lf 30726757) (lf 30726757))) (node (node (lf 3896777221) (lf 214393) (lf 3896777221) (lf 3896777221)) (node (lf 5372023466279846922) (lf 12528182651934) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14649952781) (lf 15350794586154) (lf 14649952781) (lf 14649952781)) (lf 122479)) (node (node (lf 23794622093) (lf 27700031566) (lf 23794622093) (lf 23794622093)) (node (lf 6589010449) (lf 14591636570156) (lf 6589010449) (lf 6589010449)) (node (lf 8600133718083732) (lf 25537051656) (lf 8600133718083732) (lf 8600133718083732)) (lf 66975419)) (node (node (lf 42283671) (lf 12802238986264) (lf 42283671) (lf 42283671)) (node (lf 25683650215) (lf 14043232376886) (lf 25683650215) (lf 25683650215)) (node (lf 108187) (lf 22050523156) (lf 108187) (lf 108187)) (lf 220441))) (node (node (node (lf 9802355207) (lf 215375) (lf 9802355207) (lf 9802355207)) (node (lf 5299825683971458054) (lf 17479207775260) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 101959) (lf 16385202773004) (lf 101959) (lf 101959)) (node (lf 8601235784829092) (lf 26352846896) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 11839114384516) (lf 26210238480) (lf 11839114384516) (lf 11839114384516)) (node (lf 14641550885) (lf 14589766969374) (lf 14641550885) (lf 14641550885)) (node (lf 16247378249868) (lf 114256) (lf 16247378249868) (lf 16247378249868)) (lf 62773937)) (node (node (lf 39660179) (lf 12801165244432) (lf 39660179) (lf 39660179)) (node (lf 7933290003) (lf 17479207775278) (lf 7933290003) (lf 7933290003)) (node (lf 111303) (lf 9776977157132) (lf 111303) (lf 111303)) (lf 65145)) (node (node (lf 49100427) (lf 11840182573080) (lf 49100427) (lf 49100427)) (node (lf 11056284949046298) (lf 15418158792762) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 59095757) (lf 16240118650918) (lf 59095757) (lf 59095757)) (lf 207141)))) (node (node (node (node (lf 75403) (lf 201009) (lf 75403) (lf 75403)) (node (lf 7824008820896910) (lf 14176644799512) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17062723119) (lf 30096277568) (lf 17062723119) (lf 17062723119)) (node (lf 54885) (lf 32791128144) (lf 54885) (lf 54885))) (node (node (lf 27017945737) (lf 217435) (lf 27017945737) (lf 27017945737)) (node (lf 10417878186084360) (lf 17482160576540) (lf 10417878186084360) (lf 10417878186084360)) (node (lf 5912387943877871624) (lf 23664305712) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61198025) (lf 32800565316) (lf 61198025) (lf 61198025))) (node (node (lf 27821153927) (lf 26217607212) (lf 27821153927) (lf 27821153927)) (node (lf 16241464267916) (lf 14041341788200) (lf 16241464267916) (lf 16241464267916)) (node (lf 10892382737) (lf 6202225919532040) (lf 10892382737) (lf 10892382737)) (lf 31779381)) (node (node (lf 12389946041476) (lf 12801165253648) (lf 12389946041476) (lf 12389946041476)) (node (lf 7126927893) (lf 17484844941358) (lf 7126927893) (lf 7126927893)) (node (lf 31765065) (lf 32785885196) (lf 31765065) (lf 31765065)) (lf 218375))) (node (node (node (lf 18106885) (lf 212283) (lf 18106885) (lf 18106885)) (node (lf 84643) (lf 22565376028) (lf 84643) (lf 84643)) (node (lf 25684438174) (lf 15420843147342) (lf 25684438174) (lf 25684438174)) (node (lf 118467) (lf 31986867236) (lf 118467) (lf 118467))) (node (node (lf 40704651) (lf 203117) (lf 40704651) (lf 40704651)) (node (lf 31317117577) (lf 12390725868574) (lf 31317117577) (lf 31317117577)) (node (lf 61709003) (lf 15971281588260) (lf 61709003) (lf 61709003)) (lf 65918635)) (node (node (lf 10884489743) (lf 27700010048) (lf 10884489743) (lf 10884489743)) (node (lf 8468059663) (lf 17477328760872) (lf 8468059663) (lf 8468059663)) (node (lf 15725791765) (lf 22315813896) (lf 15725791765) (lf 15725791765)) (lf 66973415)) (node (node (lf 48049811) (lf 19358842896) (lf 48049811) (lf 48049811)) (node (lf 8470160935) (lf 15417353486388) (lf 8470160935) (lf 8470160935)) (node (lf 63003) (lf 8385994272825358) (lf 63003) (lf 63003)) (lf 215313))) (node (node (node (lf 4722237929827078151) (lf 209221) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 6345029317903492) (lf 27669322780) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 5840189336935760900) (lf 29966245896) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30722597) (lf 15965226049574) (lf 30722597) (lf 30722597))) (node (node (lf 10342373893) (lf 201607) (lf 10342373893) (lf 10342373893)) (node (lf 31590275755) (lf 8949633572697118) (lf 31590275755) (lf 31590275755)) (node (lf 5984586550283110412) (lf 16797527500842) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 12885122300288046)) (node (node (lf 21647137417) (lf 30107562080) (lf 21647137417) (lf 21647137417)) (node (lf 5478632320136138768) (lf 13767012290604) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 61017) (lf 31711090696) (lf 61017) (lf 61017)) (lf 60013)) (node (node (lf 42283657) (lf 14176633763864) (lf 42283657) (lf 42283657)) (node (lf 48065193) (lf 17479207809078) (lf 48065193) (lf 48065193)) (node (lf 8811378329097370) (lf 25540197396) (lf 8811378329097370) (lf 8811378329097370)) (lf 217373))) (node (node (node (lf 9808650761) (lf 201041) (lf 9808650761) (lf 9808650761)) (node (lf 12529537205382) (lf 24995984412) (lf 12529537205382) (lf 12529537205382)) (node (lf 60658375) (lf 15347297571854) (lf 60658375) (lf 60658375)) (node (lf 29150791) (lf 31990012976) (lf 29150791) (lf 29150791))) (node (node (lf 14041895736452) (lf 20418691096) (lf 14041895736452) (lf 14041895736452)) (node (lf 14642600461) (lf 11842330056744) (lf 14642600461) (lf 14642600461)) (node (lf 6020121941324106766) (lf 61980268) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32005804208)) (node (node (lf 3898878483) (lf 19358824464) (lf 3898878483) (lf 3898878483)) (node (lf 5516420955041973266) (lf 26862452782) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 126675) (lf 11703822603276) (lf 126675) (lf 126675)) (lf 33354305)) (node (node (lf 19528687039508) (lf 12389923711000) (lf 19528687039508) (lf 19528687039508)) (node (lf 33738815147) (lf 14595394670656) (lf 33738815147) (lf 33738815147)) (node (lf 48719) (lf 16378094476330) (lf 48719) (lf 48719)) (lf 202023))))) (node (node (node (node (node (lf 9735) (lf 197931) (lf 9735) (lf 9735)) (node (lf 10069198377858070) (lf 7471889128649752) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17205014647962) (lf 14595931543616) (lf 17205014647962) (lf 17205014647962)) (node (lf 130783) (lf 46743602) (lf 130783) (lf 130783))) (node (node (lf 4758337233298133510) (lf 214357) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 86569) (lf 28476211228) (lf 86569) (lf 86569)) (node (lf 102985) (lf 29967818766) (lf 102985) (lf 102985)) (node (lf 61197991) (lf 31990537266) (lf 61197991) (lf 61197991))) (node (node (lf 6316368399) (lf 51150876) (lf 6316368399) (lf 6316368399)) (node (lf 31856089771) (lf 14178781256744) (lf 31856089771) (lf 31856089771)) (node (lf 32132404879) (lf 16247778498628) (lf 32132404879) (lf 32132404879)) (lf 30729779)) (node (node (lf 11416121877) (lf 11564216242192) (lf 11416121877) (lf 11416121877)) (node (lf 32664021683) (lf 31490094) (lf 32664021683) (lf 32664021683)) (node (lf 102039) (lf 22048425996) (lf 102039) (lf 102039)) (lf 31769153))) (node (node (node (lf 6836920372497540) (lf 202035) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 30241275537) (lf 11566088993820) (lf 30241275537) (lf 30241275537)) (node (lf 8471207455) (lf 7895482428857416) (lf 8471207455) (lf 8471207455)) (node (lf 58987) (lf 8174203796737060) (lf 58987) (lf 58987))) (node (node (lf 7048438653193348) (lf 213345) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 46486183) (lf 17483234322460) (lf 46486183) (lf 46486183)) (node (lf 31325522569) (lf 82015) (lf 31325522569) (lf 31325522569)) (node (lf 16042568028328) (lf 31736256616) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 7258857692533894) (lf 51179566) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6589011471) (lf 17477328732200) (lf 6589011471) (lf 6589011471)) (node (lf 13040390673) (lf 11428943645704) (lf 13040390673) (lf 13040390673)) (lf 32943483573)) (node (node (lf 77335) (lf 12388849969168) (lf 77335) (lf 77335)) (node (lf 21181182003220) (lf 13768073445428) (lf 21181182003220) (lf 21181182003220)) (node (lf 56994457) (lf 42015758) (lf 56994457) (lf 56994457)) (lf 208137))) (node (node (node (lf 39131781) (lf 211265) (lf 39131781) (lf 39131781)) (node (lf 5262036981152760836) (lf 22580056092) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 17071665) (lf 9639002118152) (lf 17071665) (lf 17071665)) (node (lf 124579) (lf 23665860646) (lf 124579) (lf 124579))) (node (node (lf 53288587) (lf 209263) (lf 53288587) (lf 53288587)) (node (lf 8174891678910600) (lf 21237881886) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 105037) (lf 55397414) (lf 105037) (lf 105037)) (lf 12814616116631596)) (node (node (lf 9573450028423176) (lf 30107549760) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 14914706959) (lf 12530047020076) (lf 14914706959) (lf 14914706959)) (node (lf 6128983214008076308) (lf 6696731277808648) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 13237654830239832)) (node (node (lf 19244814706696) (lf 14175571057680) (lf 19244814706696) (lf 19244814706696)) (node (lf 50163379) (lf 13768341880886) (lf 50163379) (lf 50163379)) (node (lf 128733) (lf 31175790606) (lf 128733) (lf 128733)) (lf 205077))) (node (node (node (lf 39657095) (lf 211277) (lf 39657095) (lf 39657095)) (node (lf 85543) (lf 12805997094940) (lf 85543) (lf 85543)) (node (lf 30788651653) (lf 21511579148) (lf 30788651653) (lf 30788651653)) (node (lf 61196965) (lf 44605482) (lf 61196965) (lf 61196965))) (node (node (lf 4830535840239196676) (lf 219517) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 8245948021818506) (lf 15414394388510) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 31863442061) (lf 58549298) (lf 31863442061) (lf 31863442061)) (lf 66969319)) (node (node (lf 11014615144584) (lf 34142485624) (lf 11014615144584) (lf 11014615144584)) (node (lf 23801975441) (lf 17477865631788) (lf 23801975441) (lf 23801975441)) (node (lf 61023) (lf 8175849306094600) (lf 61023) (lf 61023)) (lf 34291441343)) (node (node (lf 8141339) (lf 7469964983286808) (lf 8141339) (lf 8141339)) (node (lf 47802520) (lf 15418152484922) (lf 47802520) (lf 47802520)) (node (lf 24422989) (lf 11429486808100) (lf 24422989) (lf 24422989)) (lf 215327)))) (node (node (node (node (lf 75397) (lf 207147) (lf 75397) (lf 75397)) (node (lf 21650814607) (lf 14176633782296) (lf 21650814607) (lf 21650814607)) (node (lf 8740697647) (lf 14596199980096) (lf 8740697647) (lf 8740697647)) (node (lf 30257033889) (lf 60899432) (lf 30257033889) (lf 30257033889))) (node (node (lf 27015844487) (lf 210263) (lf 27015844487) (lf 27015844487)) (node (lf 6587436553) (lf 14045636759580) (lf 6587436553) (lf 6587436553)) (node (lf 14114132549) (lf 55388180) (lf 14114132549) (lf 14114132549)) (node (lf 60657319) (lf 31188373566) (lf 60657319) (lf 60657319))) (node (node (lf 10615537167) (lf 34142485532) (lf 10615537167) (lf 10615537167)) (node (lf 23801973389) (lf 12392071194664) (lf 23801973389) (lf 23801973389)) (node (lf 16385086166158) (lf 16799286225004) (lf 16385086166158) (lf 16385086166158)) (lf 64874163)) (node (node (lf 4974931403244577796) (lf 11564230922256) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 32664020627) (lf 17481623703598) (lf 32664020627) (lf 32664020627)) (node (lf 25473621) (lf 12113439383564) (lf 25473621) (lf 25473621)) (lf 203659))) (node (node (node (lf 9703941) (lf 211253) (lf 9703941) (lf 9703941)) (node (lf 30107057296) (lf 21223193628) (lf 30107057296) (lf 30107057296)) (node (lf 17062194735) (lf 17481623728200) (lf 17062194735) (lf 17062194735)) (node (lf 118501) (lf 8174890991509540) (lf 118501) (lf 118501))) (node (node (lf 71179) (lf 209251) (lf 71179) (lf 71179)) (node (lf 61166247) (lf 11566090571806) (lf 61166247) (lf 61166247)) (node (lf 15969948371080) (lf 58540112) (lf 15969948371080) (lf 15969948371080)) (node (lf 29152811) (lf 8176268870715454) (lf 29152811) (lf 29152811))) (node (node (lf 14177456166022) (lf 24190682676) (lf 14177456166022) (lf 14177456166022)) (node (lf 14911036967) (lf 8950871865464872) (lf 14911036967) (lf 14911036967)) (node (lf 43603) (lf 16789062871048) (lf 43603) (lf 43603)) (lf 16868812368052)) (node (node (lf 14430743) (lf 12801166832656) (lf 14430743) (lf 14430743)) (node (lf 32930883237) (lf 15417347178548) (lf 32930883237) (lf 32930883237)) (node (lf 15422343712920) (lf 6203875992292366) (lf 15422343712920) (lf 15422343712920)) (lf 197903))) (node (node (node (lf 51718789) (lf 219457) (lf 51718789) (lf 51718789)) (node (lf 5263726381305709572) (lf 23116929052) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 102083) (lf 14521856968712) (lf 102083) (lf 102083)) (node (lf 30724709) (lf 26350225446) (lf 30724709) (lf 30724709))) (node (node (lf 72205) (lf 203659) (lf 72205) (lf 72205)) (node (lf 14376787499) (lf 12390743697438) (lf 14376787499) (lf 14376787499)) (node (lf 14651005509) (lf 15972892725286) (lf 14651005509) (lf 14651005509)) (lf 62245549)) (node (node (lf 9575653213214728) (lf 34142485568) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 8737021485) (lf 13766999703596) (lf 8737021485) (lf 8737021485)) (node (lf 7755433910044820) (lf 6697143594672136) (lf 7755433910044820) (lf 7755433910044820)) (lf 33355323)) (node (node (lf 19253271211016) (lf 10878086297624) (lf 19253271211016) (lf 19253271211016)) (node (lf 64847543) (lf 15417615614006) (lf 64847543) (lf 64847543)) (node (lf 114331) (lf 13075780500494) (lf 114331) (lf 114331)) (lf 214297))) (node (node (node (lf 52252295) (lf 218445) (lf 52252295) (lf 52252295)) (node (lf 5298136284355380230) (lf 24444431388) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8036082504795268) (lf 58529804) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342725) (lf 32793749546) (lf 64342725) (lf 64342725))) (node (node (lf 23257750149) (lf 219519) (lf 23257750149) (lf 23257750149)) (node (lf 6588487181) (lf 14040011151390) (lf 6588487181) (lf 6588487181)) (node (lf 16245364197516) (lf 58558532) (lf 16245364197516) (lf 16245364197516)) (lf 34288291535)) (node (node (lf 12116140824712) (lf 10877012555792) (lf 12116140824712) (lf 12116140824712)) (node (lf 23801712784) (lf 12806265531438) (lf 23801712784) (lf 23801712784)) (node (lf 6165082517612825622) (lf 11014211902476) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 17557083503806)) (node (node (lf 41760395) (lf 11565304664088) (lf 41760395) (lf 41760395)) (node (lf 8471209515) (lf 14043769247802) (lf 8471209515) (lf 8471209515)) (node (lf 24418845) (lf 11704633152550) (lf 24418845) (lf 24418845)) (lf 198949)))) (node (node (node (node (lf 75399) (lf 216367) (lf 75399) (lf 75399)) (node (lf 25677344399) (lf 17475181248536) (lf 25677344399) (lf 25677344399)) (node (lf 8740695583) (lf 15421642156096) (lf 8740695583) (lf 8740695583)) (node (lf 30257297568) (lf 26348658756) (lf 30257297568) (lf 30257297568))) (node (node (lf 22722974341) (lf 210267) (lf 22722974341) (lf 22722974341)) (node (lf 14105727525) (lf 17481623703580) (lf 14105727525) (lf 14105727525)) (node (lf 5912387943877872708) (lf 29973626916) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12674634408839240) (lf 51421252) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 21378702987) (lf 22566165544) (lf 21378702987) (lf 21378702987)) (node (lf 12117892221068) (lf 12804402738216) (lf 12117892221068) (lf 12117892221068)) (node (lf 13040393805) (lf 18826139656) (lf 13040393805) (lf 13040393805)) (lf 30729813)) (node (node (lf 24333593221) (lf 11839094151184) (lf 24333593221) (lf 24333593221)) (node (lf 8527424074368146) (lf 17482429013038) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 25473609) (lf 31175266316) (lf 25473609) (lf 25473609)) (lf 209815))) (node (node (node (lf 18094597) (lf 210231) (lf 18094597) (lf 18094597)) (node (lf 20003) (lf 21237873692) (lf 20003) (lf 20003)) (node (lf 34275686071) (lf 15420574711884) (lf 34275686071) (lf 34275686071)) (node (lf 117411) (lf 43032612) (lf 117411) (lf 117411))) (node (node (lf 11286027) (lf 209257) (lf 11286027) (lf 11286027)) (node (lf 31319216805) (lf 8948396622106654) (lf 31319216805) (lf 31319216805)) (node (lf 104011) (lf 55396388) (lf 104011) (lf 104011)) (lf 65920747)) (node (node (lf 10876100109) (lf 26221277242) (lf 10876100109) (lf 10876100109)) (node (lf 8468059687) (lf 8951421621282856) (lf 8468059687) (lf 8468059687)) (node (lf 124627) (lf 8174062599686152) (lf 124627) (lf 124627)) (lf 33353271)) (node (node (lf 41759383) (lf 14175560040464) (lf 41759383) (lf 41759383)) (node (lf 32930876053) (lf 14042963941428) (lf 32930876053) (lf 32930876053)) (node (lf 42571) (lf 23659569166) (lf 42571) (lf 42571)) (lf 208143))) (node (node (node (lf 3936775) (lf 202053) (lf 3936775) (lf 3936775)) (node (lf 24337795717) (lf 16800796) (lf 24337795717) (lf 24337795717)) (node (lf 13578312261) (lf 15348101308424) (lf 13578312261) (lf 13578312261)) (node (lf 28625477) (lf 31987391526) (lf 28625477) (lf 28625477))) (node (node (lf 6047408653) (lf 215971) (lf 6047408653) (lf 6047408653)) (node (lf 5372024290913567754) (lf 8949358694788126) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5984586550283113540) (lf 29975158826) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 14925209135)) (node (node (lf 21647138441) (lf 28496949332) (lf 21647138441) (lf 21647138441)) (node (lf 8737021457) (lf 15416273436716) (lf 8737021457) (lf 8737021457)) (node (lf 45651) (lf 26342361096) (lf 45651) (lf 45651)) (lf 65922747)) (node (node (lf 40185481) (lf 20417886232) (lf 40185481) (lf 40185481)) (node (lf 25683644055) (lf 14180671331382) (lf 25683644055) (lf 25683644055)) (node (lf 128715) (lf 22855832596) (lf 128715) (lf 128715)) (lf 211229))) (node (node (node (lf 9808646663) (lf 216399) (lf 9808646663) (lf 9808646663)) (node (lf 24606232199) (lf 24981304348) (lf 24606232199) (lf 24606232199)) (node (lf 20746823) (lf 29972569102) (lf 20746823) (lf 20746823)) (node (lf 118375) (lf 46178352) (lf 118375) (lf 118375))) (node (node (lf 14038137640068) (lf 26210267152) (lf 14038137640068) (lf 14038137640068)) (node (lf 14641550861) (lf 15414400696350) (lf 14641550861) (lf 14641550861)) (node (lf 106063) (lf 60925544) (lf 106063) (lf 106063)) (lf 62771889)) (node (node (lf 47000211) (lf 19344144400) (lf 47000211) (lf 47000211)) (node (lf 15450533427) (lf 24981304366) (lf 15450533427) (lf 15450533427)) (node (lf 126681) (lf 19900934156) (lf 126681) (lf 126681)) (lf 65121)) (node (node (lf 3899402765) (lf 12802238995480) (lf 3899402765) (lf 3899402765)) (node (lf 11056284949042202) (lf 17479744679994) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 58043085) (lf 16377557605414) (lf 58043085) (lf 58043085)) (lf 208165)))) (node (node (node (node (lf 83595) (lf 203057) (lf 83595) (lf 83595)) (node (lf 7824008820894862) (lf 7895888303269912) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17062723103) (lf 17484844941376) (lf 17062723103) (lf 17062723103)) (node (lf 58981) (lf 16248977021032) (lf 58981) (lf 58981))) (node (node (lf 27022140041) (lf 218459) (lf 27022140041) (lf 27022140041)) (node (lf 23800925861) (lf 14596199980060) (lf 23800925861) (lf 23800925861)) (node (lf 31325523653) (lf 28366159920) (lf 31325523653) (lf 31325523653)) (node (lf 61197993) (lf 60870736) (lf 61197993) (lf 61197993))) (node (node (lf 27824824975) (lf 24982090798) (lf 27824824975) (lf 27824824975)) (node (lf 16241060825228) (lf 14178781265960) (lf 16241060825228) (lf 16241060825228)) (node (lf 13040393745) (lf 19094576136) (lf 13040393745) (lf 13040393745)) (lf 16271059509)) (node (node (lf 14588969297028) (lf 19344153616) (lf 14588969297028) (lf 14588969297028)) (node (lf 15717393957) (lf 34124394542) (lf 15717393957) (lf 15717393957)) (node (lf 23368217) (lf 13487828928524) (lf 23368217) (lf 23368217)) (lf 198921))) (node (node (node (lf 37032581) (lf 215355) (lf 37032581) (lf 37032581)) (node (lf 85667) (lf 13766462820380) (lf 85667) (lf 85667)) (node (lf 34141467830) (lf 17482429034574) (lf 34141467830) (lf 34141467830)) (node (lf 124651) (lf 32792176676) (lf 124651) (lf 124651))) (node (node (lf 44898955) (lf 207213) (lf 44898955) (lf 44898955)) (node (lf 46486153) (lf 12528165346334) (lf 46486153) (lf 46486153)) (node (lf 53843595) (lf 15972892200996) (lf 53843595) (lf 53843595)) (lf 61707947)) (node (node (lf 6581131785) (lf 28476211235) (lf 6581131785) (lf 6581131785)) (node (lf 14914706987) (lf 14179318127660) (lf 14914706987) (lf 14914706987)) (node (lf 6128983214411523140) (lf 6696456399899656) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66973367)) (node (node (lf 41758343) (lf 17474107506704) (lf 41758343) (lf 41758343)) (node (lf 10911423350197270) (lf 17478939373620) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 6237280849675981850) (lf 23928005646) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 216337))) (node (node (node (lf 37556871) (lf 211273) (lf 37556871) (lf 37556871)) (node (lf 8034429471640226) (lf 28476202012) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 28642218693) (lf 15972884860936) (lf 28642218693) (lf 28642218693)) (node (lf 26511909) (lf 23666909226) (lf 26511909) (lf 26511909))) (node (node (lf 10346576397) (lf 211325) (lf 10346576397) (lf 10346576397)) (node (lf 31590274699) (lf 13765120655390) (lf 31590274699) (lf 31590274699)) (node (lf 31863445189) (lf 55402544) (lf 31863445189) (lf 31863445189)) (lf 12886153764576302)) (node (node (lf 23794621065) (lf 30096277571) (lf 23794621065) (lf 23794621065)) (node (lf 10700453750265896) (lf 14041890199596) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 45591) (lf 31979527176) (lf 45591) (lf 45591)) (lf 26129806186588)) (node (node (lf 29167530633) (lf 14588952197144) (lf 29167530633) (lf 29167530633)) (node (lf 48065177) (lf 13768878751802) (lf 48065177) (lf 48065177)) (node (lf 113245) (lf 31714236436) (lf 113245) (lf 113245)) (lf 218397))) (node (node (node (lf 9808654857) (lf 203089) (lf 9808654857) (lf 9808654857)) (node (lf 15829951401634) (lf 17479744648220) (lf 15829951401634) (lf 15829951401634)) (node (lf 52792967) (lf 15348102881294) (lf 52792967) (lf 52792967)) (node (lf 29150759) (lf 32795322416) (lf 29150759) (lf 29150759))) (node (node (lf 14041896524420) (lf 26212335640) (lf 14041896524420) (lf 14041896524420)) (node (lf 14641547789) (lf 12392068045864) (lf 14641547789) (lf 14641547789)) (node (lf 6020685853485732878) (lf 62498414) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 32005804208)) (node (node (lf 11415071251) (lf 17474107488272) (lf 11415071251) (lf 11415071251)) (node (lf 25146780339) (lf 27400372270) (lf 25146780339) (lf 25146780339)) (node (lf 108183) (lf 12116139466764) (lf 108183) (lf 108183)) (lf 33342017)) (node (node (lf 19528687039500) (lf 12389938391064) (lf 19528687039500) (lf 19528687039500)) (node (lf 13081846043802) (lf 15420031537216) (lf 13081846043802) (lf 13081846043802)) (node (lf 65119) (lf 46219312) (lf 65119) (lf 65119)) (lf 204071))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x724cd2a2ce80fa23b8a3a24d5c5b1a9882a2245a9f6a79c921459c5957ecb2a57e600372a89a66c4503342890317ffc4d21e25ffb476902f464902d7fdc30e0fe5ff302582d17e5cbe20c29f967d883957f3ca5e0c39fcd7fbcc120e083e21105feb0f49f957f9c1b20fd5fe325d8bb97f7c7921dc5fdb3eb83fd7f5cbd60c383567c55fd32e38b922015fcf38d8a857c9cc127c95fcb2f88b4238d9f517f1cc0630a5f372e48b827cd5fc377891a57efc122045804d41ed1c641e5fbb29788aa29f506f475906d30acb5630a511f475911e2b75fb739c8e7a3245fb33018b523085faf47690ef46490ed7eac30e38d9f157e9c0f60e755fb0c3839557dd5fa3c195f57e8c6e67665f9f30488727615f9b29b8bb97e5c30a0fe5f9333384bd7aeca667ae4fdb4288fd97e3cbea309507346b90713e7d1ae3e75f8b3909f157e1cdd62855f3b7ce8fc57e0cea63a88c917dfca6e3a88e257dec68273e5f773038eaa21c8ee52a8ca662fb8aa17dcca662a85f6f038839d2a6ca662a65f6b0f483f97d9c3fa7d8cfb23e65f5f0f383567bf840d477d1de0e548ff0d59f1d056c8fe2c5415705580160565f5b3f191d642388917d5cbe63085f530c39f0f2979f0d7d3c6fe1ff5f4b1b99d057d1c6fe2015f433719f3f3738c917ced1d64525f370e084357ccc3de08b84317c5cb2a2979f157cbcd6a1725f2b09983f57c9c86a0e09d857b9c86e7b947eb0f58e9a30083621b988461fa907a4718fca1035f2323d8965470d1c64705f1f30088220f5840d7c6d10a430d1c6430510f46b910d7c5ca860e59f1344291c63e65f0f2a1910e46b8fb60fe5f0b3408ed53ecd1c63ec5f073f191d64235f030f39d8a7bfc3fa7becfc64758fad7bdc36e7615ad33019ad1125c07a1255ef32fb88be2a75eef2d0839d76fc98676f5e1305f9e113fcc1063fc91b63cf5eeb3478d1a2c55ee73aa9ee339f8ed97a0c47e3479e817adc47e1f287a62c58d1e7ad4c873218c7203185013e9d1523e95edf05f81e97b6cfaa3f75ed73f891ba40e86c17b4c2aa07a5e577958fe107fc1922ee41f707d801a07f5ecf35a85c57b2ccde3955ec7357868205a85a9580cd0e1559e5d57fd60257f86fe5815dfb2ba8aee77e5ec305a867216a5ebf1198bea07b5ebb2f98aa17adc0de1405eb306285c97abcc463635eab22589aa22e5ea7005824942dd14642d5ea33198c7e36949c327089d22ee5e9f23e89657a6cec636d5e9723f804d7a4c89629e88b57a3cb4a2c55e8b1e487c97a1cd963245e830378505779c09e7795e7f0fa83e60134f5346e8f513c4cf120045e7b03485ca31c850979dc6661af5e730f988053c5cf1600446c779086c5239c89a27388e5411c89632d8a7a22e49bf27189be2ee4fab46d90453cdcf363ea5e6f413919e4055e6b3338cda3825e6722688e5798c0de2c5519742c918a46551777959175797c0d21405e5b3d49e5746e9039794c4fa13f802a31c85d1460cce211e876612f4f2f3cb9181793d1b63fc4ffb11e80a233984c53c7cf1e3fe515f3168f2e4575e4b22780d62848d122425e471af9e433fc91b640d5e3f40d86c178ece1a3955e373fd901346e901127ac53e11e90521308c5e31889e9414c016006850231c85c91bcc2e61bc4f233c8905178cc89a0288ce62374f9322680a233988e13cacf2a3e4500f46d900d78bcff6412d1ba412400f11d800e02a86f61dd850527ac50200a85c9277c9ea2e289dd78ad17e3d6d1463d65e273d590af46790ad788ce1a1cb5e1f11e80a233984c1786d17a3f9d19e3f95e1732c807212751573c791563165e1335d85c96b4cbe62d18c256a9c47202d86721395a973dc825b4758fc5095c25600a82596a3d35239093916a1c0b233d84e569fda7e6a19a9e19f9aa56a1c6521929ad169fda866a586666a35a7369f9a726a186566a35a7f7849a7e1929a75784c66e1919a9d783c1962ee5e0b3869e073318e51780c18a35a85d177fcd163588de177ecc063b58bae28550cb46490c977dcc062d48c2577cc0360058cde2385a6f148851269b5dc73019dc5770cc0a770494705f860a07a493f251893e2c55def35e85c93acceb23ab8c9177ac3de013496b23e88fe142495f25a8aea2575de72268a9633788e535bcd7235b8bb9778d1c64425ddf2f58a82776c3f6775d10e46b8fb5774cfb2471914d773c97226c50f32618a253cccf3243c5dcb2d48c0676f8b8a3085dc725d8a19770c8f62885dbf23d8c062865dbb3aa8edd76dcc062fa8c2176cc9762755daf6a69a7a1959aa976aceaa388872d769cd761745da33008b420d58416767c39e477cfc64758f953f5cfd645491dd766c3d21fa5d9724888b2296880342a91ba43e47ff2008bb61ff5d9333c8d5e36e5d8f0dd83da1105d8b30083ce75e5d870f88435760c81a1b9878575fc6e61d25d7b20b9d752d8c3ca04d87c92acca5e2ac8b622a15d770d8840d75ccbf62fe9879060c17a0608bb975bc46a1255d6b02381ed) (ReplayFast.packedGroup 6 0x82ece7e3b660a3352895d816cb420c39b42815df120e4514f52593e25ac914e5aaa08280acbe62d18c215abc20280a514f2f8830e6d08e367789f1645383567d7957211396ad3e2cf123e2605325c89f57d7cbca82e5f5302788dd7b3c8aa813911a3cd95f97b0e0225a55eab0d795f979ecf9e57e5e533618df9785ccca2355ddf48d9495765c8f62555c93020808a2a75a872f98c2169bc9ae27d91d743890cd471cbfa82851bb2259d9546dca3a72451af814a05946acc027d7519f2f59f51003c47e00351932979ddd463cb22815449732f8495462c47e7b351871209e5145bc48279e515b1209ecd454c46e7b0514732b9ea9450c51e69b46f311d86f1428c5266a150531209051171c47e1714ecb11a9e15104cc0210444df11b84dd1bdc4761bd46fb11d86f9139c46e13944e311b84e116ac47216a45a311c85a116bc47216b45a711c85a516cc47216c48b322588b122dc89622d48bb22588b92a2ca5e2a2449311a8491127c46a12749fb2fe89f92a1ca5e2a14a7f2978a7d2a3ca5e2a3441b3008419102cc02102441730084152ffcbfe3b24a072fe8a05280cbfa28049f72fe89f527fcbfa27f449b11a8499123c46a1235087428908544ad15244a40bb45480b93e0d1523e04fbf4548fbd004d19e0044f474678f453c5d1ba3c550ab46e90a93f8d1ba3f850db46490d93dfd1923df4f3b46b8f39402d1ae402513f46b91a9419d1ae41951234719121434d1c643450634719061449d1d644950774759075422d08a463513b422916d440d08a44050bb42290b93dad1463da4f4b4518f493e3d18a3e34f1346d8f1144dd1b64614f5f46d8f5d316d15a3164b7f4508b7d44cd13a2df512f44d8b7d44ad13e2df512744b8b7d448d1322df4adf44a8add3ced1262b74f1b4488add02ecf3a02e40133c6801113ac46e13a60bf0d8840f300840d82ecb36306cbf630660b71fca0ae31f85c200e872d82cc36e10d5d7b3009d797c2cc0e7c2504701d90457b1c4727b15eb31209eb1797c47e7975e131209e11780c4827805e231219e2125ac47e25a5def1209ded76ecc0e76e50f330290f176ac48676a5da71209da5132c47a13244c711e84c5235c89a23548e322688e1389ca6e38942f329c82f112fc47a12f44c311e84c112ec47a12e450711f8505142c47e14245c312085c130bcc0630b4c273018c25140c47e14044ff11f84fd13ec47e13e4aab2998aa92a7ca662a74aa72998aa5262c8a226248db22688d9237c89a2374a1b3028a19242c89e24245d312085d182bc48217145cf12085cd172c4821724a1f3028a1d285cc0a2854a233028a21289cc0a2894ee73038ee53b5cc0e3b54edf3038edd1cbc4861cb473312187311cac4861ca472312187211c9c4861c9443f304843d10ccc1210c5d873049d8510dcc1210d443b30484393b6cc0e3b64ee33038ee182acb527e35fef21a9fed7dfce727df560311f960127ac60627a60a72d49db5763cc127636057291a055110cc1211048fb23e8b15828c40a2dd89f9827c9762785f3721d9f35826c35e1e25f0b39e9f09825cd0635360932f99fb1823cc0a23d8b15822df3255c607f41e8fc97cccc127cc5fdb0d79f153f1cfc64759fd97e3cc067e3607b2f89f69442d10a4718f9a0e35fc33909f0d7d5d1ce437d1524374c333018c31430c8ee773893243090d17b9df1a24b523757d96b248d93e27b99f565aa8b4681f5f577d5969e2d4a07d7d5c0fe34a9fc17b9e08248d93e281e8c0e5aca08a7b996960f49f567ec8be67f296a97d5e07a303a08257d96b248d93e25a780fe34a9fc27d596a97f0cb420c39b427f0910a2b691c63e68399822d2361f45fc32d08e366d09fc23a35fcf08b82360135b432d08be27f352375ac92362d5a07d48dd6b282095f681e8c222f98bea5a88b8a3038c32112845255c932e07d81b248d9f865a98a3208482566ba52375a896aa48d969e34a88aa2919b426cf8cca2355f0f2f89f0d821c36e7e760835aca07f3c096ad81ed6b23ba96b581ddf660e360731129f257bdcc061129ef581bcc020d5840d81acbd60c39f697e4c47a7e450c746b90c52a0ca5e0c39f6a7758a81810e04222460670879da13f0d0a23f060632f5830e0e39f627da504f467904d817cc061138c2d724c0fa724605b3038dd63b58ede39f8879815cd2a03e88aa24e5ee330488767b860533048dd608f8ed62c28a2142fd0e242f604f2978a81812c1b20ff4c233018c21811c30e7c560433ec9091724dc920a690c646b8f7980fd0e23dc5fe72f79fe57c3c31a7c3603b0c683f980dcfce80cd0721e2602f4158f2700491463c9602b06782d1809c0f20e75d77300886275d60233039ee5807cc022169d757e1c8f67e1601b3ec8f75445d1524454f874288f85805cf9e3de50e347590e14f9c0f203e93e57cbc07e07a43a31209f2d0e3c3a22af838d30acc061128c29804cb7a2d983f9803cf9e425600b2af8aba1e2600706c8a320a55ef32999ef1)) (q (ReplayFast.packedGroup 6 0x8a3cb4a259628b1728d7635a8e018a1c08e0258a9d27dcdb223b897227d8bfd77ae25677a5fcf330858d77adfce895843e10e837e77a62837ed8ee1049c126046804d887c092887627f05d825189ecdd625d8e062858d3e351a2772c2a1a989ccdd6381626f34d913a3fb626b2eb89d5899c3e210e6263241823a286625f04fa0a1896dc0e6e8873a6f662570f6837610d4e6339888b1555ceea55560d30f6a0d1894cd36041a24f3d29169831c6ca32ca0c640f624b05fa24701f81ed890c97227f51df0c591dd525cb52525620f0d7a20d88fc3164f05743390974141ac30e2ca83ce41a623b4318e8a24b62372fa8c2d88cc13e2d48965811cbd60d7a04588bc3ce81b622b2d080f67765f8b0c59f8926ecbce22a89b9477cbd27c5506b0d891de82f474b2a1906a1d24f573f98f5550fd06a75f4ab32aca22a50f9cbd88ac5da17c9b1550fc5e66c64ab37158ab271451b317685f673551a317a9cf52acc5de6c3491b0268ce213249132cc943d0e6ca5e24491064469de24478f36469839a2468e8d2a2c356477a06d245c09e79949132978ab22a289160e68f963cd911e46c8911245c916249911e4688e8d50fcb262d0943d341cd0a3418b15889d4422cd9881888cbce26da0ea2a162078819c29887ccda18a84c9886c35e0e5621722aa04d884d10e4728ebd883c35656a5f8b2f49f89882c8aa85e6207703873e6f6620318683a1445c5ba324506b4459069404d01240e61ff0f4a1fb2f883fd87ddade68d827e6d261cf873895587cc30a0e5434b3ef90810d0c34a00783417e2c35e7e25f2b0d583ce2ca830e2f5a12a2a19106446825a3f09f2a10260f32c8a0f187bc09207a61eb062804d45bc18a45b61e70629ded878cd7617261df2e28c21876cd4a38243933e78391875c17e17261d37d08ed5873c08a79961cb2288bb9871c21e10249132448e8d870c0fa0a64bc32f08c1986fcdd628561bb2ba8a1586dc8aa74b61b32c4844186bc85a083841586adf823b561a70f5a1a32138411867ccd2866cd6232461971bfa1933aa8805863de2622c532f084932e27f6083084829148dc2121024e6342e8fed377ce628208b5630ca08280a9235376cdde3768c91862ccd6237618739a8e8d860cb5676d61773b58eda36a881685d8a0175dc3ce75d440f0f3840d85fc90a2c549bb29fa0ea26e617b2f39dce83a8a7d6c1c8aa6c1617743d8fda1045b3f390831a6f056b33eb825a438968f5a384095aac8aa6cf5687096841155cccde2355497352896548dce62820949648d96aa11295720f387c65ac96862c99fc185cce16395616f05d81e985acb0a259616723d8a15858c972449615f02588d9856c09633788e1855c8ee814615308e804d853c8e233589e1852c0d214261470a98a195a8c716389569f3399e655a5c6da382568f2b589f94f8c8460f5a0bd4cbcb761024e6382096a23989ad25aa4e6352593e2398932e5a8830e851969e03d96b26d0a05a446835e0d58fc25a3957281e9695851e0825a8a1432d48c3184fcfb20fd613b21d843584dc09623756977c9969584ccf9e471612f05d81f184ae0562a161272f483163908a85848c8a60bd8a9d840e10224c611f13c8e823484fbb26d90da3ee611b02f8149845c872841ceaa3b65fdb3b68ed62058daa10589fe056d0ee3f440cf03381597b0c3167c55af3022807e2775a87275809623856b702381e91c1ce761c18e255a8e106398932e4f894961159ec25a881f606ca02a5aa830e6bc96b23ba9a865ad5af35aa96a2398932e4f8969e03d8a4622a9a326bc9b3e02088d96a1cbe22d49fb26a18b8e5aa9ee20c38e367f6968d844cc92843c9823728a157b0d496398932e4f88bea5ac8eea3089fb25ad8b465a796aa03d830e6d0a05a446835e3f0968e81e9ec13c6ca5e259895e23a88a63c69de229f610b0f884417c6cc76394493b24e87037c68a7d0dec37a1c051c73f390ea47161073988465840cad60e760fb7ed8ed5283cd6e2838989822c8f62865ddf25f89d9776c35e0e756af23b89f95a9c08a2364e6384096a23989dde5ab93e28209ad25aa86da776969e28a96a65ac94966d09106096a0fa0b682d6038812681681fa0d383568225ddb1b6813e35282de0b6895e025817607e56af77786da820844e55c94960f393e20d59dda2f996aa5ab96b1840e0822fa8c2e8208bea11395725259ddb82096b277786da0f393e20d58c222d196aa5abdb428169dda44180e209696ae10260ff2ba8c21776cbe20c39dda6d060fb080823e55ca0f70d583ce10249f77eb89f583cc8aa813a0ef26ba0eb43691117b9cbce22a9ee681360e710c83e221f47031c082f1838ccde2375bc722a9bc5453c9762854e63838914e8209ad26e996b25aa8e3670e876a396ce623198e59838d14e8209ad25aa93e20c39495795dd6e79586c9837c97227e60db2dd89f9835cca675b60d30dd82f1833df1a24c60cb3458509831cfe675b5ecf2f7830e7b360c33c98c59) (ReplayFast.packedGroup 6 0x61398ed618cc06304995e613c3ba11851371ee88893a7c65e19a99063028c1209587820a898a533eccfa197866a1998c0e3048e9e63d990a1e588893a7cc0a30482560a9878264c4cfb1cd85d65988bf36498c0a30486c22ccc272597416f1cd962a59998de598869a1d685d618c98963f78fea793900e44d90b6631816e66a8c0a30486c209882720a2990e05d824e02a80d259599992c0cd5e16a416f17599de01e8cbe36196622c0890e683816d2c0c5d62c088b21758b0266a8c0a30186c20988b3228e8a4e36898612cccc0a3048b312c0d9aa3028c121b082622c08b3366b98ba3579ec616a990e057a3612c0cc0a3018a4a28c8a4661345a70a8a36105bd9de24388b622c8a5e2f3898e66a99b23579ec616985aa05c816e2fc8b022b986c233e8b322554cfb26d90ce43891263a78dbe36d8cfa27e4b332928d4a2cc59b362a99b266b86c2292858a2cc58c7625873602589ce33588de2439a0e63158971cd848e6258491631d9aa335809627388de6318d5e3f7900e16a815e07b992709886c1631d9266315a0f3298cf289b849166eccf234d59ab3028c12194865e19a998663e80d205d825d649d9ae0a286c1646c26207b58c762a894e66c589732e8ca632f8c96014805e01c99de27388de6259de66869c426315897625894e649566311a85d640f90363f9900e125848e124800601780723258c3a3298cba32c9662186991a19485a9646d9aa64699ba2738a9624556635989a11599d9c2599860a63758c302d868a595566759999d62f1cc0e3048bc622256672e78b9a205966620186fe30398c26839a1e21988365e95a1f6838c0e30495ae20e95a5683cc0e30499eb217885a20a95d5630cc0e30498c267a959220c958567ac86264ac82e5c458c33038c125ba957e20f96e1599cc0e59998c264a96f620d97d564ad8c2599883e21996ed630d6663038c1256e958259bc83a56c56673038c12599966e2148826561566f3039666304959220795d5599c856208961b2139711581cc0e304960658688565575663630992a6879a0e2a5a335597c256641565733f84e558cc16a7ab4bc72f1888558ac75a65c56271ef8459559cc0a303931b35d8d1637850473028c0e35d8d02378475b1d686126374bc30629da52cccc0a301966228c96551d6d8de65484a2411875a2cc8eee2f04bc72e78b9a5594bc33028c0e599932207882a65978a2e6434b331288c063038bc659d475b41184a24c6875a0f58b3221584123f28fb23bb8bc12f1cc063ba96712f0cc0687e94892ccc3d63028c0e30196765998a3e2cc914a0968412208964d2cccc0e30196762f08b3259e4bc32f18c191d6c4a23028b9e2e68c0e3018b822b9962a59d966658c8a3e203880a1bf875a1d788165899f720d88bc259b562b1288b9e2e68c063bb962a1d4880d559c6fe2034bc32c78bc27ce84154c6c4a2559504765484a241182ba4c699ea559cc1230195663038eee55b59eb3028c0e30182125998eee598531b3038c064c6504741199514c6d3223bb9319411cc06304845e18a84b612c8b822b9826207887661d89f7279999fa62d99ea68299de64880ae26790458dacf4640f636744e90058d8c0be093635f3459e5d2b6c06a12347833028c1206280d2097477f1e08ada1df5e2701b88b278981c58d6c05e75b635703780d2286635335a860e7ac634f32ca34e7868d8d8d3c06a75b5eaf35786521b0901216a5e4302d9e41796c6c279681c9790ccf642ec65a1b09e421394c3730d9ead411c05a248904604190ba3d3634b059864616a63473a688462f883ce82f8fca3ec907a47083fe1fb85ee3af63432d584527e347af2c48ed63b68d161eb85098cfc07e0a8a2c58cecdd22408a158cdc94e332808a238608328ca0818ccca867759fe526ecb2226e632f034a2b1048cb4e04883320f2632b6c69c5617f9cf58c9e0ae174817e1905c430228cca25388dd69dc61202481f9699c21246d5a63699852e14885366985a6769985321469a75699dc426995ea77a981ed8c8c01e07b631f71c9b2e17c9cf18c6c082054631771b85e66ca62ef8c5a2ee6c585ea6c362ef17ba2ed8c5db3271d85e6735631317b9d418c3c01600b833d8c2c51a1489c558c1c41e06182498c0c03200d9fb58bfc0868beccda13062f709886c98bcc1b20a762ef17f9c518bac09212e62e75a286e65a662e335da0ad710c526710614b5de97ea1b997b52dac1828a181e912fccda12f4403345a1490fcc3f22da84018b7c95616289598b6db3a3a29b2d8b5cede3b88e7a7e062d33529f212dbcb6e3ce62cf091824201362cb025a2c705d81ed8b0c17e07b62bf11f847a16362bb02680a22a762b731b8022323833a3959f718acc50a39e8d163b962af3f490ee3f38c0208488ee3cea2ab2db89f984fe13e3f243972d08395879e1e620162a32a6a2a27dc62a71c98e223878ed98a8c09e0ce629f2e38b92202629b00581ed8a5cb0e0df8a1a8a4c9860135ef32d29ef1))) (q (q (ReplayFast.packedGroup 6 0x3778ada6418ae62e08bf265482ba6324b8362a8cfa6134ae712499c1239c09633588e52b6cc063048ae62b699512b9cae605b9e1e2e087622a7876662a8b9a6489a0a29e99dd2e6cc0e301983660b8ef660c476b5928e3659044932e78b9a1da8bc6205880a1245627005801a0974bc7675876a2f15607343853e33384c200585011dac76a654518b6108db2609476b63182c205b98aa37796261b698a21da89ea637918a35a9606172802a13e58a33028c0e30482b61b6963e558964e582821e21999091dac16e62a8dde5898b9e2e6850e1b782c20b198a21da98eb170a0ae0069941628d8de37c98a1589cc0e3018c1258958df63a98dd65fc17e88059733898c91659cd8232450bb02d90b9428c46e42858bf62d99721459991629deda1be58a3629996665f852662858a766598a614698bd665c51614c999d662c6fe2225987031814565acc7217259631769971657c02207e5957024a2f9650cc62130593705f85c164cccce64bc092130592b0ad8255649c796644cd0e13f590f38386f9641d8de65c85f267058ff3bf967163ec3d681b58f7333857a63bc08613056eb15896e963ad97217f99f9639c106635cf4a3fa58cb62d852a65c58bb3bb983962bcd0e14158ab3038c06626cf063c28ef262257d70f49fc95e2d5ca22a95bd5bacd0e0318505597cd5a16a4bf36319951124cc0e30484925e28bf25ba4ecb34584fd1dac752201416f597876a64199c205b99d65f58ec9625c0d213e57d7195864a6648782669578b5f5849312497895f5cc0e30496ea56c8fd721997d505bd65e05b8c0e30488862f185b61e098963f5989a66298ae1459969626d89a144851e628589b629852a65958934df8eee4dd56eb3038c125c4989258198a9597c76a3048c0a1b5965d56bd702084933d1dac76a675876a5ba8c1256b883a214886621795b258195a556bcc0e304989a575849220a960656b589b3028c0e20d821e60a56eb1da8c0e304989a58198aa564992a5ba58ab62a958620c957d62ac83e21896e1626d8925e2cc0e304978a5bd883e560578b3038c122088826564562b27c9d913b2ceca67056072e78b9a7d14ecb3038eca411d7123ba970d3b2c88e675476b05b8c0e304888a2f187963f5876a65c99c214499911dacbc63048c0e2228fd622186fe1f687761758736183904665c876a67e99ce6488eca7b686f157fcd0e62a556f0318501559c0c613e4fd71858fd5557cd0e14050476828eba67e4fd767e8eba1d99a093a7c26a1b246bb09980ae04046633f58bfd05bc6625e2960605b819e1cd86ba18b904633e99d63048e9e55b955e20b95fd33eccfa65450473038c121fc88851aed9521b598c5198d84e1b4984e5e2960605b819e190862e1ae8cfa65095661bf87f265590461958662658993210098ed559cc0e3048886780995619898ed1aec16e067960618b984e17587363038c1233e86ba16d98922219955411d0461999629411d5666714cfb3018c122b6c7c611646bb3028c1264b99422b68fe240e86ba098827e33ea362411578b5e28c0e301989a60f8eea60e589b5e28c0e3bb8f02610578b2e78b9a62698ba20199d6304978a20f883220995a15e2cc0e30498ca5e2882256b58cb3038c12206882e56e58c73018c1211758bb3038c1222256072e78b9a3038c0630496061d48806589d62622258ab14080363245607581989b3018c12589d626654560712896063038c1222099d555bcc0e3048822209956d624cc0e30496ee56188565c45607613849258158633bc9491613cc0e30196675938eee591566302c965558ac68e1a198fe1e09989559c66a197990a1e09995411cc063048262117989933ecc06304826209a845e63b4bf321388525754b3315480c61d6cd1614045a719e816a16a44933038c1220e883620795b905bd6661248c0a3048b32175966605b84921cd962a017848e3f79e4e3f8903a1d685a62fc80e21a68c0a3038c1233e8d765598de24118cee16386ca3a799d6222877666480b213a4e9f3038c1220e883655b4cfb05b9a012ccc2622cc45a71a6863218b85a61758bf1169cc0a3048e9e05d825e09580d20a999321919935124c16e599869a58a875a1cd8c0a3048cfa18c862e1248e9e05d85a609798aa03486466294e9f3028c0e3a79dfe59898fa19198f5598c64e19699853a7d9b61939911124c5d61249a01169cc0a30485a5124c49237999f1124d8b63028c1212485a705d85a5124cca61248fe240e86c2098986133ec16e599962a175873633e861a63a989237998e632984923f79e4e3a7966255998d5598cc0a3048cf613980aa02d98ca062825d3a7cc0a3038c1277f98d619698ca062966133ec16e599869a58a875a1758736190817e3a78fe240e984e33e58973028c12598584f3028c1268098b655999921969906598c0be0974e9f1248cb267e4cfb175984d05bc73658a96666379662175816e33e8e9e613d9263018c1262d984e65458633018c12618827a) (ReplayFast.packedGroup 6 0x6ba827e6dd64933bb9841836c036010889e0928a192b5d0e2096821210584122b5a0d9923c3561056483350a48186bc09286b648b2139781921c6aa0a6648334e8c9191fcda227889de25ea31618f863a1b48ff9872ca6a872647b375a46591dcda227864734d98a3e5fd50b32938a364db4f8f3e390b191bca3e5e5646b36a8e05919c9762875fe33029fe1918cc0a25da33a76c8d9a3649f99917cd3622c90ab42a91654cbd32e2b58a01868c3d6868645b25da16540bcc0a8ce9f991a4c4121a4902e3f45f9b3248eb27e6568f25c82125a361a3083a1a166cc97666c64572408a2172ecd3a25742f31c482f1721dada721851672e645321683ce82f644f7df9f41912c36a0c983c9911c30e2a1644300880460ce499b2669aa1666d99a3b6643f29096f990eccd6799643717a9bf190cc09a0d1512b20b912990bcaea286642b42290050f9c3260f948cb0d8882e10543332d683322326427121847e1ed64231ee8401907c51e598641b0969f1d905c48612087fd904c7963b6640f0bda079902cda2901c6d619064038989e7d24cc8ee28a89317ffc3622169ffd80dccd63348a99807c362216a01e134a0351b3c4a21b386418ffcb0a2bba383352a381767c8665be441b0d88419102c35676784098fee07e1fb63f702f804d8fcc1b222a9191776c3ce46443e70f99dd9853e14e2765e2b2f781be0ff5a976a584115b7c1ca78a8d8d44ac8365b7508344a90818fbcca61274c3f1be8c3e12763eb06b83fd262c18226263e75498a2a54f63e30348249814c8aa814a1718aee28607b48cb2329c928a1a2ba02963df77e8dd62e28b8e2858b0a3b5617328aa155234ce5a2eb8b8e85c88d233489d55a1d68642351df0d591dd7b2ca9e7b29f715acc21225c96b20ff63db0f383562d09f958f5de4a2c54f333cc909d8f2c1b23ee9a19814e0528f263d322aa3c98f3cf8644663b725ca3b58f2cb262f38a7d783de0e2ee63c7050a2d123ece8223e61af184a1ad8f0ccd62355e0f3aa9e0e202a3bf35f89898e4ca327734acb08489722f68c020f588223a684128e48fca2b291218eedd2e26a9b298edca3227e63b32be8ed57aecb467ae63af2d488f625663ab12887d17a5c89e7a563a7291829d8e8c8ea525639f0bd87e5873c8f62d4a1ce7b9639b3358cc22555a976a5829577ecdd677e8c218e4cc028e4639739f8ed58e4c9720848a32056840a2b0a38f4488fc98e2cd4a37f638725c9aa1662c80e66288098e0c13e259605343b911144cd0ee44c5e2325c90e24498ac281444ef3758a1d0e1c02e13b838678887b58dfc0fe0e75dff31a8c8a3954e8731e8c8a3a19dfd07cc01607c637b02f82495a7c0a25a7512f3ce912d805e0160a663771d8809a131637305d82493adcc623198eb58dbc2ee1cb634f3178e858d2c4fa13f80da7ba631706585d18bec47a120862d8a4ccda13162733858eb5889c0be05162173188c7e3946203338861e64b61fb337809679961f339f8ee12aaccd23358aa986dcdb2085a241132ccda13261af05f81f1854c232854619716d8809861cce2131613b3348e5183ecdd666ca2722eb8982350a0f9849c84e63e604b36281b626d5feb084a1757eac0c60535f873388e55783cc0e3aa9e0e2025f5f08384117d1c5961fb5f3b005801a0925ee72d49f21056c972084840a05689f97b6ce2a1dc5eaf34f8d467e05e8f38e8e365d65e437489cd61f79d0977fc89e29a8b15779c1d2077804d776c70a7645dd33188c723535d930da82f16ecdcea73f8a7a6ec5c976ee9d1629e9d29717c9662569c4f3329e656a8ca5e2f391211c0cb3a2f688aa38d81131c0892d043c10e00081111cace7e39c87296a0c43e10e8af22e48c2553ac82620694e969dcc262ba8af22868bb210c5a6f2f3a21557fc47e57f5a6317fa34d687c52279051df39091dd686cbde8125a130d7a1f1283cb8a2835a0f2c89ee5682cb428615a03177a349468c5da46859f3244a225677c36286b59d721ba195673cb4277647af03687ad671c17e69d59c30e0a13966dcb2a84959b33039f85125c46a12559af1839159451c06e45147e72d187e5246c76e24659ab1c39f7d669cbe27ea599f2888a1e241a291666ce7a39c9f827d08edd665ca667a359932ee8a0f0638a0d658c97269b59530f88431650cf0a3c09299648cb462f98a99642c89a3228c6a2d38a9e2a6833639559072c88b3a4ac533315a84c1450da624cc9142713852a6a058cb8c59ccd1fdc7f62ee58c729189b937ece7e37e58ab73a9b861939cc9628c89a227813a2d689593bdcef63c38efe4b34ef74a68ef64a7584f28aa1b559fc8a2227a1bd4ccda626a89c5e1459c954c9c56e64c519f0f48b8137ec3722c54cfb7d79dd27fa4bf30c68bd67c04bc7810a0692e7d27622a92892e6c2322618a192decdaa3498df91f9cbe62a747e31f98b7a1f84b832ca919d2b9cae659f820e4cc4ae708782124c94adb062a1e1124d9c265899a505bc49262a816e)) (q (ReplayFast.packedGroup 6 0xcd9eb997de00e22461df20883d697d58ff2d4a1de859567b63f967998de63669b664f6708bb67b8664b119845e0dba10941ac82e41a66472f5830e20891a9990c0f628e829198fc8ee28e8a01812c972812453b134853993dc0be01fa4f598ec69e224604f0c3a04d98dd106438a17198cc3567b35f970d583ce7e564472f5a445820c1b20ca8f72820662f01f814a98ac02a07b43f72f5830e0fd662736c8bfd988cbde06ca391987c0f6818661b096840d654c36e1119951985c452964661324388aa2919b0a8579c2d882cb3a38da209983c20e982c86610466072e18b15980e0420ff65ff42488915acc3ce06c8a325ac65fb0ca8fad7bee1a27bea1fd7d7c8367d765f70c58a893e0cf82427653f81fa0bd79ede7a3ed5e3b2c289591d7cce21ff875e78e6527083a52592fcca292f63670f88eaa21c88096a9ccfe357867694f5153793900e6a98c464545c877349ca619c9b8d712e3667128526721636712285327214d33139a36634c4b6f3f490ee3f38c0223b821e2db8a0593bc6aa93b65f32ac862e377417b05e81ed97bc82e208978597ac03200f8251204c4861208811979c36e10c65e33909869977e5d656765db0638251975ce3a39095e9974dafe0999a511cccc7e1cc55a32f6a04955fd12a97495a2207957d974c81a20a958137ecc0e37e512b2089129262c98a2ee5a8f6a38e364dc5e8f7a3983239097616d9c6766d948475bb958621196e15a0d682973cf0637751b38088d7a8b88ed5468e5ce46c91a272f65cf7159c761789c51972c3de10c61970139e7e865493b29188aa24e65c7372a165906c3ce7f0a03a2afa41a3eb603b2f5a039970c44682165bf112a59164ac42a64a65bb15798ad96dc3c20ea8b1596cc3b6020857e0aca2257addeb68d265af0db844a6544adf23b8b422b78f365a365ab155955d4e4cd8a6cc53734e49371969c4d272665a339aa01d92ace2a3af5f577d58ebd86cc3d27d160bf3a69f45766ce9a7665f1f3f28fd244890ee2b08a054e4cf064e45f071128b567cd8c25421c0de1404ee72e38c211a4c82a2249f0610542e386c8ee5086c21e1a441a720889722f783ce30091262df91223eb8fda42190e60ff9f6a92a9f1e1fba17201981a60b8821a7b18f264075f5b7d6a0bd629cd9a3244c3b30e8c4e629849d967cd0e797596729a8a6e2e88ba6659659b33288e1965c99e24888b1964cb5630c519729e9e924658e45963c9f2294658b1dd86f1961cd0e55b657b2bc87a295e658370487de6fc4c3f4058fe64138c3d7adc7a27ad48fb0dc8b5a23e657f36889dd95ede8214180da2c5583f3c0983d786de1a1276577650a5734a48f064b0656f0f3a01d7a5c94e7a56567959a56b5cd8f065c265673c28f025c3534309e89f24d060e78398889958cf064be5c6323b87016edc02a006814d6eac61663d47476f6873f6ff85126f9473b1ce9baa71f8742718473b1ce9bb61cf9bc11cec7461ce9d11957c26e6bf655b00a801a051655773a9c6a1449c9d954c0763e3654f3848e1e1dc654b0f1895205543230b98321951ce0e1bd58d701898d6041654305a9ec608a8f6a407653f139800a16a62cb8b2a33e256653b0e0a4ce944cbb6110441708783621055fa73759fb686a5e973328d4d777c4527f1568f2cf9fa5442c23e94448bf02fa27d0f6c3da10c43330c5910a66d432b438825a0f3968d075c13a2d68bee22f9ef20cc895a0ca9e960759ddd3e3c3223e388b994dc78e1c8653300b803a094652f36aa2418daceee556410f8da810d635d8d6125652b06285d1949c3ce2198691948c8720f8a10676e8b122b684418a4e29218e84b9947c086946ccce131651706285c1944c36e7cc84320b683da7ef650f02b80560998105942c57e941c3ba0516503446a4ff3f083f193ec0be052a49700682518cae32a9255e0f21c83e23aa8c0e7834e8f38d8e8d8acc44e850437f8aca32e0df844193dc2a205d8146013a37a93cc3da76464af2f4a4ad93bc4d21a564eb2858a1e2418249939c02a14061871d9a185938c16207264df02d865a139632b937a32a17c9b31937c5fe17d9b19925dc76925a329936deea85f4d7b35ea0ad935c30a46a431f3e2831d27fc97228c821627fa03e80164d32998a6e397443f112836e839843d933ce7e3b964cb8088e7e1748d7a3b55a7708f9a761138b8a2e48a1a2c3843110fc36e112843d931ceaa3b564c31e5a4b592fc92622c64bb1fc9da592dc54213e64b30f49f0d35fcd7e17264af0c391a992ac3d62088411870ceee3c298054cbc6b68704ad7084825a4388ad62058ee236a932d924cf0a9245a771139a75283cbb228356a339d96a169bcb2269b631735fa3150e6cb3e0e663332f5a3312daca662da62b7011a2b58abca3a8ab49f728a89f58a5c3768a5493b2c889397b3cb2a7b3612b2caa129430ca2a43051bb01891b9929c97a36064a31d78e1a397649f39097e55cac2120839729926c82e20d96e5925c5fa6c35aeb) (ReplayFast.packedGroup 6 0x648653b21da5398b7c89a227a2dd642c26249e889a22799424a4a6ba642a2df2d4a2dd642d20e49d81b228c8262009804207b929a00d9272882928a64291fe05280f668b66bb226802622880422fa9db68298b4685389d636881e9944c8767b883829446487085a4858bbe2ee21b66b3112a6b19add0ce44189ae3ae8a7d9accbea7f158cf0988bfa26389722f79a1a06c81ee3eb98ce44966af1ab88914aacbea36889d549ed2aa3c192792a7cb4e2a761cb30483e287266ab2d38aa5642cbe6642651f15ea51d9a9e67e6f666a32c89fc15cbcd6a7ac4dc3084972d36fcdbe3118dc1924c2123dca00533ecbca33e583f60fa492622583f3c1983d7a1cd9e7a1669f42290217a4cc9e2499e91928cce2928669b10aa3799a4c57286165fb25c91263eb9a198abcbfa25c91268ab60572c8a05669b65f709a9a258a6c1768a6a27d8d3ce128d38e51925c34642fc01692541f305d81f289f493323b88aa25c893242f89f9436d0da26c573b97ea5f65ce666f3fea20597eceee3c0973d97dceea5cd656f23b88aa03fa0cd936da6a1479c45935c08605464bf2ec89d5820ca3282062af43389b5833cbd62cfa0ce81352373a589f739b885e27d4b738ab8f3a2dc92357f9c3ce97e9fe58f3c87687c62f344791068f461330848a3a23b835684c968d75ecbde06c83ce3f19d798a9db6e798c42a09547af1eb9e6293641132c888aa28a88ee044623b0c380f669ba3ce8bc5e7b06c9ef92a1cbd22a15dfb382a19e3815d8341b9d816f3c17675a5b7b88e90e96d9de7a81a5b5f018a4bd6a7c1b26a55a733718d81684cd2638a9a0950fce4250f4a0303d88ee0858a3a0a6a03e2804a872c88a85105c85a10556cf21696915b0dc8e6db867272f50c322a90c15afc52a6f3409f02788d95aecb36684569b0d7a0255a4cbe2935568713f8eca3468ee121bc86e9a6507f41f90721df549f0f39fc14cdce6a95b4c773318e522b9cc76353493b03e893921bd3362b9886e96487d14cdcdde4cd8f065275337377a69221b8ae61f483c237784521129db69a883ce3c196924cd96be76296832f793e706c8fc524ecbce24e532b5a188912b9cdde9a496ce39f91b2808886e57d96821a9932a1e588769a893e65a686de8e58b8e77e82562b99b5e6d99b795a6d6ce808932a21da6a24f9886e57d96821a98dd65ae821e1b782566db53e780aa6163c193ea99b96994cac86e57d96ce5a086a639fa1f23b68dd62e3932a9a888364f98c2e5ae821e5b082b60aba35e6a79dde1f58c222bc87521ed56c320d9b815aecf065b053e709586de2b99b714cace7e3b68b8e7ec8bb687c8dd657d96821a991b2808838281784421b79f0693ea35e1f587b669c87524f99a9e207932921bc86e9a696ba1ee87c2377a2a69a896ce0e09ee287c8e7e8088b8e2ed8ea2375a05e110a02a94c8e5a0d0872e1ed85421ce8f065a256cf3bc96cd8a9e69a5ae87c2377968220d8f064faa02a527a4ae5b156bb3778ef25ae8dde9a6886e8a99ef697da6a29a796cd9a8cf0655d669f21b9dba9a69ef62d58dd69a7845230c669f377882e21b82562b99b81698c9a669862e72f796b18a9cdde8a996cf3c196cd8a9c86e5ae87c6377a5f68a98f065a6a2e62069d0597dcf065a465cf0c29bb97d2c81a7d256bb973a69a5a493ea0d7a5f65b18dde3bc96ce527830e41a95fa55d8f9a5ae8fb24cda06a0fc969a06ca1165af8aee76d65f780aa6997d8deaa7d8a069877c3ce2a2486f5a08dde9a6886e1f187ba3c1a1dd2b7cbfa2b7601703da0165a361df37788165a493ea527835e87786ae4cda02a5b196ba41a95755aee02a5b1844e8aca2365ae9ece5af61df877a02a5b161df0d7a5f657e486f9a68dde5a0881621b87ce973968a5a4a1de96f9575877d49e2fc83ce5b19f5a6b486ae114933521be69a37787c23c18dde5a293ea80a96c621b8ef25b3486f2ca886e21d969a87795759a6cdde9a4cf0a3c196c950fc31650f99b53cccf32224584f243a3c2613666f5b1a646527666b93a825590dd60a3c29611466ca1a37842231018221465ccca84d4c4b3129bf2178a4361759bda705a66e6ff516b11c816a02b8f113e3ca7a32b82e63628f8d3cac7963b24e4717582be1b74d2f0249ed1312dbf2178a4366f69bfe1598d8690d9bda99a80926fc85e26ff8cae17584ba64ca2021cd9c1e70aa6926e880761d49c0e3838c4a2438e8a4654c4b3a28e0e01d8a7a32b8c4a39189264669a563ca82be0c8838a0554c4b01d8cae7a4919642d8c4a45a8d2d9a4c5d6024a6917a4c0767a46697026a6931d884b99a3c0c20eb81459a2c14a9a1c02a07a418306081e99a0c5821f5590f0b9990d7b4c1767b4666b99a9b0199fe4367084d3333d8d314ccc0864cc667b022a18999dc5d615f86dd4e0c9a20a0938199cdbf21799bd9998e66206b81b654d666f1599e1d99adc2217b9bf1999c5d615986dd998d38a06f92f9997c5de6fc665b17581f5995c44e7c96653)))) (q (q (q (ReplayFast.packedGroup 6 0x1fecd5e19d966278d85a91fdc7fa1fd524b6d5892242b90fe96352476cd9c7a17f9d550bbc2ee0cf48630f8a1910e4c8620e49249218d24600da3de2185bf738da3d122dc92622d5bef2c4a5796fac682950484755f88454d0c66a4d04e8f2c98e8d398c07a39846bb01586b96f7cb4288651ff2f691fd6f1c18a9a641132f3811169ccea669c5ba72caa04d46cce7e46c5b5732ba5956a8c2c694248bb32f88b948ac5e248a590f1d0990d6a7cb2a9115957260a5c5650c58a9525927157992549ec8a249e4a0f2e88a0d633c0869a453271879325628c62a6554197065a3bd35fc19635f567f59f80355a8c6ae1a88ddd4b3de5e31c9eb14b1cbfa788415b28c81594a8cbce83c5293078a40949ee0da00d48bb01e88b949dc84e94f41230db812277a526f01fa16d49aceae5a852678ca9253190886d493c88e79d523b15da185398ccbe398849548cc09623989ce8a3a18948ac64e05a965d10ec5f221b43df94585c20f78439488ce3a978521b70d89aa70b520332ca35947fca328124ef73bd9bee1949bdd3bdc65e1919bf9320d5ca38d95d1306df9e2c49f7500dd94200d49b30878836104414b2f5830e7d995f900dc14a00d8c1a3bd8c8226ca02a47f928a47ace367f54ef70528c8249e814a00d8c1a2d5a6163c18ef5452c6ae28c9a9d3bdd1ea8b99db649d4e872c98a5e2fe88ee8bc4c1b26c920d2e7cb5611540372e7994200d8c8205240370528c1a3a18ef600d4eff2c4a1153bdc34e3c191fe48399a64a28be68728eaa4a74037306804200d8ef621c9f9e842844e0944ef705289b24a74e873068c120db8b9e3bd8efe2d5a0723a14eff3bd994205292c64a44ef73068b9e650814a21c9ef6320cf064a44b9f0528b9e3c192692a9ce6a0d7911d012c89a009804a0ce9dfe2a94c7b992a265306d22226ccf0605243ef85c90e64348bde25c8bfa22aa6366a883ee26c4bcb0f38411218cef249446632188e6e1989d752cbc6ae27f43933c29245052c14a0e4922a2cb844e48c4b2f3bf814a2269ad62e7926e0e4922a0528efe2cb8bca88d92c12f2c04232085ca48e803631e9f26142924e0f88c123128bca6fd9bea19c86466d582aa7014bcb29a92ce2704b2f3bf88a222689da2fa92310e4d21a3068b2e48083563bf889a00988a201283ce2f292c27e38bea6b4a0aa2c689da4ac833e4a8819e0c391920fd9ba63ed89220e44bcb2cb920249e8ef62cb8efe48083ce2f29ff60ff92b2067a1dd306cb2e48084063bf927a486845a0f3889a2288bea276819e3068ef73eb825a4a9924d306c89a0fd92b28e783f12cbcefe0528b9e49b927a8d098a24b092a22cb8a364a6921a2f28c1a452825a3bd9d8a80892653bfd2323bfa61605252a70d583ce8714eff49e814a3bf923147bca7a6ef4eff48692a62f79202226889e80a92b22ca830e3bf8a2a4a88b5225680e20e38f9a3ec9de20fc89a28134eff480a02a4ac830e009804a0cf8bde226889e3bf9ba64a8844e2d4895a48a80e20f3a0753bfd202226802601292b20cf830e6f1414b3bf927a48c91ee480921a009804200da6ba63392a607b92a205281b228c80f668c52cf3aaa2dd3bfd27a01080363bf824e4b3922a11792c247b8a3e0849b514b3d1ee3bf922a49e921a9aea2e64a94eff2e7926e01080363bf92c2094a5ad3bfcb9e49b836e0f8804200d8efe4b3887209484413bfcefe4a662df3bb92cd7fdcbca7fd61df22688a22fb89d9758c5768dd4c6b9a9886d2e7cc6a3c18b9d633c89a009889e00d8b528b79d614b1cefa4b1588f2d68df931ad23249e8b9e31a988e480921a0f4802601098a29ae91ee4a9a6be3a6844a633588f49e8c6a62392b24868bd23a68a5e2fe83d281a8fae449897282992a5623d94282492c131acb9e49e8c6a877988e95f66bf4a991ee2b2922995fcf0648659074868efa487588f623a02a985990695fa6be3c192b19afc3d29919fca4a9a6c648a657f3c19201641e02a9858f062f7990648092b295cc8aa2a0588f0f48bfa009804200da6ba07b8f064a991ee25c8bde06c9a1a5ac8fae3a6922a6339126112814a48080f662363cb2f7a3c93eec97228a8bde78a81be3ee61df2e78f064a85adb1659ccd6b5c1e295f590b3618fb931acc6a2e752731b5886d31acc6a48cd9424b04c6b3c3a5712e7d27a0098c7a31a80364a6990a48c8b9e47a9ad649c814e3538a3a34a80fa6b65ad76b58b9e642a6be226802622780362d4a5be758c1462565ad7488a6be2e791ea49e920e9aea2e649d4b9f642929a65092922e79222985a1de47f4b9f11392324a6889a0098c7a31a8036985a2b288d9ad247f927235381522e78d2a03f9ad54a7ceea4a7590b64291ea75891fe985a6bd758d90a47a929a49e889a8979272650929275892769b1a1de48866c72faa05d758d29a2268c8a31a898e28aa1de488844e6b4928a2e78e5238d9d619b0c44e6b466bf6509291877cb4280a920e4a2830e491884e877491b1f9891a) (ReplayFast.packedGroup 6 0x66347df185886d1bccd5626a8d8d141c6f21418d0e65b852e67b45071bc850e1f785060318a6a65b47df1bc87de7f74a6b14a98b11f7ca6e299996e14b9e0667b46f31bc85a262c876600399a21bc877a647850e14d806606799f668199ee1d4a59e86699ca64099da11d82e605880ae2258a7a3c490a6451477b1208a6e29a8d6a3368c911bccd0e1bc853667b46f362c850e00399a231780861308616343865710e869a37f443b647877a314800e66884821a6819e1cd843a0628ada2f085d61f686427dd8c3a663996e67b84e21238fde3fa8fe23ea8f4a40e865622399d231187f231799ca1bc87766528a6e29a842a2228dda1f7825e09882ae02a98b2679892a0414657120869a2b6819e1909f7666384e2313994a2998f2667486565c1960a0c387c64fc4f272b685d68bd87dd313d98e138869a52b947a195858e1f199d23139949138c5121384c4700399a2120869a2b6877a067864229b8a6a7a1449f148a19110ec77a314843a127996e1758736144848e3f8903a640826a19686c1127c43a1de8c5200399a21a6819e1758d76120873629b8a6a65b998e1908d167dd8c9231199ee1278cd61dc9a063fa99da1e490b67a484fe15698b110ec77a10e4cbb144996d10ec43a65b477b00399a235d848232e87521d9877a3c899ca681991e67b998e11d82e6019852233d8f26640816219680b69378ff64128f16643922e1f684a28b84f27019848235d8cba67b8a6a2998a720628ada2f084b21f6804e64380aa02f905662c90b63d2827e7a4810687199d93c8c5423ca477b1d9875200399a21208d7632e87362ea8ba62018bc23c899ca681991e67b99d2640877a6634f2335d848229b8a6a3458c9212da2e11dec2e61de85228649e2e9514cbb29b8a6a3408cce3244c5717c996d127e3ee1278cba6854c5301a8066645400f00385de067886e164869a1d4862d003c00e6724c4f10a82ae115400f003848a164869a067862e8bc4c4729b8a6a86747df10a8b862b88c2211745a3151956d088c42a116400f17781660888c461688d5e2c090164078f5a177816611c87362998766150991e68180660b9800e676969e26381ca0a199e5003ce0e413889632d8f264558cee00345a316887de15099d23ca99fd311c22216887de1f685de059819e65d879621f8c46194864e660840263c4c47649997a3b0847e164869a29b8a6a30f9982345886e7a1863530fcd5e2c08cf2408908a36d46fb2e9a3b1088c22265b44e31489979088c5a21f787da17781661cd8766647998e68182e619182221dda5463c88ffe406965e2c09a0267d99fe3118de6138852267b4223663864667485de05986fa2c090164078f1e3daa07262c994a02185720eea26e640887a09a80b608846fb674847a29b8a6a67fa2f212d9f4221f45af12d886d168c5de05986fa16b996e1d9991e6639a06191990e79b85a116bc5de059873601a85ae0b9991d1bec6fa17781661cd991e01982e616b996d30ecd169089e5d16bcc3a30f85ad1bed91e177816611c80660b986fa4158f2240685ae1688c521928f2602aa4b61e599d11bec2e601985de05984721cd86fa1bc8c5631385ae4058012150877602a84f98e7c4b221b62f3177886d2c0c6522c062df0218572941619b2e88a662e1a19942ad0aa34d628f128886d89bc2ae88961df15da519872caf62b88965871c90e3e4619b278969d864ccf693760f3022a43982acca6146a0a9836c54e79760ab33d8d3581cc65e9075f77340a071302df76302607737a8ed581cca6e29a8cc28664a5302b827204148b301f8a6a29c81768fd480322c8802294524b09d9249813cbee278524b2679249812e42a36e5ff727c98c363090023da82297eedcf66c685ee72f5fa733c805e14c892a89b9d6d4cbd32e6065f8f12d863d7ddceea60f5c2f02f9aa164acb227ee58bb3c295ed302d89a62e984100cc2b610a845610a82b630280321174c0b10a82b664a8c0a1179c2e2d58c222e28b8e61c8ed6284a5b55aaca465aa5d773c2985561ccb0a3b48a155dfce7a39c9e85588cb8a28553832489381282cc0a2bd8a0a2ee532f3c1987149ec18a092479f3c18ef25df403380a842a222879e22182b649e803264a8c0a0f087c21ef8c221b78e5a2e18b8a49aa5b68ce80d6284824a37d803e7a1403364a82b61a6842a205820237b9d7600c8456117a3de80a98fe22285821ef9f76224909a3df8f06588976a5db9352291932d7ddcd2616087be587975a5d49e8e4d3893a5d35f6760c9ef73ba983579dcef24e65e373ba9819788d86e77fcf066045d774538aea76d845d00cc73610a82b664a8dee37c9d7600c86de7cea51a115845e2d58c222e2a4ea05d818a18f5deb390954975de02a1174d836058f02604403349e8d3e3518e5a00c887a221a3962eb9eae00fa4e900cd27a360824a93a80322609d75360c03e062818e3ac8d8275ddfa6324926a2225c2f2e182b610a84561179c072d58c216fec87a8e58885)) (q (ReplayFast.packedGroup 6 0x910889a395df3e8a04ddb0d09dea97394412cdcdda3969d2a3909dea395a5d51decf062be8aaa2cd877a3d68dda55295ea395d692510477b3b38f0a3c18afa3aa8ea23b988761128e561c997ea1de97353b9cafa3c18f0a2cd8ea22e38ee634f98813b9cafa0ec8afa1148b563aa8f063c28aca3b98b363a88b8e3fd95ea3fad3728f79db661da2e64884ee72be8ea22e38ee63968d3e3968dda3d6c8761f34ee72cd8f062be8ee63d687ce21d845a80a95e93d6c4061168c527ae9bc2552830a5104ee73aa8b363c28f062be8ea22e38aca2f88ee60ec8ff6620a6162d5a3de4dc9db661d96b261a4ee73c28ea22e38d3e3a7d88211295e92cdcf0a3c18afa3aa8a763908e5a2cd8aca0c683b26f04e5721d844a5ed4acb53e95521128b56114a3de51b9db64be95422b295352cdca760d09bc20c6a23d0d2e07a0d29d992becf062aa8b362be8bb66708b8e1f39fc630ecf0a5544afb3aa8ea22ed99c21c98ea63a48b8e3c28f061f3a0b23b39fc65cd97ea5eda14a7e89d0e2be907d2cdcf062aa8b3630e8f0a57b8f124f49ad20d08ee530ecf0a2f88ea23a48b8e3c183ce5a49c123b39c2630ea41a39594466208ff60bd97360fe8fae09690763a7a1a5395cf126b4944130eceaa5fa8f125044b372e38f0a30b9019138c4e27294aab2ed8f5a2aa99c23fa8e5630e8aaa3aa90822088f063ff9f962cd9ad25fa50833aa8bb63d68aaa6708f06413d5b6207958d3ffc83620893ed3faceaa3fa945a20794513faceaa20d882252a4c3b2ed8f5a2aa99c23958eaa0d08fea3968c393facfea3b993ce208940d3b9c30a6e84c3b3909bc20c683164ea88224e74aab2058f5a39f8ee60e08bb61108ffe3958eaa3a88ea62aaa36e1ed8542153a52a31484660a98cb92aac8163d68e7e3b983829098bb61108ffe3958ea22e38c3a7b28aea2d184660ad967e7ab904e8478dfe2aa9f81413cea22e39f422aa8e0930ecf5a3b983822058bb61108ffe39f8eaa3968c3a76a90b6375908294c82b641350b7205a1f1420ce3a390a49e207973130ecc3a1ed501f2d19ec93b9cffe395845a1158eaa3b98b46396901e22386da73f4ee73958ee5413c88e73f501f38ea5d6208a49d3ffce561f5490b34489093fad4f62089469348cbb60e0844239f8d21395cea22e38e560ec8fea3ff8ff63969bc2407904e415cf0657a504f1128f0a3c19881407cf0a0c6901e412cf0651b501f112901b3c195513ffce4238e8ea20ec8b8e3fda5d61128f0a6204feb3aa8ea239583b22e388223fd8fea38ea49d3fac8223aa8ea239583b22e38ff63969bc23fa831a3c194f93faceaa3c197e5395cf5a3aa8ea22e38fea3c187c258b8ffe70a8e5a3959f863318ff66f69c1e0ed85326954fff38aa49e2d38ff62a6a36e99b4feb2ed8f5a6708eaa3a88b8e2088fea8db8ff6396a5d670a4ff72d39ec93fac8222ed8f5a670837239f88162e98b8e30387b61f08fea70a8e5a2d39eb53face2a975a2062d38ffa2a64f5b2058eaa3a88bb61c98f5a3fa9f4a3ff87ce82c8ff53ffceaa3a887262058fea7d28ffe3c28f065ed4fff3aa8ea21c988163fa9f4a3d687ce1128ff73c195a93facfea3d68eaa2ed8ff63c195b53fdc8161f384370db844a10d4feb3aa8f0a3eacf065fa4f5b3aa91293c9cb8e7ec4f132e39fc53b9cee61164e9f1a087ed383c6721a09cad376e02a1164d3f0f083b27b24d231eda35e87c4cbb18b8cab2ac886d316ccda7f34c5718c91a221b4c5380a8341313d07a97f477b1b9877a7434c4720aa5a530ec5421ce4afb1a286766dfa52a730477b20686e6741842a6df866a1a088921f89076423465719d87ed141da9a1499cf1138c532711446f25d9a86827443b32c9e1a36341cb3a683d242087ed003c1ca138869a067925210e8ba62be8ed61cd846e0728c5213885061238fe240e8fde3ea800e668877a223991e67f99d26528c3a195990130ede0210a87da1fc888a96299c91dec73611b81ca31484e2141848e3f8903a10e800e6688e9e67f990249386ca674826209f98b26f199491bcc3ba055465709a866a1b04507072996d138cc56072c1ca10e800e6688af62be84e219585d61418cda1de84c24148d21195c00e668846e13895f618581ca19544e312884e221b850717e99f5138c1ca10e800e6688af62be877a1508d21072c19e2e184e22e8a19a279846e29981ca15e98f617599f664799da26a8506594830e65283ba4f641cb06784e2866846e10e81c9141d4821289499072d9f662c991e67f99da17e827e0158cae26a86f245e917e42b8f463d6914607281ce002830e04044e3333800e668819e2e88b8635a877a1858d3e7878c3911bc00e66884e211b87de32e850511bc506144996e141846e10e819e64799f667f87521d98d5633fa19a6729a066768e0e32a8a7a2258c5a42d9145138c5fa67d85d6141851e144850e00399a22998a6a138989e8cd8cc235a819e2e88b8630ec9da3694a6b8bf98b1141c506) (ReplayFast.packedGroup 6 0x17f9b2d59ecb56112836e0f24a0b2fa9fe10cec0d62bd8bba282a5d9011c04600883b20ce5677374a4550c5c09294641a706983164eb5667599967a3c38efa59d56b31459a995a2cb92203565f71f9cfe17c9b39573d5ce71b4ae73198ae51b1c65a1b1a191594c05e57f562f005802a07e55ff02c8cf689455f76d69c561939c51576dcda19a9b6951ac8a251a4f6b3da9041573dcce1769ced565dbda6fc85da6ff558b22788a2285803555fc57664c4e27389886d55ec70e1f354f71c29e714fbc17e4fb45cf05f85cd535ca16526cada35f8a19522cbce64a54833808d02382546b2278a1a00d545b00f995d509cbfa8e1540f73f9b3a1779cdd4ffc2d22f08e01389dfba38993fe1779b314ffdcd6389c5fa1789b151ecc65a722471b3238e76013871a389434700880460d147ab1ec87aa38995fd4fbc07e07e53e3170a51606484314f6cd063534c7f0f5a3fa4f847271c9872231f803a17353cf025a5994eac69a0a282726ba539f70f9c322479c35497cc5e7c6525b7ba956d493c03a8c8522f0d7a05548ac70e38952232e38ed5486d1be3af51d35228f0a51e517f3aa999945ecda26b581e24a4863a3e4a316813515794ca495451e5ee56a881a56d43eb1728d7e82b83ea2ee484755f8846451884221695b1451e48a569512b664844142dd9227d49eb9420ddd669b507f2cf90c63e7a101218c87221850670628251407d01e09e828a68d501f69482766d2501b7009a5a09f9b09404cdee2594fff3ff883a20f95893ffd71e20d95d93fdccda18893321888f92787856e2594feb329853275b4f5b1e584f93b9c2aa89f4ea75cc971a4d294c64fda61e5bc4e57120a4ba65c4e3b4869b09348c5e209c864e48a90121b04b1f3939f71244d9f22448b1e2ca944533edc222fdceba70a4b376b08eba6ae4a9b9609c0d23fcea23a98e55234e16e005a27d231cfae2afa619138c84e92b439736881e227843330f49efe868430b1389a790bacb1e7f041a70c6830a508404b23181a623f88d20128ee60c294263c09429012c1a6231833223f8a9a0128b4a2ba88d22eb8ee60e5983a50a980233e8a3686f9825012c8d206988c60cc88fe2a683d22f88ea22ed8b8e3039eca8ad804a0bd83fa3eb8fb60968f9e3b9839660e942a5ae97a239f970e84995d267088768f383821108d221199f423738dd60ad9eae77e82e90e5c8c62f883320f483fa3ed8f9e4198eaa0698bb638e8f0250983968f69bde0d395ce1d3979e67088768f3844212284662f082a60ada5f1234c1a6231833223f8a9a3a88eaa2e38ff62d3a36e2344a9b7a38ee62a5a4b22c78b2660e4a9760b89973c09831234cb8e3aa8ea2069833223f8f5a3b988d238a8a9a34f8e2a88187c23fe48d306988fe23183323ff983a2fd8be20f48b8e3a88ff60bd83fa3f091d23eb8e923af8fea2a58b366519c16449899623498153ffcbe20f48b8e3a88ff60bd83fa3b98fc24748fae3a48e3a3c08ebe3fa8a9634f83d23a499466539c1644989962349dfd3facea22e38d3e70a4f5b1c98f5a7a38e5a7448fea3c0975e1b9979d3fad7621b997a13d6c7263fd8ee63d686e60ec9c0d3d6d79e3c4cf025e84ee75d88f025d74b372e38ea234f48ff23183320f481a62e388fe3b98c222c68b467f094220d0830a2cd4ee75d893fa7f2a02a5d648ff2e39c050ccc8c62f881a63aa8b8e5f48f025f3a3de5f183322d58c2a7779db656c935e5ac97c10ccc1a63aa88c65d197d23c097ce2e39fb25ef8ea2502a3da56ca05e4d780f60cc88fe5f248c7069951623193ae2e38ee63c08c225444ee75458b56376cf025444d233aa81a63a98bb6116846621d8382348844276a82a694a82b6007a29297c48c723181a653448c7231838a0699512376838a0d08b360c5c3165434ddb3a88b8e23f48c70698f0254542eb3178ba62e3a2a22a6802e0ba88c685f4b373969e8e6f04afb007814d2aac19e91d48ff314901d1dec69a79441a70698b8e7018aa9069c7ce1de8bb606999c221d83821108f0623f8aaa11393525b68eaa5d28ea61ab881e94a9cc673985965a286d21f54aab3c1877a2b248ff2ed99c21128ac9069c77a069889b3c194d5069caaa226877a3c1959e0698fca23f93fe3c2977a3c484524d4a1a25b641a72f88ea22e38fb27da82f606993fe92b97767b28b462b2cf0a5de41a72f88fb27da82f63a483d241e925a4978ea22e38ff65dd8a5e3c2977a5b68b5676da3de7ec9f465db977206997692aaceaa1de8aa9226ceaa1de88992aacf065d2489b22688362079595226d57a20896d11decafa22683b23aa8afa3c18f0a2268aca1de8aaa3a88b8e3fd9bba396831a74a98823a78b561148fe9226c77a3c28f062aa8ea22e38b366ee8dda2269d2a4078e59376d5520c294452cdceaa1de8aaa3c187ce87c8afa2cd8bb60e084422f08e7e3c28ea28db8c5234887b611986da15082a618b8ab25b2489b3a88ea62e38e2a3908eba7488dda7ae99222d1a036))) (q (q (ReplayFast.packedGroup 6 0x3e7882a66a8fb2425a63a55d88921f883f21a6956a06784a218b85ba1e19fb68744b2f883914692b8b5d231e49a92b48132ca89122f58a5e8f7881223197865b997ae0f4a06a2a08dae3eb88a641d8bfa3a6a0be449886e25b89724aa97a9231c30e2ca835e8869b663e796f2425882a22486ae4d8844e8aca2360c38b2a0d7a21a6d98f9a5f797da7789a6d204c9128f78efe8458aba1138aee36a9db620496e65eb935a2cb97a9204c9128f78efe113887200d8eaa0f888128458aee76d8e7a39c8aae0c38b2a29da0468868e2a3e68fb20fca66221ba3667a190668c388c53ddc6d21e149133dd891244790592d7db6656d49132d78dde2448f75377ce7e21d83823b68bb66708dde1104b5f3dd8b5e417911f8088f0a5faa64657b505f2d7905b3c2905a5ed4b5f2d78f773c294452d7cb5e21c88763dd4b5f3038a762448e7e0e0a3ce7b8a64e909a5763738ba62ed9f8211984422d782ae3508e0a335895d244c9123ddcf0a5fa9f625ed491329d89128458aba3bf8aae2bb8b0a3998dd611982ae3c29d720c38a5e5ed987a0d7a21a3dd8f96229911e25688ee615505b41a95ed2d7cb5e8f54f772f595fa7c49ba53ccc5ca00684c138cc0be4194ddf0ad846536bc81e20696e52dfcefe11982b62ab4ac310a82dd2afdb6e7de9cbd2aec87276e4aaf84588722c4a1092aac07e6ed81ed2a5c21693b48f318c831618e48c76f08eba6ef47e3886a00e71643670f38365135e326315436780e88c67c34207455967903ac04a7b840bb0d984d608180ea23c80b91dfc77e19187e11d2c6e675f874a4178abe2ae9d812a2cb9210c4a63085881a3cca63d052c3560f38149265e0427da459b26c83075098fc90bec306167830616694420be973257a88365da825a4238996298a02298e96c63aa8fd243b8fca3ec83560f392b24aba3de61d96ce0878be24ca83fe1a686ae64a819e4dc84a218b92921e185ba5b49fb625ca4c67f68daa28a8a0661488ea04f9495298c30616783065f982fa510859a57a89965cc976a3f38f9e3f2907a3ec88360f38be25a48e9a766a0be87f97761fb86e25b1819e16497328f7987608791c20d588364ac92ae4ca869a64a84a218d87862ab8d8692aa44d265c30645782f91e1cd9e3518e09166c2fa16683065cc859e3bc988621ca3de3bfa11676e98762bb844e36a9db64dc8b2e5b446ef352813e525896a163459b0be830651097e6166859d192c1b2980459f2659881166d7323bc98868f7987620783d22f88e9a16693721ab821616796d2686a01a801459f8f7987608583d22faa0a661480f623b8a3a0a68f723dd90764388fb282f89fa87f96c625b8aa9166e3de61d8bfa1138c32817a2b288d8af22e498525b4843223b897228a820227e995a44c44db03d8a3a0a643073c182fb60c970619295ca0be9ef62a594220d583ce2d0a3de808981e5e692a6087885a39a8fca3f3a01e2a2840a3ec913e41c96420bd81a6038878a1e1975a13386e20c196d21369e2a37744db1b484a21639a121dc43078f7981e8299db65fe8aee2db8daa93142fb5c197ca3ba983650895ca8498fce41c8fca41e8fb221383ce300928649f8be28f68f023a6a1fe81ea0be76687ee60b819e0c182fa3778592167859a8f7981e08784da1dd86ee5b4a23619584551bbcfd243b8fca4708fda25c8b7e2b08a6227e8a061bd89a636b905a38c8ebd195c6d68299ad6368990d136d7ca57283565c1928649f928a4a0887a5e688fe39a86ee32584d9192c64a2a544db210878a13584da830464b7d9970660c928a4a094228f7981e19288723bfa02276ea10645f844e5e68daa2bb937276d82165b4966a27f97fa1a699765a8464b5f283d27d9a3de607970660c94222f88e9a44b937208586565e6838221da3ce7b88daa3718b8e2ed9fb211097fa94aa4fa03d8a3a98f90f63e19a926b2864a0a646578f7981e08583d20d78e6a210966a5fea0a65b48a326868fae41b90764b186561e2566b2fe8b4288a8a3a23b8f96438a2aa2a9512f5f28e9a8f7981e2fe98325088b42113a05e8aca2367cd97fa5b4979a23b897228a835e39a99e244b4aaf4708bfa4ab8e063808d863308da23658ebe5b49fb638a89723b59f7e4489eae9208aae59aa37e614515f3bc988538cce3245759d3085a63d666c3d20ff4c7b21c8c79663c51271b59838b0863165eca326e759773678d423825973005a629657ca16653cbae2ec8805652c21223b8a3a85d53cf38289d64f389e123fc8fe666429f0fca01a0a7591736886d66b581e2111991618e59472e38bae276592b59a86a65cc517b36886d6078980e45e863a04da38a2f082d1645c2de0b5a3362f08dfd643cf9218d58f341d9fa1629c3d28fa4f8b21d88fe7b843233e28321627cd926294d1335d8d12378580f6b58ffa4a44a2728980355dac35620d840d5b3d7765ec954a57a96ce5cc571f948a3655c6c1ae0fc49973c289953bfcefe7e756d36038f0661a56bb7539c72) (ReplayFast.packedGroup 6 0x4b29db62ba8ae22fa8bd62b2987e453a462282897637488a63ab989e6e9848a2784acb03d830e23b8a3a833829e229819e06b89de2a3cda221b42eb1f8a2b2113a2360baa61630c8b1a3bc81722f597ee512932e95c985d0bac7e2113a2368aca6569858ef205c944a4cb985e0ba97b924ccb2228a89312a1cbea91d4a83291a239298cbfa85849b325b89d5244e6ae5cd48132d6a3c51f8c172626477f17f9b011d3c6d221b474b3bc8f0a61646ef6b5886d195d0820fc464b74f9c6e1469ca1122d11a067a4fd11bcf9227743672fa846d0d6cb167ba90850bac35e7b341730ba81722d59db68f7a616192835a122804a29d86ee19583ce1d2a03a39f8fae3b6874e09688160d9465719593050d9df5e6a383651d3c48a90696f11d2cbf20d6848a97b97420d946ef29d864a0d68e5a0ba81721128e4270a464b0d6848a05c82ea2d58bd6297974a0f486ee4d4a3de76d9772192976d122c74a1bb81720ba853a2d5a3de76da0221d38bf2122474f4c195aa578958e577882a1ab82162248f82801474b1bb81720ba853a2d5835a56793520f3a3de76da0225dc972a5b6a49a452976d1bbc17298582e9136c8ee28a90e283743337da8fae41b90761df42eb0d68bd61bb83520ba874a2b2831a62ea5668088332136474b0d6804a7b882eb0d682ea3c286ee0d4835a012a5661ab8aca0c68a763968bd65ed882a39088921d290921368fb24189de231e88720fc874e2a18a8e8cb9cb606b81b21348e611bbc35a1bb87e262e8aca808a41a13647e30d680e91bbc35a1bb82eb62e83ce2b28bf20ba97b51bbc1720d6844629d8e5a70a8f0a39097790d6c1721ef8359086d73661e85961a78219166c9b261e44db3c297e90d6c1720d68b562f58a5e13686ee5e183d23a6a3de9859db65eb935a16697a91bbc35a13686ee1f889122048a6275ea3de1954a634c193620f39d8a3a6a3de3f294264e348130d689124518bd6577938a5f79d8a8f78fca09698663ec908e08498a621b825621e97261ab9c5a2049b71244e18205c47e396f81711bbc6ee0d644db05c835a14e8b561f884da56a47e305c853a2d586ee1f8817214e86ee2f58b560f39d8a3f2825a3ec908e0ff9db6998886e24481b24d29c5a1f1931d244d38a5c9a3de1ab820e71682566db88131b496591f8d58e4c1a3de76d825657895de08586f728c9b891bbe61605c46b72c8a3f1195cbd629795b657895de0f4864b3a6859b2fea5f914ec44a82144db8f7a61676d848b5eb935a8b997a90d6cf0a5ed835a57b9d8a096908e05c83ef0fb97350fec64a61b435b05c8c0e2f5835a0fe8f0a95da5664ae97b65fa83d23a6847613696ca1668352195967271684d2980908e425819e06c9076402986e1fb8da216486b6122876612d853a33e88fe099842a0f099028d29b611add6ca61b8da218f46571f18171166d7ea0f492ba05c8a7611199161b5910a61b987a50990920fbdc5a0fb44db0f48c4e82f44af23b8a2a68344775cd86a60fb43fb36b978620a96f10fbc7c659c437f5ed881a5fa435b05c8eaa21c83e20df87c63c2a5665ed8c4659c43533c293950d2c34a1ab86b6585434b4d286a64c7417305c834a4f48c021bb94122f589124fd881e0f48a5e3a6a3de50e89b21668fca50d8fb241e91222fa83fe82f896e067a4764fa434b05c86ee50484ae2448e9a21d93f6207a3de0fb9ee250e92da2e39fb250c8a3a746417312b8a7605c86ee03a83fa3eb8fb6096910e6a78656977417312b89128f7a02205c8bd629783fa3eb8fb6096907644386566e995b6563904e57888a60f48e9a86c8bfa55d912625b89724aa95dd05cc9128f784ae808a64e113a3ce36a9ee22e39fb221d83822ed84420808e921cd87760c38b2a2f58a762978ea613683d281a8a826d9a0622078b823eb88962b483520d680620d28e2e41d912611d86f61fb817280b44db4d897da5f886ae98fa03e13646ef80884ad195e6465da96f10fec30e2f5a06a0fe83ce56d462f113a64d12bc7ce18b94061f893d27628fca41e8fb220b83ce244a3de50e8bfa2f58a762979f020ff82f606786ee12b94123a69d9a31f942644886e2164943625b86562faa0a627693ea3e49eda8d144af244862e50187e24f486ee762825a4238fd243b8fca3ec83ce8f7943a4fd821e71684ae4f746ef4f4a3de50e84564b6a2368b9943512bcbd60ff819e8f7943a29d86da12b943678a93ea128864261386ee50c44af1b6a3de50e8c0e2faa0a676d94322b88aee23ba4c68418daa281896e1fda14e91d84ae2ac93e91f8c9124fd881250483d28f7943a2fe8bd62978e9a0fb92da1f8a3de50e82161ab8812504a0a688d9db650c8aee28e8a6236a8ee2231c42a6e243ef8f7943a113a05e8ac8c3288d8b8e50c8aee50d8ed628a8daa0fb48138f7943a3bfa1162ae844e2bb8daa4b69db61ab89fe50d47e397e943518bc9122048b2e18b88c656a462f8f780363aa830e2ca906a811a21a489958e38a8f9a)) (q (ReplayFast.packedGroup 5 0x11dc21e25c859e6158d4a8e08e0623a8475167c9721f841d704d92ba4b08bee0758da289e82d275d89e2380987a08088ee25b847736a8a050fbcf0a049847657b87be5ed9d8a096908e0fb44b705c859d11dc4763b08c0911dcf0a049817262092c24ae988a2d3833621ca5c24e58aba45f973611d8daa3758e4e61e8aa227f986d12ccdaa38041276268f0a04943971b687d1049c12657b94465cd976a096908e20d8892511812657b83965cd86a659c88365a487ba5de439704995ee5ed882e762825a42388920e593960ffc6ae5cd43975ed812657b9d8a096908e20b88925cd86a659c812657b94461169d8a096908e20b88921a68fce3e78fca3ec83560f38be22848a260ff41270e581265cd8dde21d84b25fa881e73944b380881250e5c1265cd88761e1412751181720be97b60d7973620a812611993963bf86ae5fa83d222490924258fb23e79a1a5a3986e615a40e7bc41271f397b622797ea5cd882a04988924248fb242390760f492ba4b08be23a6a0be766a07a87f87ee21b86e20bd819e16486d6834839623f84b608d822e08f842a013987a64e84b22988636368986d12dd0963e794465ed835e0b48a121f4439736784b5049d7361a7886e1a996721a6889e5fa97b620a94460d792ba4b0878622882f60e5823608b842a0498f963eb8a1287f8a2706782dd049c69a41d9d9a1b8a0d277981260b743973a68be21a7886e1a996721a683d220a94460d781720be83963e58fae87f819e0b48a13038813e0e78b3e75d439741b90761fb86461e28ace2b1912625b84ee61e8a6261b8bee0e548a33a68be20f4882a7da8fae3ed906e41d8f9e1fba21a191a0091e1c69a4ae92c21e188fd227d7b65cd882a4ae92c221c8b7e45f9ce61e1c6a61a796721e1886d1b9d2ba4b08122205836e7cc8b4e0cd83ca7669fbe1b8a4f1122c89e2288a250ccc6e620783321224a0b0db84462d8459b57b859a5cd49977a091411f8ca2a5ab44b712d86351e7e532763465736c8a95122c81a22489964238b6663c42eb0358a1241941733bc87e21228b5676d817298582ea2f595f24e6973e4cb83ce4f99f5d122cef20ba817257c814a51242eb3bc87e296f82ea05c939a5cf86ae12297ee2078bc6512448b3bc87e205c848a96f9449122c30e0ba81724e6848a4cb81b21f883f21958fb66178f9e4439fb27aa99b65ee879e21a86fe7f4448b0ba83e21f88bea30a8ef21f8a6ba05c944a4e6973e1ab830e829985e) (ReplayFast.packedGroup 4 0x48977a086837e0a3907a4248911086c04a0758f0a2f897ea0f481726208122086999a6299a1a06796ca61b8bee91f433330281d63c297ea3a6817262081260cd977a2f882f67da8fae41d828e01282190a3c1d63c297ea5ed837e7e8421b3eb825a0758f0a5fa83d204897367d79ee262e41234e5833204981d605c98825fa828e04895ee5cd881e0f48b4e2998c0a39f8dfa01288ea3b691ae6fe987a1668daa0878fca3f4821a85d8fb243b96ca87f8a0645e899261b433304987be0a341234ae92c2111812221d8c090a3c1d65fa973604997b60a395ee762825a4239c5a59c97b61fa87c65de428f5cd8be25ed812605c98822d381d65fa828e5de8a0a0bd83310a3c12611181d65fa817262086e61f1907a59c909271641d7075a02230241d73bc8f0a0a381d65ed939657b882e0f383fe7d6428f075983e3c28c7a080812612d8b4e0fb97b64e5973620a86ae224909a3df833a61b81b2801828e0a5987a0388a46615a2d21f2433b8218eaa0f8836e3048b4e2998bee0ce8b1639c8d3d075cf0a04984b62d392c24ae988a5eda5c257b83ce762882e7d68fd2096869a43b908e5cda63a1a996ca59c863661e847661b81e20754637375a4c65df8e01))))) (q (q (ReplayFast.packedGroup 3 0x5c80ba068821a5b497b20be8c163a7845275e9371086e1820be41d75ca958e08595e106ae03e99041a302e817204982fa2d581a276d9869068c1a2049817202e82fa57a9f0645741a305c81265cc83ce06893725a09f5d068c17204982fa98580b9049e02a02e412336c99d102ecc0a3c297363c281221ab81260cc9856075828e0df97ea2f897b6086873605c92be4ad838a0ce9f6a66681aa0688892423909e41d80ba76686ea0c8433b3c281d6048828e0df86ae81043333c281d60a3837e0cc8be25fa83d204881726209ef20fe428f08687be049421b0758f0a5fa8e9a) (ReplayFast.packedGroup 2 0x6e944770189b55111c0d293043ff2e58a0d0fecdce3718dd600d8c910fbc98e613437f29da6110cecb422a943331a096290c8c0e2712428f28aa209086e1f6974827297d41a32f98b46190863205fa2b905cce822c28e76844412743b859d02ecf0605c812606880ba96482f9068c126)) (ReplayFast.packedGroup 0 0x1b8c05e3fa46373ab922918cc2a249b459b0ab9bc512dcbd6)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,14524141822477),(4,7154040715702963204),(12,25682068111),(13,105667),(17,24202003093),(18,66975412),(39,14595962014357),(46,33309),(51,4439367835581750919),(58,34273585311),(67,10736186664427529),(68,4088545417140809),(72,11760318273576465),(73,29216401035790),(82,11416648217),(85,13766483845257),(86,1425851493430864913),(91,114357),(92,8706235780656802),(94,14039614823044),(96,2309849960698871880324),(101,27702433451),(104,2180776548676056467600),(105,14588946967061),(106,6037608085953190924),(114,868657186339310818333),(117,14177450074639),(124,7262022546824845),(125,27425579149),(127,4511425704497862283),(129,1064491530827710284766856),(134,6203463699599377),(136,15418840658063),(149,27690344591),(150,211743),(163,4263160801694220),(167,1442842726172465160),(184,4602484093718705294),(186,16450709168271),(187,14592593963652),(188,6592073953781907),(190,28494047261),(193,10106309994912282),(194,8174203805127206),(197,16035841395341),(199,203411527983025379720301572),(200,8174203790447113),(202,7442766773364734481),(204,12885122160547343),(206,7444210364093853209),(208,28501422229),(209,28501427861),(210,11564230935089),(212,15412521632272),(214,4439367835573112470),(217,4259435575464794824),(222,12599998097555),(223,3680572646977970700),(225,2273369746538226602631),(227,37587527688),(228,99886),(229,24474103953),(230,572496795310984970644500),(232,31854777994),(246,11016496293518),(247,6697835649908895),(249,25146241683),(250,4511848055746156715),(251,8353276143376969),(252,38125447180),(253,9998206727893516),(254,17556010027170),(255,32131618447),(256,32125832847),(258,3098358543817736),(259,19662099986966),(260,19662099985422),(261,19664387989023),(262,10066998415078414),(268,11016497343630),(269,15487425393817),(270,1967304210646059524),(271,8952316862214798),(272,13078081645710),(273,25679448719),(283,8318107909180044),(285,22279761463817),(290,62490254),(291,10277415978813956),(292,15348110280749),(293,20075359784997),(294,10280715587439108),(295,20217631886863),(299,3665026476184084),(300,61956207),(301,23376048437785),(302,12392635386500),(303,16310720352421),(304,15691170269828),(305,15692244011652),(306,16310720350852),(309,16249252307108),(310,28391767314958),(311,10347922430381574),(312,2994732393052697),(313,10351220965264902),(314,10351222039006726),(315,34279888014),(318,24471752326),(319,30917873831),(320,30914203270),(321,8174887218729511),(322,30917873286),(334,17553714658969),(358,13148413566601),(359,22962928652814),(360,30913940105),(361,10492235614279183),(362,10492233332577802),(363,30783392300),(364,10492234943714826),(368,25009673866),(369,16105367230119),(370,31452124810),(371,16105367230093),(372,31455794826),(395,17553713610385),(396,23123008137),(397,16937804199605),(402,15965241778217),(405,2787748967574243398161),(408,4476813809827357),(420,2784039555587615),(429,1533938090377750545),(430,9291426235685385),(433,1893767015942594575),(435,8315973302297228),(440,20080191621641),(443,27566088748),(444,13766486204553),(445,9768789090830),(446,66968787),(448,2183407246257721926),(449,17212682104501),(454,2310247085608601717892),(456,12806297577106),(457,6556824359491755),(458,17556665624210),(459,16655125145234),(460,16174089332370),(462,16791486146613),(463,12116950012453),(465,12116951121961),(466,17484864327745),(467,46486060),(470,32122162822),(471,16861822276773),(474,14591108349992),(478,32004692529),(479,11013935356453),(480,29975465615),(487,14181755332240),(490,1182846347077307508543655),(491,1206513735508808806535335),(492,5992757277250575),(503,31854512684),(505,30254925972),(509,4006951489216804523),(510,2001149307240846345),(511,25550480554),(512,923799119578130554884),(516,27835847321),(529,25012288575),(536,34274632863),(539,88108),(550,24176257052),(556,14521590422153),(557,5840366359381545476),(558,22276404709925),(559,14175577119369),(561,13147070832654),(562,19662508932622),(564,14179335478925),(565,15696548434117),(566,14595962014340),(567,15695473642116),(568,15696547383940),(569,31865277069),(572,4259608400108016808),(574,8142873914863257),(575,17554119163042),(578,16451656322694),(581,15696548432533),(582,15490522110117),(588,2996110820121608),(590,2093335253306593809),(591,4439755275991616150),(593,12186336434820),(599,31191304328),(602,27030023335),(610,1182753896725525078029453),(613,2143413593526634614825),(614,3848347209169083053069),(620,16247378249803),(622,2093475991198667276),(623,4511953607518947994),(624,4511953607518925965),(631,31729223820),(634,23801450149),(637,2292126543291641391),(638,11757088458443790),(640,1984368424414622225),(641,11759150042745870),(645,31998186694),(646,27836124302),(647,31998186638),(648,31998184590),(660,4758337853920645636),(664,7444245411029359130),(666,8353219124218376),(671,11970670340647492),(672,1533938092928676369),(673,15489449941644),(674,15208520952974),(675,62233132),(678,13080635981883),(679,15146924716692),(682,7191378387868297),(683,34274623118),(684,12117487982637),(686,34288006815),(687,8385998039310383),(688,3446953510694623368),(693,7448935515048132113),(694,32123213455),(695,1118156606040701152273),(697,32676090024),(702,7048439057683078),(704,10492577332614666),(711,8072368540183188),(716,32124522121),(717,32811061256),(730,2309849961116699009165),(731,1356409523169436475604502),(732,1018473647945519507741355025),(734,31721578089),(735,8987433190637208),(742,27835048587),(743,15491049798800),(752,32126883471),(754,19662099986958),(765,64045165),(767,13449173917031486),(770,130272),(774,17555459489951),(776,59095256),(777,30256771232),(778,30256742041),(779,59095200),(780,59093152),(781,25028546304044),(782,30096261660),(783,1164148172610763511306),(786,22859012653),(788,30246252693),(789,31721608356),(790,8354456611933320),(794,16240926607520),(797,16867600208040),(798,8987433185910926),(800,14589766172702),(801,31585291913),(810,12117758003340),(814,23666968716),(830,64084128),(833,8213862748890262),(836,17486879231659),(840,3838469593898505),(843,12186476158605),(844,2165429058339360262),(859,8425243860378778),(862,33737496747),(863,53303467),(864,30118287424),(879,25168269057070),(880,4582913866894942735),(886,30096523292),(899,16377527948815),(905,16241464005772),(908,14179201261193),(910,8317002341982285),(913,12185932993069),(917,310080955790626680631388362378),(918,64334004),(920,2678969353654309),(929,1118157802722487996950),(931,25854794584149),(940,8847113526539938),(941,34157218490),(946,32125833383),(949,34291182830),(950,34291182782),(951,34291178686),(952,34290130110),(953,14180006304390),(957,8385585190298159),(959,34274623647),(964,24453087286),(965,7081983121665035268),(966,287725295520453184274290485782),(967,203559),(968,32128192165),(969,65913545),(970,32128192679),(971,208749),(972,8248834239844517),(973,221977),(974,7588219999861902358),(977,203529),(978,207625),(980,201485),(981,150285),(982,25679711878),(983,199439),(986,156431),(989,60119721),(991,217873),(993,221969),(994,8987709009642655),(995,553523470874360902855172),(996,28506688165),(999,215833),(1001,219929),(1002,15418152485434),(1004,213789),(1006,1948339905628486170),(1007,219933),(1008,221981),(1009,19734845469708),(1013,4582205921134403103),(1014,221983),(1016,201509),(1017,203557),(1020,5316783586016496644),(1021,4277026866274329253),(1022,26488164517),(1023,8950595631219263),(1027,199467),(1028,8423935365964424),(1030,6203463430086673),(1031,6203463698522641),(1035,1107140656280644398957722),(1036,221999),(1041,66617390),(1042,21223455772),(1044,11842745355909),(1045,14589757522462),(1049,14179201261190),(1051,211767),(1052,215863),(1053,211771),(1055,14818128023269896),(1058,208751),(1064,20217631100425),(1066,11442150190387240),(1067,203589),(1068,7257889295340096),(1069,8600685085300936),(1070,1839195711235432463),(1071,27686674053),(1072,850138490570293909512),(1073,215881),(1074,217929),(1076,213837),(1078,7659361836674353164),(1079,219981),(1080,211791),(1083,217935),(1084,16383070510219),(1088,208721),(1091,215893),(1093,2236207379969595496098),(1097,7444245549811274778),(1098,605593606955883048860464278),(1101,17480430211742),(1102,208745),(1103,215929),(1104,8174891275718697),(1107,31998188230),(1108,13689750181400079),(1110,31858448555),(1114,7009926146103710212),(1115,12530075127439),(1117,187185),(1119,8987709011490466),(1120,32928518309),(1121,12806295212199),(1122,8951002858029103),(1123,5912985871642284561),(1124,1588262417285523468),(1125,16039071025805),(1126,4584082397618343054),(1127,7982883289625),(1128,16241463478317),(1130,3241227008094740),(1132,34273581227),(1133,2182526808017347086),(1134,1804823127164985353),(1136,213885),(1137,7568867561991580686),(1140,30108831772),(1141,171853),(1143,11422416409),(1146,8326473333273),(1147,8313698027350597),(1151,22825489685009),(1152,10281332988987913),(1158,28328829442140),(1160,34290130141),(1163,1533938093867149320),(1164,8354665730480776),(1165,4473854447873583),(1166,32944507524),(1169,8390120402115629),(1170,2003438906652758532),(1171,27419025549),(1172,16241461893164),(1174,4006810747158736009),(1175,64343764),(1177,31721605260),(1178,32812922551),(1180,46473772),(1181,10101975558667802),(1182,11772274744966),(1188,27560069265),(1191,34142483008),(1192,1948551218563944980),(1193,10068165572442649),(1203,11842745355919),(1222,17486879217319),(1225,31319214733),(1227,34144844876),(1228,15691842407049),(1229,4261094912966173),(1232,7257891174375951),(1244,28491950096),(1248,3681984076846471689),(1252,16236607199756),(1255,8319481080240201),(1258,9776969032201),(1267,4259153206194049200),(1270,2153160793249573589142),(1272,6556135951777430),(1275,14041903602313),(1279,4257954459063490696),(1283,8597104271353901),(1289,14680278366460442),(1295,5849088813593),(1302,27425588877),(1306,99982),(1312,61984432),(1314,23380213668425),(1318,16451790002347),(1319,6058736369181),(1333,14252095658155),(1338,8949346196026908),(1341,17205419666067),(1365,17484843630620),(1367,31316856454),(1369,24471752329),(1371,30914203273),(1372,16864779538629),(1374,16723979363992),(1375,31317904013),(1378,122051),(1381,12117487992877),(1384,11686719445817873),(1387,7257884856958479),(1395,12117487951917),(1398,8385581939973674),(1405,6204153847635492),(1407,970258039749507813892),(1408,31319215759),(1409,16035439791781),(1414,8945497771111967),(1416,32001859270),(1417,27690344069),(1419,27425577607),(1420,2001325298223685647),(1428,970258039749513322505),(1429,10351839440555526),(1431,8597103466047533),(1432,10351839440555529),(1433,34150109224),(1435,3356245989398175262),(1437,60661390),(1438,15483263068296),(1439,130755),(1440,19732832203793),(1441,17549015732391),(1442,17209580414122),(1445,31736287889),(1446,9857678891561489),(1447,28507736741),(1448,23098318353),(1449,14595962014345),(1450,3535753771460338188),(1452,6201801789689381),(1453,11839786261130),(1454,8319476780027949),(1455,2996171391300291593),(1456,6204154116071471),(1460,28507678796),(1463,515717428185586969351172),(1466,31320526473),(1478,19522378803217),(1479,34274629791),(1483,31854777999),(1486,66699310),(1506,3826100226458157086),(1525,8326480673305),(1539,14111697358993),(1560,17477312729116),(1564,17556672713919),(1571,8986473002528409),(1572,17484849643536),(1573,24471752335),(1575,8530935485400226),(1576,31853726349),(1578,6908254411589679),(1579,16036109831814),(1583,15346766516265),(1584,524902932689793821971462),(1585,2093475990794936844),(1586,11704359493677),(1587,64309897),(1589,665327331016819347974),(1591,16247770126381),(1593,5280754788997532676),(1594,12804953034917),(1595,15691170269833),(1597,31317904009),(1598,19662107328025),(1599,32002907849),(1601,34142454300),(1602,5142448604336919564),(1604,31320527015),(1606,14037734197265),(1608,32808217284),(1609,61177511),(1611,15691170269837),(1612,16034767653517),(1613,25009673869),(1616,31329689737),(1617,33742489740),(1618,2356472129819516875793),(1619,27296102066),(1620,12871922950798),(1621,61710025),(1623,8388132113839794),(1624,1016519721563463126084),(1625,4295746193206367394),(1626,31049471626),(1628,27418237575),(1629,30788640941),(1630,3427737336827879950),(1631,62215821),(1632,2180396942353668053636),(1633,5922471102452356),(1634,4584466189310835866),(1635,11280744469031),(1636,2310156276534588028047),(1637,8670639898856598),(1639,4294723363639204996),(1641,8326472806934),(1643,31858451115),(1644,34279889609),(1646,12674015933009960),(1649,27425327757),(1651,19257708261896),(1653,17548613347994),(1655,19661164658193),(1658,17475970035247),(1666,13237654558633497),(1670,19526673773585),(1671,3697732239499279),(1688,3842391704357389),(1689,2182526808017354257),(1691,23376050819604),(1692,17555203658922),(1693,30253334161),(1695,4294123993434185224),(1696,15487425658510),(1699,14592726067728),(1701,738988346639628114956),(1703,23380213643801),(1704,12184992418948),(1705,5378642594998538279),(1716,59091616),(1718,11693063953965),(1722,3175539949974068233),(1724,31729193605),(1729,3536461239548154380),(1743,16787438856733),(1744,23380884732441),(1751,22279223282185),(1758,3092013497195602152516),(1770,16317833628297),(1772,8598479468276272),(1773,13766481745545),(1779,14038809517709),(1786,2002345645007969798),(1787,8107689534115479),(1789,23380884757065),(1790,17211863168158),(1803,12184993993348),(1808,31326309001),(1811,16040145816196),(1815,3898583210733932676),(1816,2183407246258248265),(1825,8174478953074735),(1828,15147331818117),(1829,8598481347324478),(1838,31057086600),(1880,31332584085),(1882,14038809516682),(1883,10280714513697284),(1885,15420037828673),(1889,13081841319574),(1892,12252776573075),(1893,15971963998916),(1895,7045611471797791),(1896,4261573797616648),(1897,32126883466),(1899,6697147640602120),(1900,16247378778820),(1901,59093197),(1902,34288008379),(1903,15489718099083),(1904,31998186126),(1905,15489719176334),(1906,30253355662),(1907,5984022775561750540),(1908,31602348200),(1909,174877),(1910,1588262417554745356),(1912,213845),(1913,3500891359399975558),(1915,33733826186),(1916,16864778488455),(1917,30256763552),(1920,31858448015),(1922,32944531635),(1923,4601426640569988767),(1924,32123213453),(1925,16040145817797),(1927,26486067365),(1928,30118297676),(1929,923708835992394799626),(1932,27432946341),(1933,17482159265856),(1934,17002754574472),(1935,13654909810397200),(1936,8316592448919611),(1937,10383794401466408),(1938,32130567823),(1939,199463),(1941,923491852253352173572),(1942,359352628141093658301444),(1943,30914203279),(1944,14181890072719),(1945,15696548432516),(1946,60121253),(1949,17474105934352),(1950,2713257416342033),(1951,6838640511356036),(1952,26757124263),(1953,8530935482505890),(1954,24206200999),(1955,28501404224),(1957,16042559885449),(1958,12885122300280366),(1959,15973979624072),(1960,32677140652),(1961,7188488948357770),(1962,19252876425753),(1963,8989294794986146),(1964,31452124815),(1967,3986857219226670212),(1968,4087720776577558),(1969,20493313791503),(1972,12186470390404),(1973,10312394461958160),(1975,11842739051140),(1976,34291150495),(1977,15973171958408),(1979,19257700396040),(1981,17483233011776),(1982,2079111937008140),(1983,19734845469716),(1985,17553713610393),(1986,34291176167),(1989,4087720769235988),(1991,1356446416869584292819982),(1992,15971963998856),(1993,25146769567),(1994,4087232486191633),(1995,11839114384521),(1998,21244223109),(2003,13081847360170),(2005,22899990779996),(2011,19259864396310),(2015,34289608370),(2016,8989294401258658),(2018,11422951961),(2019,8319272911983756),(2020,16035842445477),(2022,566865534806481813436712090),(2023,17548607307414),(2025,2003299476452690441),(2026,7048441742037636),(2027,196431),(2028,59095241),(2029,8989020060222626),(2033,30256742553),(2034,8326472807449),(2036,29712021170),(2037,7982875949593),(2040,8811239547181722),(2041,1443936741721647121),(2042,1206513730503194565162001),(2043,25146769038),(2044,6943435428270213),(2045,524930602805904386298886),(2046,196399),(2047,10915271640109599),(2048,8314938057857574),(2052,38150093332),(2053,1443723641817145870),(2055,4155541796699674),(2056,66942647),(2057,9857677008317457),(2058,115413),(2060,14820737883589654),(2061,16317309628629),(2066,10387031881980974),(2068,2183831177381321289),(2070,4263154077150216),(2071,30256742033),(2073,2182526051966267912),(2075,19662099985433),(2076,20218437193225),(2077,17557085608625),(2078,38133316116),(2079,161567),(2080,2784860963086856),(2082,27836125838),(2083,8670227180917398),(2084,59091657),(2085,17005043355816),(2086,10915272581729305),(2087,16247378778764),(2088,27029230216),(2089,59087561),(2090,24753123380773),(2091,31455795371),(2093,13149626259627),(2094,34291154103),(2095,11052161374640666),(2097,1006502200585045155844),(2098,32125832838),(2099,785430348292074779144),(2100,23932512403),(2101,10281058111080964),(2102,30916562575),(2104,16863704746628),(2105,8949980400266382),(2106,174925),(2107,6146716136868451396),(2108,16315023723145),(2109,19657938711054),(2110,8986266843046050),(2111,59095239),(2113,34290105531),(2114,13081841052814),(2115,61710022),(2117,34290103967),(2118,7047339143139972),(2120,15147331783189),(2121,19661701529113),(2122,2092913033848825864),(2123,7189451021032068),(2124,5438644695569),(2125,15695473642125),(2126,32946903764),(2127,10104240880494604),(2128,59085472),(2129,7297072974078605),(2131,3970640873626081412),(2132,3735817411837107844),(2133,11759150178277961),(2134,16864778488461),(2135,14595962014349),(2137,31998186697),(2138,17004905992840),(2139,11839114910340),(2140,22967089928777),(2142,1071499419523797518348),(2144,59087513),(2145,32927468164),(2146,16313948932740),(2147,9471478259026436),(2149,1182384384219665763208324),(2150,16246168177292),(2152,19661701529105),(2154,4602343361617167522),(2155,14041767813261),(2157,6021283025603812881),(2158,32000810698),(2160,34143781448),(2162,31193928328),(2163,4187377981426866377),(2165,31452124813),(2166,31728165033),(2167,31320001156),(2168,32123213450),(2169,3429327449579402383),(2170,3500820990655270020),(2171,11841933744778),(2172,34288008375),(2174,16864779537037),(2175,38133316108),(2176,16860072462989),(2180,23449746593884),(2181,64345812),(2183,31856872077),(2184,548792224456107534854156),(2185,5921439236297348),(2186,9859949053882897),(2187,19662099986969),(2188,8178263236629137),(2189,59087520),(2192,11759150178277902),(2193,14038137640073),(2194,14041762306697),(2195,185097),(2197,25543392915),(2198,12254120585269),(2199,27029230225),(2200,27836097159),(2201,13081841319566),(2202,17280321821380),(2203,5922058785329796),(2204,17488500085946),(2205,4602061336608605346),(2206,4600968898517488290),(2207,14175577119366),(2209,15147331820165),(2210,23667496586),(2211,24337795628),(2212,3248795886097340548),(2213,3735817413583510660),(2214,14183630446221),(2215,29712021162),(2217,3717698424296988686),(2219,577126495305366597022732),(2220,30251761297),(2223,15966585308808),(2225,14038138165892),(2226,3898301529181986445),(2227,3735817413582200452),(2229,8988400770710690),(2230,16798727598604),(2231,11360360534662),(2232,32126884011),(2233,5439181568529),(2234,12392635386509),(2235,16240926607500),(2238,23667754636),(2240,17556679805063),(2241,11084677324422),(2242,12116667159079),(2243,28494080647),(2244,16228545746445),(2245,53310635),(2246,7048439730082438),(2247,8174891000975405),(2250,16241461893165),(2252,1071499419310914807825),(2253,31328406153),(2254,60661450),(2255,27417975433),(2256,30252806801),(2258,7825802244214951),(2259,17487963203766),(2260,31856088719),(2261,27836108423),(2262,10280714513697289),(2263,32122162831),(2264,7258857692533897),(2265,34274628767),(2266,34122809884),(2268,10877042236038),(2269,30645766805),(2270,10877042234505),(2275,5174431337616544794),(2276,5984022706571452940),(2277,34291178679),(2278,16317308572358),(2279,24336730668),(2280,15488904400967),(2281,4902630614198654984),(2282,12531283610264),(2283,15489718126728),(2285,11757019469455886),(2286,13487836536909),(2288,16315023724741),(2290,1948375090130596881),(2291,34288004767),(2295,66962127),(2296,11497396838026),(2297,3826314219851389468),(2303,33204556433),(2304,1912883758768365314692),(2305,16241059242636),(2308,17557085580967),(2309,49903267),(2314,188199),(2315,29179614350),(2316,14592731589266),(2317,30108834856),(2318,16315023723140),(2319,7043551098863662),(2322,7612284111496840),(2323,4602273061315110050),(2324,19661164658205),(2326,31998188233),(2327,970295056187289522180),(2328,2032878054890896442522),(2329,31998188174),(2330,60907631),(2331,3717376325351140369),(2332,3718012876016095296),(2333,15145852557964),(2334,34279889550),(2336,8530729728574626),(2337,4902736579503858184),(2339,19662099984910),(2340,7424717049151896081),(2344,32939009701),(2345,8812479994763946),(2347,5849485163033),(2350,16449637537418),(2351,16247378249883),(2353,34290130107),(2354,17555458446986),(2355,17557083487415),(2356,32943220404),(2357,7048441475699334),(2358,5851894027407908),(2360,4830535838628321796),(2361,30914203275),(2365,1792546660211482237577),(2366,7261744984563337),(2368,45775857676),(2371,9293627406424585),(2372,34273574542),(2373,25009673871),(2374,16035841395332),(2375,31320001161),(2376,17548610459295),(2377,1173351524601920502289),(2378,31455794831),(2379,11768014990776846),(2380,27687461007),(2381,13150431831698),(2382,17555458440846),(2387,17006373193876),(2388,923853091921182337554),(2389,6908253880485929),(2390,11565311006345),(2391,3176173268814012943),(2392,19344406544),(2393,114734),(2394,58769454),(2395,785430559880017885721),(2397,114883),(2401,31316856457),(2404,59064473),(2406,16040144767620),(2407,31316856463),(2408,4261094912966170),(2410,31319215750),(2411,15487022740110),(2412,23795670665),(2413,8670639495398041),(2414,31320526470),(2415,59063961),(2416,17548607042193),(2418,11016496290955),(2425,11016497345166),(2426,27691655311),(2428,12117487982656),(2433,8670640976530582),(2434,10071464107324430),(2435,10071464107324433),(2437,59060881),(2440,11686650724760081),(2441,6885977045511994415),(2443,7191376240384649),(2444,2995972833294873),(2445,3876132708717076),(2447,11759150042456590),(2451,34273575071),(2452,16797807241881),(2453,15487029034641),(2454,27418237485),(2455,11703798749709),(2457,23799865389),(2458,8387783135665802),(2460,11704364718605),(2461,23794356781),(2462,16313948932745),(2463,16240655489573),(2464,31320007320),(2465,11839114382980),(2466,3608941878620525188),(2467,11565176787588),(2469,23129574037),(2471,188203),(2472,5850967325210),(2474,16796192158356),(2476,30252809881),(2477,3801689705923696956484),(2480,30254907025)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30519,get4 s30519 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30519 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1402730e804a009847a380834a384a6163828cce4d49fb22e3870e0fe87d61f487661c1470f38986a61c34efb313a051384d4ae3c194c530ec02615d8e091c3d48e3ba9491009ce023158d7601280261c384d6808834a98587d10d2cc3a3c1834930ed4ae51e86aa4bb470f38998621a994c63be94c9009ce0a0098d460128e0280a8e523848e2a3528d264998c5605f8d761359e121c38dd68458c3a4a491363c1953654a954a044954144dd5064a09502376ca2a5424c3b01282562a881ee01f910a4be8f064bb4aa388d8b9e76d470f38092663159e1235d84d60098d46012a02a3948e163228d4a7828e5a340817e1208de20d9870e0779a7644d8806653a4011c3c04a07b807e1f187ba1c3888a483910a10a92291c3c8067f483e21158c2d012cdda3c18c39009c0260128d463808d024998c5605f8d7612084d61ee8aa235d84824ab91763788c9269d86361c3888a2bb9fd2308404b0098d463528e023408049483d2fa4bf8efa4bb404b4998c5605f8e0235d8482135804a2a8ceaa4e6404b4ab9176378a02a324836618d81ee023a54d009cd463808d024998c5605f804a4ab80269858e02315926605f804a45d8d761208aa21355177641920d2a8cc9249a87cd009ce02315926605f8d460128d4a3408025012c4820129399009ce023158d76135926605f84824ab8de280a836607b802601f8c9249a87ce96f9f3a2228aa222391754fad3ea144852271c53eb711852e72953e78088bc14f7c5d682b44630ec84614f4dd326e19a1e72753a32f1886d4e6cdd600d8dce3719fb639588fd489d22695953971d48766913538b0a98bc54ddc02a17243530d491791ebcdd600d8dce3718c0e0fe9fb67e08a6e1eb53636cb85226c447b370785226f9464f1939b6a1919b61193c64e1ec535b0a2827e6ca53533408cce3534aa33969e8e6e68e5a4b69e8e2a852db4df8eea4de519b2f08d768c5919948ad22a695510b4429ab209e9a3d489d2da1a992254b6d17a1aa92d94d1c086661532b54d8f06541531f48992db59192263c096492a2ccfe2a252cb45392c72ba9db54b0d34a3c093454afdf828e552bb062a3e1224c44a22452b787097fd4acc00e6364eef6068eee60452af4aba36a55452af3c09555376cdda54552ab80a969d4a2da2e6ae89aa6ab528768b82866ac52835419502545950a718950d389d5163ba951918ec63a389527f2489d3949bcf1e44b524b14d851e729522b0a29c19489cf063c2967146bda066768a7a647517f4039aa50d4cf060d4517b4de8f024dd517774a8eba74850974259b91459d5da194864e6e5513344c9265458e1425a9515f17d9d4d455c2ba6f6514b4529a6a14d9c71452c52e14a9ab5451e4da14a851269e51330ae9bfd44bc65e595512b0ee9c21448c90e237505f249905d447dd4271d828a017810624389224659d35442c28a09c9b8942accfe8129661427dc4672385f672a509b09c86c1425ceba6e650931818d763cc508f35d9079421d0aa6d7508302b827608a507b182a1d541ac5860ac80be419a45a6bc814d418c5869614563158a59d30dc27a19690ba1b0917630d43b70eda3192c0c3ba11944e73298cf682a91624599e4e3f884e60009d6d001cb020019d6d417c0623288a52416e24e66e504f1e98b15398c99e398500b943a24e34d4feb33686224cc41cf01b8286268a18e0734fb70a089a27894f8f335a1353e0d4b654c821e5184f774b992f636c92fd3abd2e24e880f651f4ea756f9d9e6014e9f5e7970a13496453a4dde25224e8352d94ba28a94b1390de4e78f484b01fa22520cc84a53a94fe20c94d9212d4ee546884a53748430859509206c84239094aa20694a5210d4ee52b88425374d3f34f8e4f393881e20e94fd393d4aa20994c9390c81e20a94d9224c36e2244e2f2e2a0fd37ed2d650580fa4f54ddf37795ae083821e4db4ddf4c095c60859585370cdc24bd821e4b94dc3083821252e4db735aa31607f85d136bd2fe06d953934fd4ae53b88525464c7f4bb82125424c4f5458e365434c470f5a38d304d78a5704bf35f28e365f44bef02e930206c95c12f1cc4a70845f36c085f26f6477f708877e6f64b9701fa6892e0d75222a974d2dbc0ba06b81be4da49bb36289b92dadefe83d4b6758ea2e658f4b630838dc12d7cb5e4c380fe4d94b5f03d80f258d482f3ac882d2d3c2161674b2f06c96392bfdc2619d9bf12b4cc1244a4acf55b82d1128c4a21b4858d2b2c54a37f4ac77349d1e19b9ca512ac4aa21b4aa72ce8b6d2a8c2726b04a9735780b233f86762a2c4e690a8db5289c0763e34a1307d8bee2da49130068911283e0526dea171282c97637849ff2f58bde5b4409f5a9809e59e49931138efd25bc1b25aa491325fa14d22dc8723dd917d228cf7621b489f62789d5224ca8a30a469f0498fd11a4c69e1a4482f44588091fbca327f9415b0f381591fad58a66747e31b6a1d91e1c06249246eb32888b51b9cafe6fb432b28c8329) (ReplayFast.packedGroup 6 0x45592653a7dcf644c98ce3a74a4f134870e33e802602e8a4e148851e6ad8b36861876602880927e4980e4a28d81293c02673d9a9a1499cf23a780ba861876602880927e4980e73a8a4e6c644d31349069421ceba72c506b1c392267234e9f3ae9cfd134ce9e1c3906a134802602e94823829e9652489de36044d31c384d23a7506b134906a1c1835141ada9a73b9b1a0a08351134ce0a0c592266ff84661ef84d13c4cb9292f4e9f1c38e9e7239c464518b021cf4e9f1c38cfa3a78cfa2c09bd93a7c5122c09bfd33ed1465ac9c552b1e5b611949cb6959b020a09c19269c1a64fe470f272870e30289a61819e1e27791b24c7804a13480ba72a9b127278a4f26a8d81269d31e302870e27289a61b591b221b95aa134e566134804a02e8f123a749a7302870e27289a637b8dd60c2949619249a71c38c0a269804a02e835227289de37da566293906a253943291e9269293d086511976a8f38e9e1348ac629399b25e349a7272835201280ba36081b226994926c49c425b24c9b0b196ad269d76a8008c9a1459c762699b0d326daba2699a2d1c3c9ca1c3863e1b59e1e277804a02e9492360470f4c789ca18f8cfa1c34ac7134a46e3a7470f32689ca4ab966a37b8dd61c38ac60d4470f1c380ba5c2933e5c0944628f9ab21499d3d59acc9a2bfa5654abcc9a272973a4ab80ba62492b637b8ac72b194476c49a7a0a09ca14adcafe5ce4ac751180324ad85262b1544770785266954c9b1b789ca18f8c9a33ed8ce2c08cf9326c5d69598e0e37b9c8659a9caa6c49c8a5119a7a7288c9a015816635689a65b7566b14996a9421c45e5dd49cb421860a423966a0b082be37d907a4c98d7e64d817e4c78c0a5e798be56d86fa02587f627281f95e7ddd25e794fe576579f5dd966559ad08618286dd421d086187886e59a90865dfc61e1b750875df979d18cc1f6263863285b830a5a48096421579f5368dee4c7978b0c297872c096ad5dfc2c231ac6d631a54db536a5655decd163b2850200aa022769576b5da9ab15dddbe669585166f657737289cce19d9d45567c0d2419553325da3554adda8a19b9aa949ac3524ad8a4e28e926a3c198214add76e5fd8a3e5ff474b1d292b550eda8a54c9abd421d58e567943a59c8cf624990855dbcf0675d576b71b8516728574b3028c0e4f6574371e85ea73657376ac9a2e09b9a3d5ccdd5672a8686748543350c9ca15cad1867549b8e1a39d1d555d5566af4ee70348ee55a3d68e69a543b50e9d355c9dd4e5bcdcd217b9b2d5b6d6da74c892a6ab56e73c398655b6c91e2489ab55b3cd1635d850e3b285023ca879200a9da6808994e8d58de1525c35238c94965b2826e6e3851a6d656cb6c3851a6cb56733268ca671d558f5639d4d594d59e55d9c8659c86723299a8a09d892a59456c70af81555abdbda6f9851a70753a31b582c24e856ab68f86726a2569369a9aba5a3c5ea6a256737149c4619c9b5959ac2c22f1565b50d9d41595c68e19e9cd958add5273486826e356176cd9b161a09ae557ec4fe13e8c5e00584c1538db366c486766c554db3838aff53880322bf54935249d425369b3157cdd3657bdb2617b9cc953fcaee78e518746185326af9a3e1a39aa9461dc7a6d6868e71945bb46184fa13f85ba9318c5e8c054eb06294e90c2d4fe0c255eb6e49ae617f9b59578dc6674885fe6c855df13e84fe00a9969576ced69318d7956dddba35e8edd56bc0321df55ab5309ca9567d32a72a558f71c85ea73454ff53f851a1499a6955ddb9255adb5a17a9b69555da8a7b19a3d54eda8a6af868268f553319d9a7953fdc726ad85167294aff2bf9be5538d4fe5389cae19b9cd953fdcc674986767264ee31be8c0e87c8ee22bba34953ad8968f3a3e1538c68619f9c89536c9a274d54c36c485fe711463f18fa2ed52cdd42529dc6e17f9b29525db1209b9b61524e3ba269899e6c9547f5808d0e55b9b926ae80ae27c82766fa54477289a7a09d9b61383ce0e72b9c8a1a09b61510dd46733868219d9b8a5809ca1383d44238386766e55443736868a6da543b71a85ea732543773385ea71b5433751868a6e2532b71185ea72240270098e09384e2164978de1009ce02009804a80a9cee73d94363849352829969e73a899e4ca4e1350d8e02009804a50ca02a73b9cf631592667159136784a02217599127238eba73f8c76243a0a687e8e1273a899e39884d253854373808026012943259f8dd680a9cee3059cf64838d4635288fe50d8f9215e9cea6a68cae267892246e951e09882768a9a23550dd20e351967e3529eae1439cee73d8c564999c5605f939a784a15a1759cea39889221629a9950cd40638954132fa9db1501cf064fdcef2556535b4b68f0679d52ff1169bfd34ce30a34c52870b980114a0c2766db526b6098f0a61e522b6118f0261243bf6a2864669e43a70ef83a62c5520f11e848231551777089c162679c1944dcc5635d84d530ec02a00681511c3d4ae3c294c11c1d35a)) (q (ReplayFast.packedGroup 6 0x10ec8fa1b581e213e802610e850200aa4ca302443b23e86d6078860a13e85d600989ea31c8d1e13d84fe10e814e0518c0a1be988d10ec01a014808a02085d27fb845e6f69c266c09c1635589aa10e879289644ff23e86d6078860a16984fa00989ea6ad82ea5ce96661e5918513ec0260789e82625956613e84fe16e98b66af98b268f80da346973a1a39aaa2b1a0e5169c026078847e58090625579912005802a00ba4ca1fa85a66ac9abe68f973627c8f7602e936d32ccd16939a1e130dcc5e318937614048fb078802619ed5de46c8c09168c45a70844d302180c64d188fa05341e319e8026078863e14f85a21b584d22cca35e1699ab9168c67a00981e218f9cd630d9d4e14f9e1e1348b326ae9d4224a85a130dc53e37b9d567509606175947d19ec67a30d8026078863e14f84d28d786d6169467b30d8026078863e1348b326a28b3214fa35e68f86d65cd906a19e8f226aa4c3700981e218f853e1348b3221b9e1e581972634b95f224985a352489de2579229134c4d200981e218f86d65818df5134cdf6078863e0098d0e30d85a21344c37009960207885a73b18351134c02658081e254e973641a41e30788f5e009854e0789cd6134861e71d85d600985a637b8d162cca35e75385026ae9d426e480aa1b8805e14c892a09d98e5169c5d60099d5637d947e75044d3009854e1b741e300984d20788ee63758c09078d3a2009854e134802634581e213f85021b79972175861e26395321698c0a944845e7079b4e6f69c1a09d8dde14c873f02e92e1169cb326a29a6a68f8d5a32c8d8e45c900e1698f2a6aa46339a78331134c1e237d42eb0098f5a3b841f7005a685078c0261558d0e55b81e221b81f6009960237b82ea6da80265809b9615599263b89b8219f97390bac6d60d48276510a56507dcdee4c99a6a32c9a8a35681e221b8026155960255590223cb8d8e26386d665c955d078d3260098dee41896924c98026580956a50d82765d089f20789c5205a86824208f6e4228dbe3b09739078c5d658081e202e82ea07da4664bd41e3175960207882eb0b0a67d078c1f6919936d009c632134873e0098572499402718c8e0a1cf807e0ba9caa18c9c8e00980ba134850e15e8d463529c464278cb221b8c3609881e279588de01e9c9d30dc6320ba84d21cf857a315817e352807e48381ee95d8c0a89e926a728473f18c8e0a0ba9a7a18c9c8e00980ba134850e15d873e0a29ca12a2deae3b547f71fca53511dcbba1fd819276942eb18c8e0a18c82ea1348576499439302c8a890bac63238282ea15d84d10bac63238282ea0e481e217584d21f8826218c802602e850e4658c360a88e621b2903e3f990ae3d18eee02c911e4809c6e11d9c6930dc2ea0e481e213487e24658632175802602e8c360ae91763604c371f89196098802602e850e39886ca40f8fe63d18eee02c911e4809b5a71b9c6a2678c353bbceee69a4e6373d9c566a69cee73a8922398439318c839221b82ea18c938a1b4c64e95943937848e010bac2ea18c8e090bac4d215d84d235286324838c5605f82ea891a576302a27a49a9cee95988be1969b890bac4d218c8c56351920e0ba83922f0a57630288fe375887209542eb18c82ea0d4910a19cd28273b439318c8e010bac4d218c8c56351920e6a698b262d83524428e0235d82ea6958466117a5b610a9dae0e49fb65ce463318c9caa13486d221b867215994c119cd13219c84d21b4886e18c9caa159932918cc4d21b686314abdcce8c49b29491dd1a0a09b211aec66e00c9d211a1c61e87b463344c84d21b486324ab868675392462b686ba95952471599b926cc850e71d967201a857e6ae826657f8e9f24a9d411a1c4d21b492ae18c8e9e1598ada21b850e491857e1a14e9f18c84d244c85661b4886e14396ba59c857e3a794a63b1892a57f805e0159b0d4abc632134928b159863d34bda2e17b9a8918cd13218c86734238df518cc4d21b4886e44c867234b863119cc4d24a29cd66e4867241a9d4209d857e6ae528b134913215986d221b850e55a943615f968e594915709d906944cc58213446bb4219731089c2660588466117838a10182261ae508700c9c213d7c2c270842270898f5e3cf506b4cf80ba4b94eef1259aad3b1cec66ca82666e24ec70a082766b946873a780b21a195ae5784e9f69a85fe68b4a4f1969e46127464f19396c11cfdc8e72a909e1cf9c45134c4d24c746873558ec61a18a891cfc05e831470f0ae9c2107ac5d607a450714185221479ab5134ce9e1c38a4e72a84d21cf98ce421473f4999c460ae873d3a7c70e2939c8e1349a7a451924a333a3761c3802602e8e9e72c8eee3fe9e8e9aa87d53bbcc0a95d8cce483875241a4e9f1c380263a79b127239caa17e886e18e80ba861876602887ca6039c9e26a8eee80893fd3a7ccce1c3920e0248316861875244c4a4f1c38e0a3a78a4e947875233398ce1c3920e44ce576302906b9138e013a7c70e1348a4e3a78512) (ReplayFast.packedGroup 6 0x9885d63688d1a3a080ba04341bb009804230280ce15c818759f8de637a858e316a2be4e5a21d033cc0a0108dd60098de637a861a033858e32e811a0ab8bc20628efe09740cf15c80cd043d6fe90f9709033cc0a11e8026010967e33688fe1868dd637a82de10a9626033939613240cf00980423028c0e375861a11e8d6259f8cda7ed8dce7e088fe37a82de10a8de60fe8a6e14382621758da2185a5661b1890e897969e2d280ce09781866648a92012822202e838a360810e7239b1a73c9cfe6a681ba32795fd043c3be04386c91b1de4a96d8221186c50e0988c0a009804237a8d620b482d604f813628d8cba186a0ae5c78459186c0260108dea37985d63688d1a99e861a1b193d2959976e2478ac128dc0260108dea28d4d1b73b9b8a74f9a1e72843b70ed9211326c0ba4c3447729b8ea211d8ed92b0dcf2729865a6e348bf0a888bd2a5dbe66ff86466fc4a8b7068ac26ff4a3715c82d1240d83a02e95511b1c9026c644773038ece11d461b1b1861923edd3e6ac892674b47076a285e669a46c724086ca4f4903e3f984967119c721b19b590e4c3922a28d191acc086131464b1ec9bfd186db1a6c48a966cb448b03289550f6c5de6ca43b702e928d0ddc3760f643933269ae5010c39200980421858cda0ed8c0a35a84820e983a2122801a18684c1010cc0a0e48026010818a0e98d9e0e8404301080260e48c0a0ed8d6a120848a186ce0613bccc223e404300980423678c0a0e483a6122848235a9fb63b583b61868da23a88bae13b931e16e85a61c1a482710864a95589a248a8d827888a365b943a795d8d6a1209fb69319e01010c0260e48c0a0ed8d6a12083a205f818a1ac931e01086fa30385ba1698cc27ed82d63b58ea27e0a48234283a630e46b321b80260e483b665f931e0d486b21c18d1b6db826e73b43b730280260e48cfa33683b533ee3521228d6a1209fb693199ad0edccfa00983921208d6a302860e8d4848a37c86da0e8915a57695b646c802a1fc931e2bb8b0a7ed830a334a39a1f283b61dc4cfb0e480268d4848a1838c0a35a848235fa5665768a1e50c8aee2c29fb68e69269326db1a09e9b292b0c27a6d34a971b19ae5240dc562409b6e73a806a1258f569384a8b0a1826a6e24a4b06b86711c1db1a6c485126c345071418706723490373a89a273b47834ac99bd1c1c5064929a7919cdaee6c98a7a6ce44ff1779b690eac7063264393536802613f8c0a0ea958a1e08e061438ec2336847a15e88fa19c8d52365886e29289021779c8a73683926a249036cd9b126c58a9668b478313f847a3028026336958a1e083aa536809218a817638188fa36481f919cca8a72343ab30294da13f86d2240a56619c83aa0ab8ef50ead4da00984fe302a56619c8cda628931e95d847a23f86d22408cfa3658da250e924a2b0802611ea5763369fb63b58ea2628a4820b79e320ea845933ec4fe5368026628886e292a5650eae57662886fa3038cda11e82de0f083aa5d28d0689d8959240c47a0098cda95d88fe4c798a20d48cfa3688d967ed8ed62eb8ea201280ba36081b26c693629209b2a240926933ed8a2336886e13086b20218c9b6a69b1a0a09ced292c67253885de29249032859872240a1a9292dc8a1979cd913fca4a5368cba13f802630286d20a982a23168aff38180262af958a36588fa01280ba4a38f024a54ac75ff8a2a6084abf565886d2a2dcbe73e8a966a64a4b53680262928da295983525a88671292d4da32ea5660d4864e8cf867250e828a5dc48fb7ed8a891e0ce0e95946bf65b99be17699a11a9dc726cb85e6734468f7199cc61799b2119ee6726c044ff4c784fe169867a959864e19c82a21a9a5f119ec4fe959922619cdc8e72f867673e464b73b998e72845bb4fa9c8e8c29cf1169ccfa4519c8d13fc5a602e91d20098df213f830a0ac9785169c02637c85a65dc864a58245a713f802637c85a61b58d9e36885ba591930e292963916ec0265628df24ad96ae2bf803249088fd169c6de0ac830a2bf960913fce0e90d802637c830a326978913dc2a613d400719486be40f90363f9900e00144fb4598abd13dc0d210aa3710bad14a7159a9a14c9cf1036dc566a69cea0ba98d5009c0da0098e090badcea2499cf1009c02615780260baa35e34580da11f8c0a557991255b977a037a5123158cce0fe8a6e4d4988e11692fe0b6922510ed10a19c9a990bac0da38042274f98401078cec65cd40db036854e00940db0ba802607884f642396ce3458b325de931a8d78cb26cc85026ae89ee6e4a3561b580aa036843a2ec822610c44f700981e213d86d619e44f707886de18285a637d443b1179c210bac02607882ea5b3977a59942eb23e86d6078802610e84f60ba92ba79787820628c723478d1a174886a7c983e2119a5b61e48ba620142eb13d81e213ea4ca00a82e913ec0e213d81e218286d6169802627a973a59987965ca44f7078802616e8c0910ec1e223e86d6009843a53a8c09))) (q (q (ReplayFast.packedGroup 6 0x393c09207b4e3339b885e9894c1b8ea877121ac86a3064e0f3058005306c3e27d39fee1bfa1e51b1cc1a1b1a3652d2cbe22d24d8f9488d8d283ca2a28344e714684e5289c9223ed47431d08a2536fd46a8a546a728a86a5366c0ba3934d9714d905d2c1c5464d1484b0a888491b9cb061b94d9335d8e551eac7aa6444c8b14995fd0fbca760fb437f263837d195c85e195471b322871930fc65230f4d671ef97a5280cdb22804b7751c80ba57548270ad8e011b2c8261b243d70f58d65180c59636281b6180902640a9076437a0be2dd95a1363e2e24f88b125764d833628bda3af4d67213a0bd356c3d649da125354cb8e6524b3b2ce9bf534cdfca5064d2f3eb910646f8a7e3af89aa87f4d1b96f94192dcca322dc4cfb0d799a52afe0225394a0f22a8b2223b8a0d1a9c8aa2f38abd0a6c21628c99ce3e58fa241b90e23df86a6890865e0a644db13690cd2dac3ce2da4b4b3a68b49316d1122dd90d92dcd1fe475a2412d2c3d24494acf2b38eae03e93b12ceddd66864b03785a3c23824aff3188de1189cb221894adf2f69f5626b4acf0e280f23ab49bb06f89b92b1e02a60c49a729d80ba0c389a52b0cd8a3ee4abf23b99612a5c0f68e94a9380a85512a2c30e9409b41293c3d653b4a4323b8b3a300836239a8b724714a3f0d79ec128dde8e7f595d128bc5520be9405274cf063ba95d5273d42e3ba9429270cef23c1944923ec35e80548bf23b80f628ea0cd215d4de0d78e6a2b747af3498df51d2c0ba50146172f486151c1d05657246fb4d780ba4ba46eb4c080ba4b746d74d980ba4bc46d30f395b11b2c85621495851b1cada89946a739aa099076c97e0768a85189cbce430461b70e9c0a0a29a5d185cbda5b445e709e828668845bb0a09ae1163c83e51445530be950d150c83676844931248a21142d37a6008a46605450728e9825124ca1e2ba8b8a3094403531955a36c95410efd18a5c343a702e8ef254b42277599c8217a9ce1063c92a63986e1036d3127709315033c90e35340430899d19009c2568f8818e285400701080da001802637a80ce0ef9895089dd4619f9ccd033c0061538041001c04203680d2001a35e5578e05001c04203680d211f802603383a60898cba8dca27e302a576375a0fa89ea3ce3e3850a3178c728b58da613d85d6143804a02e9bda6fc9bfe7099c1632f80050e9c0ce0368042009822632e81760a98c0a0e98e063308afd0e9c0d21248401089d72e3678c0a08983a513ece7e90444939938dd609744235b688f9078cc0a95d88fd036c04207880da1548b3255983bf30287963b840db07880da01083be55b95663458d1e9598c0a13e86fa932a55a6239bb50efc04215681e3036802610883be07880da0d441e307886261b743c331783c1108c04215383bf036843a0d442231e8904d07cc3d28f240db00980da07c98a20ef82be65f8df237aa566088962a54e85324c743bf0ef8e060ef946a036804211f80263438cc264492be00983be07c997e13e97390efc02603681f262880423458de655b82ea4c741f3036804200981f20ef86d637c886e1088c0a959931e1248c3633e44931a9961608885e614c9b6a54e965655987961a3410f0439811108c02601095fa7878c0a8e5994610843bf07c80da01083be381442333695fa3698d668e543c331c8da50efcd0e2b3422371e9b5a1a09c51082cd6a1858cda3cc41f303680420098d1637a8acd036c04215380d906edb6a1799b59061c70668b40db01080da1578e05043cac62908a2e5fd40db51a80420098d16379854215682d20b6997e036886e1af95ce124810e3358d9a89796da1d2962e14287c29448459043c04215680263798d16358847e36989ce89796da1d288fe7e087ae27083c21088459036c026010855a0b4997e1508de6345946a143826211f85d63678c0a959804a23f80ba1e5850a02a80da0379231036d5f662a807a04380d9060c0621ba410f32f9e55033c542010c0260108c0a37580ce04381ba0608d9e36681f1060cc0a0108dd604381ba22f802637980ce061a5ea37a818216e997e59f88fe7988a9690d41bb01080263798dea06085ba302810e65f80ce375864e06e930a584960e28f9cee6e29d3e71b95ce728820a3298a4e3c38d3106ec10e06080420098de637a858e65f864e03392c22c08a89060cc0a010802604380ce59f8dce3038d6211e8cda024862a0fe9f823698a6e2748181043c0ce3028042375802637a83be0438cba38c80420098dea0e481b9043c0ce3028026010967e3758de637a847a33688fe0439e621418221043c0420098cda0ef80860338dea0e4850604384c1141c5720efc0420098dea0ea81bb0338351043c61619392c1033c02603381ba0108de60438dea0ab8223192931d043c0260108dea0888de616e810d088c1ba03380260108dea336808613086161b441bb009804237a8de6141810f4c780cf302804237580263798dea033997e06182a204f82ba06e8abe65f864e) (ReplayFast.packedGroup 6 0x1428a462beceea601483b3798e2d179d3a24ea424b4b9a1ae0928d7e45c920a24188f678c891a49e8a1e16e8de64da932a3629d35092c24a86ba3de120883a17980862b99dca4d44ae77708afa1fa45e786ba3de179483b15e85e74d685bb16e9ab21798839092c576062824a035a10e7cea37a1f78cce120a51a3928ae63408e01392cb5240b9c5e3929ad14fbe66a4facb8a2e7cc222e78c2d403cfe6403531380aa3c1412c0ba412483b4c49a39163c0ba20e858e53253e70838a466dd53e3129925120ec83620e8b754b9e3de1d245bb4b985b94f4c7d61bf87d14f3daba6a685f669a53b358d8a4658e45f317c9bfd4eae32a266a65a02594114e8cd6a3308da5392c456392a6514e7da4e69485126924e2f2888e2e287539705d80d201352b301892b13fcc0b23fca0714e2cfe620345e717993aa6ac537738398393b8c0ba52d45e74ea85e5340cd023b846c721c86c54d8cada0b55347500a0225025333569a02256c4803243815101bc91e01b8ca226888014cad3724d988aa4da531f3f5a4c54c6d06e30241cf2478ca2073531309e826e68a52e709d92e516edaea0a285b913bcde613b52ff3a9883d4bcdc026c2826a6d452a32fe9f1d3aecd6a3694e9385c86a64398eba3a44f0b0c39a9e77597193c0cf0a3c0976112bc9724a88d8612b52eb53380ba5d152e74ea9aea0999b1d3eacfaa5f352e37489cc61789ce54b7cd7617252c34b08bea00152cf33684c22a352c381780054afdce66c885de731476f1dba4a283452b71d8875283452b3328891e33ca45d249cca22498c894a7c35684a50db462a365175c5d643651831759181173c5d61734f6f1758f6d4a6c5d67a84eb3175a2e921bc5d63ac403700d886d266c5d6266529391d886d1c7c71e21b4a0b282886d190c64221b4e833a0886d306cc1a21b486b17588690f0c5d60f0528f175a12d1b3c6ce21b46c717586c52e5c5d62e54d8f1758d8d076c1da21b4cb31758cb130dc5d630d528317595b549dc5d64fb41f717581f549ac5d6576525717598ed492c5d664b523317596b5284c5d628444a3128886d068c1a221b48b722d886d0e8c5d60e84a872a1886d23cc8f221b522b65d886d489c5d6516521f175962d484c5d655f520f1759499482c5d6535491b1758919480c5d687b43eb17583e947fc5d64f8472717587250f7c5d60f74a6b1758a69475df8e21b48d317588d1474c5d64b351c7175a695415d05621b51bf1759ed146cc5d64cc51a317591b1462c5d69484d7b1758d79461c5d69454d7f1758d7d45fd29221b44cb17584c93ffcffe21b5177175960545cc5d663d516f1759931459c5d663a515f175a2e12b6c5d62b6515b175a16d12fc5d612f514b175a289451c5d682d5133175916d449c5d67ac511f1759e11445c5d678750531759051171c5d6171510b1759ded18ac62a21b4623188886d129c4a621b4613184886d187c61e21b41e7079886d181c60621b460f183886d182c60a21b44c317584c112ec5d612e46df17586dd170c5d61704da71758da507ec5d607e45cb17585c9367cd9e21b41d3074886d077c1de21b45b716d886d1a8e60630846031a88601437e5ca01350db0af9f2d430d40e6ec86721779bae29e9cc942cde4e45f509f7509c6e17d9ced126d8e61264ee335d8c9100dc0363b8471f00d871d41dc0368b34ec700d8ec53a0c0363a044ef00d84ed05cc03605c489f00d889d22dc03622d506f00da44d417c0366274f8b00d8f89364c03636448ff00d88fd415c0367a1504f00da15140dc03693d502f00da48140ac036918502700d9f99403c03640b4fff00d9de53f9c03679f4fd700d9fb53eec0367e04c9300d8c91013c0360134fb725c948a22a8d8a83b4f8f86e8c313dfdc724579cf13ddc63e90185c93dbe1e218f4f5f3628ee757080ba5184ea71b2961a5754e5f3ff8ea50edc61e78740470ed92963c080450edcf0a011434739f847e12188760e087b5011c3b639780466b48345397cee6323847a31b84861cea02a3974cab120847a8be8ca93d6cb8e89a4f5700d848287a4f3352880ba5b540373cca57600da3de4a792993d1c81682e88450fdc3f63f24f333bc80ba59f921d3cbc91e6b34f0f5f297be22a97c120fcf0e56096f620f96ed3c3cf0e20d8fd53c3d66e56e4ef71aaa5253bbd7d202e94f93b9d25602e92093b8c4824454ecf55880ba5134e5758280ba51d43230c89ab1043ce560434c4b312939d3acc18a35f9dee2ee499b8ca9ede46843f77788fb20fd899a12d4c470f3a13e88b441b0f384190c6cb2638f831a8cc42ff0c482fe004482f3008c4663e471f3ac9e7e01388061c7882d2ffce962ff4da3080889135cddbe8914bd72f59b4238d8e9a8844a432d49c5d282e0a63688bea4f38e025208d7228242130848a413b1dfb6841429303c82913a8c8f66574e83905a195398c9d665f89d92bec02e2be4b7b03ea48512be6362de84ad195c6567fe8e31395d0b291c46436608641)) (q (ReplayFast.packedGroup 6 0x5e841db0e181da1d3836776d81ea2d18a09076c69209881ea9ac83862a3872e07681e620c89461f5842a1078bea301a02a308a0a62b887b622f8df635b88c67f883663ad8c6e1ff870a41d48c7378925e2cd48bf1a4a6b282987b680a889f31d8b3520cc1ea0e1a02a282472f6bca26d076e0a60e1869210a81da2a389de1a3e02a3e441db2a1897a2a386929ac81da18f85d24f4994d0e1c6929ac82622faa02a231915a0e1a26e1a3a0a6098915a853891225e872e1edc2622d780ba2b3472f17281851a3d1164b389dd0e1c2621a488c64568426107842a80a889e07aa6b22fa8c0625da5320cf8c228298ae22bba11a853891221b8bae094880a03488321ee83861ed872e1598c6663281861a388e20a08d9a22f9b3920cc80a2fa8c222b8850e07a898e301856618f818637c8dea26f924620c81ae6ca9b366cb92b26c949b306283a11c4c70a1c487cd25dc2621a488c6456a6b20eaa0a684648c71a4841e10a889e230c26242f48bf1548a4a313489f80a869209089768ce826207a8bea22f8022230920248c8096398889e40a8a6e7f88e2238587721ce8f324ba85967379cc63669e8d230c9762faa09e27683a22308f922ac8dea4b248bf25d8bea456a0a6853485786081ea27089cd213d2c6771481f60080ba54a46930988aa10f5c74a07addb688d8b560f584561a481ea02e9db62bba2362fa9fb28f7a116213954254a94c63bb8a3a085881e6e2842a746484f3c181e91a4c1ea02e83d695841eb76d8b5607a942a07a83d64de81ea54581ea2fa9fb21a498028f7982628ea02a60c8a8e0f59db62bba23622f8b9e2298f5a5c38eda1bbc216231469307a83d676d8b562fa9fb28f7980260980f628e951606b9b2a2e59ab1103ce363c241eb10386921bb81ae07a9db62d5a02a2a282f91bbc69207a9db62d5a02a10382fa0f58aee2fa9fb28f78a8e2e7a1165f59b425bb97c65ef91060858a3a22f88ee43888a626c89f91a4c1ea76d8b5680a840e0be83d62bb8bea2e7a11638d919e4d741eb0f59db62d592d676d8b5680a840e0be83d62bba2362fa9fb28f781ea2a381da50794162e78a3a38d93f20859d4a6e2842a0948eda77c8f5907ac3d676d8b562bb8bea7eca3de50794162e78a3a84593f207a9ada502440f76d8b564eb83d676d8b5680a8bea7eca3de2e792ee154950254280f62978a3a103a4fa6ac440f94488550f5ddb62d58aee80a8bea7eca05e1bb86922da83d64eb9502517835610394ee35694ad103e3de542a4c680894ae36a94de1058e6a2a943d72fa9fb276d8aee2d5a05e80a86ee1a485522daa3de37e941e50593ca10393f208783d6213a07e2f2440f8f7941e5029346931a10639a83624fc8daa2058aa61034dfb38d9b427f5919e44693323cd9ea92dae02a76d8b561a485522faa05e8f79516609942a5748be20c38b6a087970d1a4cbea7eca02a1bba05e76d8b5602e8f064f0946e1a494fa35694c51a4e3de02e954280894c61a494e51bbc6ee3e4917d359c2c60554b5f2d78df907acbea35f8e62359817e02581e9359cd7e2fa89e20e89db62d48b462444c476068a466014ac7068a02a4b9a3de96f83423969e8e3bd861a29dc1a66f0461b3ba97610d2ca16288842a65341a32a892e68f781a20d2a02a7bd434b06892e62b141a306892e660581a24b9a3de61081a24b9937a06892e657481a24b9970e29d81a218592e6545886608383ce06c8fc62f241a32c98a760d28b5606892e68f786163ba97122dd951a606949e5d9861a441825a9148d65186ce362c98a7e6fd88a67658af9179c0be3d5434b4b9a3de1159ad2154834a610937a5749816545970e50a861621981b20c38c450d2c34a4b984566b481a28f785e6494861a2e78c32392cb8a90b461b1159ad215485e60629f3a4ae9ea68de9ee62368e36186860e39295c25419f2a5064e4b3928e39186d01a18693b2396876645052531d3925206292ba8de84a23969e8e186525320ea24a407d2f24079ade0a19b49407c27a957483b4079c026d4827269645e73ba937d0d2c45635f920a092caea30c41a30688dee38b8b9e0628b8a99a41a309285e6068818a7ce864237993ed068c1a24fa8a19068c24a179883a190925202381a24b9a3de2ba8e2e36a8c32115834a1f187c23968ef63ba8e96574951619897a13bdd51a60d9b3e5d9434b09285e620e864200692528918aea38b8c321158daa23d809606892e68f7932a4e8834a5c4981a6019836593820e22a80fa690434b4b9824a179883a0689252190809623da3de38b8daa2ba8c32115932a4e885920d297065438ef659053a3570958656f8c125588a461aa9d010d2e3de4b9824a179883a06888f638b8daa2ba8c32115932a164834a5be95023bd96350d2e3de4b9824a179883a06888f638b8daa2ba8c32115932a4e894ae541834a4f953a33ba8e964b983ce198a6a25e887be5d8532b4df93024bb93664dc8e9619883ce9a893561ef934d2becafa6004e4b) (ReplayFast.packedGroup 6 0xf0c3c23698fba3718ed52e5d2723824b8337390551dcc7726b1892a75747732488f2d011c7720114b7b6c0a65e6ff4b6f7089bfe17e9b012dad36237f4a4f1d396091b4ca4e0f486d1293ca4e5174a2732b8a252d8d54a02e98312d7c1de4f84b2f2cb930d2bfd81602e95352b3c0ba01248534fc940a214942d1adc1b22f786b669b88aa3164ab383a84b5211c81693388452a9c9f21a297212a7d17a4d58aa24c08a862a88b9d2a1d2da4de8e6a0d88be64dc8a9e2a193652a8d2da2a9937245e92ee4de8aa214e82e66d0911a3cda0227aa93552a8d35e2a9937245e937a2c992ee38d8aa12a9e02a45e43530d4a02a4bb935e4dc8b2638d935a2a8d3722978e9a2f883d2076a3de4da936e2988d2d2a7ce364bb9fd60b983ce2d48b2639a8bd20d88c022a7930e807933d2a7c1423528f192a1d37a38d8bea4da8e868f7936d29cce0a4d48e0119cc55219c81b72db81b51edc7b62d782e61b580ba03f8ead29ac0924a349e72798eea1424a4b5fc8a325fd4a0b60a937e28c981906dd2ee06d9505280cef236b49e74df981a3118a3263f9829122c08605581462d48489278c1da28c932e3bc981526ed47a590963658e876a26e41e312081e1276caee2c2895a82549d73ee9a723f58ed5270c89a3024963226800522cc1da00147af117877d1e0c4661df474336187ad188cc320b0a659173c1d657a44bf0b0a1410c7cdde02e8dc10b9d2d602e92d1060c0be01340ef4de80ba4be40a32f6a6b501dd1e602e91e1019c0663d481c602e830247e91f23c540530148566187809262891be67d8052187856602484c23188eb21d480ee17399a2471a2024c98a660288f9246b9a06672991e67b99020b999da1d080760e296c662c40772258076060916a42940ef2ea8ba641e880d014c0522998a720c7a43203b431f338a4d103bc566014878212f8621014c56629980a23e487361d887521d98782188820a668805202e9a0667691ae63699ca6478a6a32d964206f82e65fe80fe954405333684c20148a660288f9211c99da46b98da672991e29a8896549948605982e603b80fe0c747832e18a660288f922e889e628040a30288782339876693440a329987825a7896215d91160288ce6877875222c89c2239847a27681da4c649c31e09116299969e2e88b864a449631e08af62b88962445857225949631e080a2299969e872857225892ce3824963299969e2e88af62e18ae23fd861e27848b318487de866445b115a23211647832758762275876622c87822708af62b8932618789620afa65922cd9be1e091ae22c847a29c8af62b8895a255917228248b311e8a662bd8ae24dc895a67988b209e9901282c11e3ff47832bd8ae225689d62828fea1e04a0b2708a0329991ae5b499f663689aa67649d72758ae22bd8959276cd3a65949d72bd8ae29478955273c57249549c32e88af62e18ae227589da256895645c862926fd42202e93bd269cd6236943db73383da73b473b1dc873a0a5497f0cd8a9d06ec1ba6b9497b336809a13049773018a662f981fd249cb62579821656449134a6a139231cd6a3368da51aaccc238141ff35f8d7a07f85c1186c856534429721594d221589125668f32231861a5d582163c0975e076975228c81b20ca87ee8208f7243382f6038829698886aa229961e1f9975a8288b81244c8563c0975e5d88eea5d980ea24488921f349132158f025d7861a5d588c6076975209894d206c8a32235e29a6ca461b2158f025d7a3de1869765231c856235959a23194d2383975e076a6c269da6168ac97525d697563969e8e0d089a65d38a2a6f248d7001885623593fa80a975a05294d1235e61623143f70f383f688b48c7215934d22fcd86486489f098a659226c1da996485702e8899213ca3a2de421328e8211210e29232e472f01889250d1c3463e2469f0a99bcd1a4c47e4e545071208d0113cc4863868c91136cbe61c144d3120939911dce7211d446f13c84d1072cbe2072429f28c88aa0a7827e09c84da77343d75b4953e549a3e685543a78f0969e85788d63188f750d9c69e923429f24c826a18941d7075938e4c1821e4d241eb2e39689076c3d6076829e4de8eea07a429f07a8eea2fa83d60a7a05e574429f0f588560e28a92052951507ac3d621581ea2fa829e0d9a05e5754367546838a0528a910a7c3d607681ea4df41db88d846e80a81da0d9884e1a6a0a61a481ea9ac83a61d285521cb89ce06b80f60c3840e141829d1cbd50a52b93ae28095190e9c81e0e98552505840e54046875fd80ba548446f11ba02a0d9a0a61a4a6b20988a8e1d38df605587b6227446f2faa02a0768366213a0a61a481ea9ac826237a872e384846e1d38156175c7b62cd446f25e8bea308a02a384897e2eb8ae230183ea175846e3db45d725f82621a185d65a4965a09d90951cbcdea27889d602588e23178afd0d9c72e0d948331f4a28e1f3472f82981da1a4a6b209883922e584391c2c84252b43875e98eea)))) (q (q (q (ReplayFast.packedGroup 6 0x5896d229691ba43f90fa31082fe01943b70739aba063807a22c8262125849a75384ca49c83b60aa9c766e49d42017853232980ae24a81063d3913a34d8cee4878501132c49a382449f78c969e3169995126c8b21258096332849d125c1ce063807a22c84967538cca126a5aa005849f1189e65126e59e0b44497349818e01e84966e4a35e37f927244591d218f44970739aba750892a6cc8056063807a098820202b82d249c911671d863e14c8ca632c81064169d55073c18e01e88b209880c607382c60af92720ac8b3296a85025598c866cc9b927559d4e7508c5e27c91b218f90521719f2601b9d362379e6604e85a1073c1ce06380c601e955e37f41cf06380c601e8759063dcaa0639aba1c388b272a818e6ae81ce74d9c421259d4e73d852233d807a098926644590ba173449722c9caa0639aba0739d360b180061189161073dcaa0639aba12584ca753818e6ae807a22c9cf6148849a6e482a20ab9b3218e8b6a75081ce26880ba58e449b1488ca233d849e401913a34d891e750449772a818e6ae88b2098849a71d855e73d8c5649985120a89b9249d865a7b58495157dd420639aba22c82c60af82b237b9b320019b9275589a21248aa5126dcaa0639aba22c849a1c39b31126e51e75089a212644df1979e5a1b0800a49b903d126c4625b498ce1d891ee756418f01e8262063851e145852673d9c7675392724c9918244580066cc9d427569d3630589a232d91b9063c07a126818e24384de74d84ea3a79d4d13ac8b21189e15137c922750449b018805e0169d3671d9bbe339a375063c0b201e82620418f4e44e818e753872e82a8c8a74d9c763278ffa1d99d59063c26202c81063d290423d3910201e88b275080063058a5a06392aa3339d362689b3249293266719cf673586461b0418f063846380a8005063dc7609880b20418f423f88f3e793849a0638462325a359126c07a37b8006755a61633f87d21dd84e9118dc7609880b20418f423f888b2499818e07784967999d35063c26273d8c564998ff24479d5501ec8b2098850e1b69cf616f9c76499818e7538d46352a1367509d3632f807a1189aba2489c220a99b9202b8a521268f3e1cd9e4e1579caa19684de1dd87ce156e61600144631b685be118418f1b685be499870e06344ff1569ca9063c4fe6e486da16f9266315817e73d88b26ae818e4479d563659d3602581f9063c4fe6e480ae16f9c7614382620639d4113fc6da16f84fe49945cf6e482ae70845bf15d9695168dad216844ff0a99c21132c2c670844631c39265117dcaa1978e4281c440f147853672aa59e753420b1aa8da507dc63a4998e023828ada45c82d1043c0ba436810e07d820a103a3de0958dde6b984fe6db420b08281f604390da103c0ba076a3de11881b63779ae50b9c1da231420b043a02a1b781f64a2810e08281da244420b1b781f60b980ba0829e8e6ce81ae1f08a9d082c6de1f182e507dc89a043c10e436845e99681f602ea37291e8dde6d3410f436845e04387ae9998b6d043d0da11786c61af85be062801a02e8eaa043a076173901e08284ca1ee8a9d043c18a117840e02e8aee2c28e7239e8fd619c905e3358cc237a9c1a25590f204346c719ea6662de46bf4368eaa1af92de3b546bf39c8e7a19c86de0e885661eb4673117840e1738b6e41788c5103c47a12086790b9c40e101845600180ba0b98bea06da65a6c042e7103800602e86722d185520f384060b981ae115889a6c042e702e82e67f2937919cc40e10184563098005103c40e4368455103c00602e8eaa30386c61ba93ca57481ae10387066c08b4628445f32789825173c45e17c444329b86be1208d6a324433f33389d50b8c6da0af9326445895d078c962064c2e257881e206481da49986de18f848252c85ce5ae8df60cf8ada4b7918a7fb83e2110801a1d28dbe4118a0a2178385173c1da37b8d4a76e874a279446335f818a2b6a6690b8c1e206481da49986de16096ba0b8833f06481da18f81a217382563a295ea756831f0c78f5d0b8c8721d281b68b6939260541e3064863e45785c24618d7a25d801a00e81e26fe88920cf873a1e38725078c63e4f78c62170801a06481da25d9e6646195ea00e848257888fe4d681e220f8ea61b292e624941e32248d9a0cf8671064c63e07895e2118915e170918635e819230282e2211446318f8c0a46287ad075cdde3c181d5078c63e07885c21eb887230241e318f818a078846245787ae94e8c09118c1e218f818a7fb87ad078c03a18f87261cc863e4f781e23028862118877d1ccc63e062819207885be21e8782356a5e51c9c7f21cc93dd078d2661b7873a18f87821eb836e1f187c24518726842912631881e218f45cf18f81a209585cd358c71655e440b0878409356c3b21194d2f41b8ed5060c07e05d818118cc6327b146b315c86b1340c58a0544c6735d8ec5063c05e0634c5b2bba1692eac0ba3bc954e4f191de2dd4ba705f81da07e4ba32b68e01) (ReplayFast.packedGroup 6 0x72a85462c19faa7978b5a11ba349000c0120099aba0168062000856a07140030099aba0209b3201680120189cf619786c240f903a3c78f5244b8002002857232681c1009c0826cc9d42016801203880560099caa01b9cf63fc84de24389222639e3274d406f004860601c9cd5009c0ae0209b32016801236a806202c9cf6181853e5809e5e735930a6258d1e19f8026748838201b887636c932101bdd42753805a0048daa01899fa4c5806e453810502cc0ae020805a0048daa018869a18e92ba02c8666748842a70840b32b2930902bc0826cc9d42016801236a80626e4816227c826e0739caa02c9aba02b9bea735860673d866a4268f6a42040b311e808615180b5020dd420168012187861273d9cd60209b9209e9631020c012187861236a80826ae8dfe004857a0604083004861e73d86127358652750828a020407702f80d101cc05a004861e1fe81666cc405b004805a14380760639b3201c9b9202c80e709b9d4102cc50e018805a1b780726e4801218180e67354077016801202c80761819cd501dc012016850e01c9b9201d9aba6cc826601880e71a0906902cc50e01886dd01dc0625df405b01c9b9214380120189cf602c80e66ae80ae09c85360bf8076753861223c8cce7589cd61d49bbe11c816a7b19d0a0168221039c01202c809273d80726e4850e11e8daa0189d422b99341034e2de70840b301c9b9273d9b3209a866a020407314380b26ae80721039cf501cc01202c9aba0349b32143806201c80e65809caa1b786067358d5e059867616a902242290867a69d21039c0b26ae80120349b32015850e0189d4e1499caa27a9e5e11180aa7358c5e7489d0a1ff9e4211c8d5e059a37619f933a16c923e6ef80e6088d28640540d31438062034977e73d40d30248176143806267d99fa14d851e7539caa333831603498ae1a48d0e75887a61e8837a353893e3c481ed060c0120188086889847a060836a02f814e2d68daa67d99fa3338316250894e34183262c5a2ca3c48f5a764a4a63878c91063ce4618740b3004850e018808644aa22501cccfe33c80b1017c0964a340130049c7636a8062750805e6ae80be088822a96c857e063a6766ef9d4e01c8ca633ca0d63fb913a34d890e247814e0229d3508ac0120179aba499822a13f80120179aba73d92660c09c76753807e018865e44aa11a243899a1394303162822b44a8849088dc760889cf614b8512753856272a42231439c7601899f667ea5b20639d4e1469caa11f9e5e6258c8634787961e4822240d83c618f81565678ea294a418f01880be650818e18f807e6a883b5063c0be018818a419a37a00198fe036e5be05540b3753960272a405f71d818e0179d427538ca67e9405f06380da73d9d420049c765809caa145805e08a9cd5017c51601790b202c8fde0e2848e1cda68108ac58275080621829b320a081c71cf930d063c0da73d810b0638062040c5821b740b319d96624008f4a35780b2042810228e90a9063cdaa37d40db36a869a37f80da004869a31580620639caa4ae959e967918644c9f2621a87c22b18465063c69a4999c7614a9d420a2805e3fc890e2489d36332809611888e1036c69a4999c7614a9d420a280121179d420a280821999d2213d9c21020c06241a401312c9d420369b92004860a7359ec6408908a1a08d5e0209aba27c83327538dba4188cfe72a40db0209aba018a675020c0126e48062020a65a6e48daa0189d42919827627c936e02e92f5020c60a73586820189156750401371d926618f84826e49b3236a9d4209b89f20369aba0049d4e01b808274d40b72b99315020c08a01899f667e857e9a38ae64c5851a72a925a2529fa9004c0da6ae80626e49b32750826e01d89f2120806a058846a36a85864189caa02d868a08a8f663d890ae0048f520639d3627789a24e188ba0718ae60c080826ef418f118a335036db9275089f26cc826e0588daa1259d4e06380da24384e9063db926cc9d4209b806274d89de4e089a27709385036dd4267d99fa036850e1459caa343991255786e61e98016118893e96640db6e489f236a80620639caa15580d9125cca633c853224a90090edcc3200141cf02d868a630418f02d868a7fd41071279d3502ac7527a2407b45b8611019ccc613c406322c818e0739aba0ed9d360189d42248806673da5aa257807a0aa9b3226897f202e951d01ec18e01e80620199cf61d69d561408c720ed81ce96a895e7539aba74d9d4224882626e4967627c806e5c59b321a0907a7354067018818e01e955e1a6875a37f406306380d26e480aa00581ce6ae83b674d806201e88b20989d42248806673d82d20b680063828e02118a616305844e8c3921e6ef810614a9c763caa1860c599c67489d5a1d4888e29e87fe79097c9041c1063b38f4e3d291024108a5608786c10bfc53614a9d4e45b9c75019d2720739aba0ed9d36750892206380d26e480aa22588b20988006118a616305a30e4879bbe6cc89a2)) (q (ReplayFast.packedGroup 6 0x95a8202218810e36a8dd61e798221caa63e1f190f60168f86213418303e805905ec17a2aba5c22648b7e21ca4163bf90da02d82a636788a229c926505ece0e0438faa0589a765f18bfa53b8eee113a6c2985a64e1548bf25029782059c30e0d78e6a0e641633c18eed049cf0602e804a02e81268f79541049c12604381623bb80ba3a692fa28e81da0099536361897205990e62d394c5059cbda43491c226b8ebe22988aa38a9922552416302e92fa28e853a4f0a0222ab94c653982021ab88f9049c44e0498efe3bb412702e862e539a61602e877604393c22cf8e9a69d9542113a2366b49536552943e18681262fd83ee000412725c810e28a88aa1858e2a3eda17a2b7819e36186ce1f4410f0438f06207410f04386d600181269859415049c10e1b5800604995be11381626b497f9058cafa5408a5e22c97f2001810e1b5812656f9a761a189722fe881e6d091062d289925ef41275be950210184625fe815e058812692b41635be950213897bd057c30e2f8885a46a410f2be810e56f82620019502076a3de5fc86862928bde06c815e5fe8a5e058941614e97be0f48e9a0098d868ab4163540815e5fe800607697f206c8a8a207415f00181da5fca3de1a18972292810e56f82625408a662f99e0e5ef802636181f1043d6fa0839502101810e868a4522f297be049d78e8088e5d043d5020f380063f28fb268681da5fc40ef8988fe5016c00601680ba03b8eea592410b0c38fae0fc41070c386b503bc05a02e80ee58d81da58e964e592a3de58f81062cb828e80a9641041c05a02e964e03b9636076963a8f7963e28aa6164f5a02a59089ba0c3927212b40ef076805a02e964e02e964a850a3de824963e590876a2c9810603b8d86009410702ea092590a6168ac93d67f5956103bc0ba58e89722cb930e8b98a32558a222112830e4f5405b016947903adcee6a6892273a40e76ab89aa68b40d3507a63650840b72ae8872319a36502cc36e47f40af6288bc502ac18609d81b9020cb560f24047121804501dcd9a4bf40734a580ba485406f03b935a3c183522a893028f7936e4bb81da4daa02241a8dde4d58a86216841a7ec8fd204986d5018dabe6ac9a2e3559a61009e3de009807201d8062499863e01b874d018c07601c8062009a3de076a65a8a6874e190913601f8aae0759a3d01dc0723738dc601880268f781da303847a01d874e12aa28e12983fa23f8fba29b808218ea29a493817a2628be63969f7e02a81d621c88761c840ab15c9a3d020e3de076819611d8be639684d27df803a1fd407701c80268f781da000a65a159863a2b6915e46281d66b985fa6db40730098072380856e37d407300980721d38e0101cc1da996819218f848249aa02a37d8e7a39ca2163518c91018c0260188df61608e01018e02a03880268f781da371807201d863e996806101dd69e01d874e37ba65a4ab842225786d62078f062924077382863a152a29a193843a41a407380a80e2009a3de076800201c99c65a780761d3a28e38283aa3969a8e35286d649f9d4901dcada4b7915e057918a04381d66e19ae62899b8901ccdc68f781da018a65a01bcada45795ea46281d5018c0e2009a3de076874e1908e0a49984d60258d4a8a68aae10e81d61b59b862489b89015db1217b9c89009c1da8f780260188256075805668f806e2e28b8e01c9b6214785261459b6e6e39b5a1b78dee7c2847a181833d01cc06e2e380268f78256075805668f81da01880726e39912557a0228e5802a65c9da637b863901ccb8e14d85326db9b5a1b784fa18180aa5a181ea21e40633b380624c38b6651e406f0098b9d015c0268f780566eda3621bc9b4d015c02601583ba8504057115a1420554027009889294487d1009e3de076a29a01586de96f87d20d180ea00991d501ac0be9568251018c0ba016cf0652340578f781da8a6863a499906602f80261f4967a1d887c9009e0222f0a3cd004d80a4da95c25fca1325064003001800201880264b6a3de0044027000806202ea561004c0020188aa20958dde6e4400b02481e62b68c55000c0060009cf675082866cc827a6e4828a6ae81da8cf40030009d560159aba37b9d4e01b9b9202f800a72a8cf6004805a0099b320189c2200ca306748807271d863e01a8ca6835927a3fb913a15f806234d800624384360554073181856a735866e39540130009d560099b320029caa018850e0049c7637b88b2750800611882825a79aba70883ba122406f00980e66cc405b0099b320009d5601886de0159aba15a863e2b680e66e440570099b320a09d41009c0027558dee0099aba018805671d9c220009d564239cd60029caa753896214986e23f79e4e45490a21ae9b91015c5665df4027708800601f806215f9aa20ee86f200a9ebe7ec40130009d561468dee753400b0009d562cc9aba3459d4209da0da6e4400312c810a750801201880826cc80ae000828201d9ab9000c0ae004806267d99fa0099aba0218002) (ReplayFast.packedGroup 6 0x7fc418701c80ba531817208781da2bfa02a25c8b622f3818604388ee28a859e22a8b2243990ea43490c626b874224b41870768afe01c80ba53181720879fb22e38ed68e58e6653988ca3f39072061a3fe7ff8059061c07202e94c605c821e10189ee4be82561bd417327b807202e94c651b817236a840204981ba8509fb2061844e2e392fa1bb8edd05cc17206ecace01c417301c80ba51b817206181da2bf807202e94c63bc955a85081c6824844a11394e62d893c24be882a0d79f8a2ca86ae08588568908b7243a90f63e79032809839e1a5805a03884ce35284a1061c1da2bf807202e8a3228a92fa8ac810d05cc1264fd407301c937a15681d650a8006061817205980724de951680a8b6206e83be0768afe3a4810e1eea2b228d41bb00180724de970e545862e80895d21388eed061c05a06e942a05c816601c937a5c39516079844e57483ce4a98fca0618fb20c3a01250941e705c81665459ad22d8a1420438a2a95b41d701c937a5e881e600181f2574844e88d8afe07581e600180724de81f28ac95d107cd7a2001942a05c81665c39516087885a22c8afe05783662d8a09204341e701c937a079845200141e700197a201c937a8d08afe85081d705c81665c3810e00492366104173073817257441cf01c937a69d937505cce0e240a02a5c38e0e240a3de61088663a581da2bf8c0201c937a5458b620fda61650a40734dd807254595d25c383ce0768afe05ca3de610968298341738b9816501cd5160768afe06c8bde06f82625c3844a50a81d605c8166085897201c81268248b62020810a3bb90e294b8ab901cd70e05c816608581d601c97a20768afe61083be2178e6e89090ee4768bfd05cc1be112942a07380725e8970e8f7984221781be54581da2bf81b20988171075c0725e881be54581da2bf81b2098970e28c850a059a3de610885e05cc8f62d481da772842a8b29b2101cc1be112942a01c838207181ce2d49fb22e181d617c88f66559dca823824639d817240ba39a7b99d9638288ce6a841d7073a02a2d88b5254581da2bf81b209881d623d9dca8b29b29075d51606c970e05983be085a2424388109073d5160768afe098810e142810606141ab08581aa2d341c70499fb22e39ee106fd5166b48b6288da1422bf810e06c837d06ec1da2bf418780a8b6105ee142001416755080ba609415b0caa491004e02a004408387f990a00940138f781da05e81260438012056806e11580820f38166609980a607831a0a59bf644490ca4638161059c06e07689fe0618b625b48212820979a03e8165061c06e28e81da070981608497928088e7e38d97c22b58e9a22f8025020e3de0768081056e3de076817a049810e98582fa297815a57495c25718c124f28bfa23b818612d83d2441833a4cc415b98581da0f3815a071818798581ba0c3942a28a88ee38d8ac2061870106ec8aa28a8b2246484ae06f9271056e3de076980a98c941d004e3de076817a049810e004a61630c82fa2bb8c2e2e38ed63b68daa205815a06ea4ae50741bb98581da06e81c7052941906ecc322bb8c2e2e38ed636aa61606ea6360c39429056d5d257095c6320a051004e3de076817a049810e004808357495c22fb95c60a395c9004c06e8f781da05e810e0f38012609980a2ce981d004c06e05e81da27f810e00498320709815004c10e23b817a01b83ce07689fe049821284c8012820815a1fb81c2038834e0bd808226f401301ba3de076810e00497927f18e7e35441c306c832a22a90ce8e4417b049810e54581da8f79506542a02a543817a06ecc322838aee30b8daa488417b076950680a950e2f3a3de5428a2a23b951605e8c4e1c08fb6061e052349927291a417b2f3950a51792ee31f8456084829e53791b6059c7c201641631f18059049c16205e83d200181da2f8a3de049810e3a68166609981625c8a2a0618b629b08aa20098d868f2418728a89722978b2222a8a620284167001a02a059817a0588e9a0f48006076812604381865e496d27c18d31061cbe28f7a5be0be8a5e6fd91064468a623f09796686862e2a8416705e81623a683d20018be28f781260438186059a5be0be8a5e38d9bf6441911a778910e2988f3646991ca507a22a6828ebe3608aa23498d862e541678f781da5b4980a38d8bfa0598d19061c17a0588e9a0f480060768be2049810e2d18be69b08c2a2a88026361a03642d8e2a3af91ce3ef8fa6686a22a506417b001a3de07681260439516541950a05e94de0618be69b08c2a2a893ae03d99ce3e590e21c2859d061d51639a8c4e543948a3a191060d790e24eb8da2167417b04980068f7950a0769506545810e7c1a3ce80a8daa3be8551058c10e383817a06186fa3ea8eee05894ee06e940a03d94ee076a3de5f097c606c86262a441bb043844a076a3de5f097c66b481b20a397c9058c162061c17a38381868458e7e14e87d221ca416063d0da22d418721c81268459dba21c8b12761846631e8aa2))) (q (q (ReplayFast.packedGroup 6 0x8f781da3728b9e09181fa18e80521d38c2e7eca5be0758032359a30606e8ad21d7a27107ec1da02983fe3748dca07f80ee3018bc207e8ac507fc0ee01180362e541fb11e85ae8e78fe640940ef02981da07f823203b809207e40ef07f80a6011803603b86da0ac91167b9842204341ff00d804602981da29aa66603bcdfe2b68639029c04600d8e0a07f80a649c874e2e7a5ae7fb87d1029c0460769fb278c810e09ea3de07f80a60769fb278c810e01480463019a761b680ee021842103bc47a13084ba31883ea6628bb203b40a72eb80a507fc046076822a7ec810e78c81fe187889a0af842107fc1da08a9fb278c810e014804600da3de301823a07f92ae30b824209ec6de15a8421090da760b1888601d877108ec1da08a9fb278c804649c874e0438c222d58156108422b011803638240470769fb201180a6261822a01b823a15e856e39385b908eccce35393523428a2108ac04602989822ec8bae0769fb278c810e333847a00da3de69d9676353850e1b6857a0b499c632481ce221807603a80026aa9cc63489b81029e0fe28640477ec8cce11e803607680463728dee4d483fe30b80a608e82a618e8ada2f08b5e40340a70118c222d58c2e0768dee3748dca333803630183fe11e8456090841e4098bc23938639011cc2e02980467ec8c060688ac6107824610a822a2eb8d7e8c5a39e53d8e8108accce8ce8a163538af621ba28d029c0a60119fb200d863a15ba02a30b8c222d58d6631d81bb00d87b62cd40a700d9326380404700d8e020ad8c2d010da9a69a85da6a2403700d81ba379822238b842a8f7888a63f8cc230180429858b560dc8b9e2e187c24f640438f7804280a8e5a01283421d28eea3bd404300d81ba379822238b842a8f7888a22198fe80a8cc237c86fe010a10e2858bae2ec880e166822a1ee8c761ea85a6016404300d81ba379822238b842a8f7888a63f8cc23018aea2c38af61ee93d900dc04200d827a0ab81ba3798b8a28589068ce8b922e381da63fa02a8f0822238b8cc237c8d868f782fe01185760c0997e0a7818a78080a61c74303012810e076880a32e819e0a9806e0c0874a154831678d8e2a631431772585510c0c04a34f8d9a21482fa0419e350bfc1ba330827a2e2a33a37998fe353404309e81ba98582ae00d967a068806e37998fe04381da80aa3c237ca3de010403709e8b8a8ce81ba37998fe3308d4e06e8df20768de638b82221a78caa09e8b8a2858b0a8ce8b922e38cc28f782fe69da61631480362028cba01d92be8a342ff01b81ba37c81da3798e2e088869e09e82ae0ea403735aa52a00d84f27f4403735aa52a0a7863600d42af06e858a06e8de638b81da8cf82220ab8b8a285890663f8df20538156021a5be0688cb909ec1ba379822238b8c2209e82ae650427b06e8de63088aea2858bb22eba10e2d581da63fa02a8f08e2e330827a905880a201997e08a87120bf81ba3308c222baa10e08a8b5680a871265f8de607698fe8f08e2e69d90762b1875602942ff2e7904e0298756314427b06e8de63088aea2858bae2b8a3de3018db609e9a7601d81ba37998fe04381da80aa3c237ca3de03a9d267318652036427b30181ba3088ae23798aea2858bae36d98fe04381da80aa3c237ca3de01b804303a80da010828a69f41bb07681ba7b9810e80aa3c2108422330c8c2e2ba9621075caf21098c31041ca4604141cf203880a1c58889007e37600784c686187520de9d9230641bb07381ba01f81da367889a0ae8c3207e8aea2e641cf076822209e8d9e80aa0f2873810e0bf81d6055874e32e92e680a806e8f781da06881ce1548e2625b9e350bfc1da80aa0f208881d615c84890bbc9a6381427b09e81da26982220bb427b088827a0bbe676381427b3348cda09e429f35a85ca26c801a00e87e909ecdea8c7965e3a2804908ac1da36987dd088c0e2088420f154820e012422369da61680aa3de01292e6154820f2748eea546942e07cc35681641bb06e81e70a882ba30c8e4a30b41bb06e81d70eea59106ee02a076a1ce98b40db4118ef23c1973d022e02a0768e0a37d808a33aa1ce036863e0afa65a1d38aa9036c18607881a21d380d9061d27298586da30e92dd022e02a07696a6022a14270b9dc9023cc5e3188de280a81da0238cea02588da23d8b52772a33e717408f3178c62378a02a0768dee3508d46315805a05f81861ce808e75aa6168c3850234085a5061c17e80a81da06e81864f4a61689141bb076808e75aa6160bb41874f4a61659e81a104ec13a04341731088167257810d011cc6e11e8c8e394804501cd4f202e97c5012c1ba012816601c80ba8f793f5012c07202e804a01c80ba4fd81d60618daa01c80ba531817220d821e0768afe89090f63f6a48e4f0a6164bea1a26778abe3bb41d780a8b620618daa01c80ba531817220d821e10189ee0768afe25c8a3228a92fa043a6162d493c20d58b2a9238fce3f48f9e43b9f6e28188ea2569c5e4049626) (ReplayFast.packedGroup 6 0x4c784ee23f85d230e8f266fe408b0838067012803602e8ef2412858e55193c681994c9014c1da01480660b1804a80a808a07d8de60b989128c78e8a597408b022a02a012806611384520b1805236a80e200d81da0658482301808e8088eaa16d80a603b810e00480ba0418d862e08d9e29b8e7211d84d23078e2a2c5834e04b9eee26f86a64ee412f0438f963e690e2778948a0f54107382926606e935103bc45204f87d1029d6d23b980a650681f254140a703b8ee5023cdce35d8036076819612085d200a80a623f8c923f5887a11d8c1e1e6808d03bc0ba3e094b615093b5034c552297941e5028bfa25c81c9029cd9e228922a9359265022c08a019408f30186a1022c44e11480e280a874a08340670129ad20148d7636a80e200d81da8508c32061a5920438af20b580be0628ada2f0825e7e7a6567618de2384a4ba52087de1ce82f61d2855278d838648b80d1014cd7600d997e05f907a0ae9da6382a5925208de2808804716287d100dc0360118052019806e02292720799265022c06601b8036011805202281da49d8d7e499920a0b18249022cc560af863d019c0660438262014804600d81da023863e068a5be022408f2d488f68b28d71022c0660438262014804600d81da80a808e956a246499808a37b98fd022c03601181da014a02a019810e2d488f6255a1ce3378089023c0660438b5223d8262014804600d81da3528132255a1ce33781e202940674b9890e09880660e28052055804600d81da023a62e1d39265019c90e09880520118036076806602380ee2aa863e96f81a103bc12e029c74e190408f014804600d889a99d9265019c90e098a62e055941a4998a4607b4053060810e80a92e601180368f781da0148aea2c68b56029804a154926606780ee01b9a763ba951a50b932e2dd830e22a9dd9014c182053a02a01492e601180368f781da0198906023908e37b810649c874e01b805a1d683220738c45041c10e3db96ba52c801a24a891e2369aad023c05200d8046499817e0198182043a02a4b9a3de0768c222e38b92023806e0689d6a59e80ef0418049023c036014814e01192664478dca13589062c3a02a4b984828f79a763ffa61602394f62058152154408f31482f21f34067011803602992660198c2230c8b8a851406700d8046029926607680528f7814e374919a48385b675a81a22b18dca3018c2230c8e0a2e18b8a28681d610a8b167f4a54e019808e14140a706f814e014920e060a02a00d92721d380ee0298b3506fc14e014920e8f78dd246685b6060a02a00d81da2c095720e9874e01b81a296f85d5060c14e80a804600d81da23d8b528eb9c5e4048096499414f014848205381a20608c2a06f810e65588f62d49f227709df640ba52a358834906fc052060a02a4b9814e0688c2a012806e8f781da0414183014814e0688ac601ba02a4b984828f781da2e28a16287a1662ba8906062810e06081be041967a912832e01341071548eea546942e041932d060cb8a859810e014814e068806e80a92e600da3de076844a380869a15481ce06041ef52c874d073ceea0124183546942e2a0932d053c0360538b8a28788260538b8a3e3414f00d8052011814e35f927238041530128eea546942e92b8b75053ca162878aea30982b60a99265014e02a011803618f81da014a15e02588f629040ef01b81820434053014a3ae043804600d863e31581da03b965a5a4a65a24a86da31d958d03bc0528eb804600d8c561d380a70438c7610840538eb810e01180363158b3601492721d3818201b4053011803618f8c56078965a0aa82c224a89221248dee089404700d81da0118be65a780ee043814e054806e01480a61d3805a03e8b3607680462f980ee043814e5a7842201481da0118be65a780ee043814e05480a61d38ce22e2a33a35340a71b7856e1084053054806e05380ee01480462e2a33a2f98b8e2e1847a00d8c0616e863a3828e0279a818a2b181a22f08ada8e7824607590761c780a61db8aee364415305380520118be600da61605486da18e82d24b9818a452a28e0a58e5a7a38c5229d415303b803629c80462e2814e03b810e0768be65a781ce0ad815228741cf05380ee04381da0118be65a78222054cdee108414f0118b8a0548a1a241814d054c0be053c08603b803606e8152985814d06ec57a15a8e0903bc05207680462f9969e2e2803623d8b52822a3ae859895602f808637b857a9478c3218ea26e2f083e63d5405307680462f9969e2e28052822a33e8eb405301480ee0aa8036382857629c40ef014804607699c62e28a1a2ba80ee188927103bc0462e28a1e9858a1a2c38aea3729a768ce8be62e48b8e2e1847a00da3de3018e0a3338c92073888601d92e202982963148baa0699bb9029ccce0294053076809299681ee187817601440a78a393d9014c0462e28a1a2c38aea2e180363828cce30185764f6404707680a607f8046024a2c5011c04600d8df607f80ee0298036)) (q (ReplayFast.packedGroup 6 0x2e3a39681d8dee5c9402b00a844e001402b49c86da00a8e46002402b010802a19e9271015e142054810d010c04249c89b265f82ce0118005010c02a49c80420aa877d010d2720108d8e01880567fb8395018d1fe0f7838221f405765480b1010cc6a00ac6da49c91164b0802a628932667182e2312810d00ad27200a82b200240330e087d100ac02a3fa82cd00ac47a49c86da0b392560219172318802a041815600ca4d500ad2721b6911600a85ca002800204796f257b92ae247810d00ccb0e2bc911645c8955006dbfe6958536707400b002803200680424c98171010c01a002804237b8171010c01a05c800a040804200c800a0b086da41e8c6231c817a35340430108055017d4ba02e9701015c05600c801a00280025a485ea00181ba0438b528298621015c032006800a69a9c6a71e80420009c6e1e189220019b5a04384be00d88d100cc05601098de18f8002002803200689de05c94b237b805e00181a214386de9858092043a1423509fb22d489da0ad8b86256926a57a8b0e03687860d6868a727404300680420024057006800a010801a05c8006015800a15b91661b7801a2778cce424800200c891a065a616024810e8ac89da3d7a4c601880964cb96d23bc814a54140973628001018c062000409303f80633628051015c00a00c801a00095ee015856e1b782620008cae4ab899e0018c1646e40570008062015803200296f2149928a0164063002801a45d8171010cdf205c4033002804237c8031010c00a68b800217f9a6a00680e66ab8006246803215b8cce13089de02696d26918a7a4609ac100cc172006c00a010800201886de024801a68b85fe1599a69006c09200280621b780424a28032001809200280621b7850e01088b20098036068801a2d489663448df5006c03635f98da301800202a9e32005801a064906644285c255c9ae62f98bba0f8831d00cc006024800a01886de01b8042099809615995ea1df80322b6928206d40970188042024800a4a286dd024c09200280620258042251806e5a4965a09d915a55d40930248006829868d024e65a018c00680a800a1b6804222c8062024805a114911618f80ea0c28cca713891600685ca170a2164f4873903ad05230d9e65024c6da445863e22c82ce6b4818a85083a5018c0960b0a1426b488d9017db3617f9c79010c00a22c8df201784628f0a43a00580062d49e9e1538501002c062002804211888e5010c06205c9212001800a05c81da33080920438eba03a804257381ba24885da71a4093001809200281723308c0653f9cba2d4a25e110895a0168b0e0d685a5024c962018400b024806e018843a053a65a456800a91688d1053c062024806e10e8176043814e480909d053c092053806e018843a05d828a48093cd053c06e10e806203a8096456409322c8e0201880924478c55024c092018814e1f89115053c172897916d024c002018810e053809278c80ea17880062e981ba6a2414f04380624f3909e053892a4658f7d053d3ce000814e03a41bb7328922733406306e863a0188ba20b441bb22c81be06e8cba336806232a929a001a02a98592aa072810e35294fe394897a0f090c228b41cb0f680ea072892268b85de6a241cb6c985de73241bf06e8cba33682ee05c81ba32e89c600181be1a341bb06e80620b48ada38141bf7ec800506eccc235a88b236940630ea806d017c05e05c830a00181da4aa405f065805a05c874e22c805e0439e3202a801a025806206e8005018c00252c8f6e5ae892a01840ab78ca18a83881e1017c1721d388b201b80aa01789ca11881be005801a0948036204846506fd69e90e9e6633781e102ac1721d388b201b8462996969e02a81be52c95ea09d826e68b41bf90e801a0e840ab02a98c906ec1da4c441b701b81da06b8a0206d40630189a69068cdf2065802601ba02a076805a1d3856e35281e2043957227094b20a089226c941971b68059061c2d6407806d060c2ca086806d02bc0ae565417f3b896fd055c36e041415334a8049053d09e17d892271a41336f6852e707412f2f48e360d59f160c48e6a2c984162168fca3f39de244f8f9e41c8a7e3a399ce1e288ae32241270c3929d041c376437406f01b8005034cb5204340cb7ec810d029d5c602e9465022c08a049408f4898ca9022e2b200140534ed80ba506404700d80462ba80ca30c82c60228052242894238240530118aea3088b922e38c32113a61680a80ca2c280e2164848200d81da012808a029890a344813e3b688161f487d61e391a26758b827df8e2a3c1804a15486d22c9805203493ad014c0526a7950a517840a52b4053441911a0968f3681b838e0c3945d011c052011997e0af8e01011c052023804503bd54602e9829011e14296480463808df61b6927230e9dd21724047964a1420768d6a01183a208286da30e404735aa59200d860e0b58e0602f818a94a825e9958045023c052022c44e11482c6038848280a8e023818d6a330808a) (ReplayFast.packedGroup 6 0xeb80c2200413345c83c620c40c7947816e3338d06033400f64f800e634402f00680866ea850e01e8cce06185e600b8506380403b143801a9678d0e55b883a047403388d8005006dbfe04c850e05a864a00698a2336803202b91d2273818100cc50e1f781761e584460508031006c17a192816a143801a18481763c88155006c01a05e864a6ff850e18e956e31780c6021847a05c803a0638fe6007418f32185d105cdb0202185e605c9b4d05ec64a14380ae32c8dfd05ac7526ff850e7a287b1050c47e18a81820318086210938a3f98bae066804e0f9814100cd8966d381766ff8032695827204740335ba9c1e14b96ea0318eca02b847e00c816a7098632706416b6f481576288dfd00cc0ae32e808600c81726be403305a9c2630f8ec2220815600c810505dca9a1ff814905cc26a04841430508121057ce5a6f0414b052801205194ed053e5be001414b52a80ba5bb40970299c4e02541473c18049050c262051413f098824d04ec2620944137098845504ac262095406f0b7806d048c2d601b411f0b6806d024c09201b411b04e806d045c44e01b410f046806d042c2a201b410308d806d03fc23e01b40ef08b806d03ac1d201b40e7077806d036c11601b402b00a806d02dcbde07040af02b8b7902accce75840a7259810d025c95a043409304a810d022cd4a043408334e810d01ccd42043406b250810d019c952043404350780ba4ee402749080ba4814013001801200980b5004c0420f4802602e804a019803650780128249fca607406700d8042019802602e80a6076a6166029e7a01b404300d802601c802602e8042073a02260a4067009809601080060718089009c00602e802601280663ba806a985a02a0be942e6d080aa441810e096a2b24a98b7501ac02626389ee01b821606c8a322359b89019c04207180ba0048026019806e28c89ee09580ba3779b89019c04a00989722f7804202e806a808a6167eca02a01986d22e382fa3d1a396104a4ae36a92a23a6940901ac042012821e019c0ba808a6167ec86d24f29fca1364027076802601ba02a5b4a61601480668ac8ee6087a0f63f29de26d08049019c1da02e8012024402702e81da27b809209881da01080ba0049fb239f81c68088b8e0958ee65f09efa009819e81d8391010c0ba01a806627b8bfa00181da985806e0858042004a092012a5be09586f65e48ee65b483626778e6a0f3a5a22978b263f3805a3ce81428e8404301a806627b8006985806e07680ba010844a10fa29a2f880da5e497a60398081036c06a001804210f844a01989ee985806e07680ba036981a3a58e3219591da01690ee048810e05087c66b48205036c006076806a2d580421128be201989ee985843e8a6836e01b80ba06c80da6b4983603a80e703990e503aca320858c068ed88ea638804a2c58e368d39b45039ca3206c8972434a39226d88a63618e39036ce960209fae38c404301a806627b8006985806e0768256010806a01989ee001a616095888a01b81da02e80da21680e66068db23a58661039c21665e40db01a8066001a61601b83ce08581da02e97925e98bde25c8db23a592a2982404322282160108ee667a9979019c006019810e01a80ba00d9796850a092012844a60780a62c9949e0f3a5a2058829502dc036022c1ce03b40670228006019803603b4067001890e01940b304d806d022c00601a808a027e61601b408b02e8ec207680366028a4606c826201a890e022844a10fa29a6b4981e0279b05022c0ba076803660281b209897962178e6e3a58dde02983ce91483621989a963f3865e80c406b02e800601a803602281ce60a408b001806a07680ba02280930739819022c08a001806a00d81da02e8bde25c81ce5e980aa0438b5280a98360578b768ac806e28281b208580da024810a01688a64388d4a25588ea8ed40ab02e8a2a02a806e00aa02a60d830e12b40ab06c81a9022c00601a803607680ba500942e014941e3a589f604380ba00d941e36c81da0148e961988e324f291da8ac90ee01b808328ca1b501ac00602e808a47d81da00d8012014941e8508bde25c80aa01b845606c8a32020806a50240ab001808a02e80128509402012844e02c93ca4cd8059022c00601280ba00d801282482fa6d0830e441911a0968f363f080aa81e92625e597824a98042022806b02d8aae063a116350806a31640db0a48f723de90e23e789fa2ad969902ccd4a04f845a002896a12887cd02ac38a02e9eaa154409b694901a0a09afd025c036001409306c8ab28e440772d180f628c8972349805643a8f7a435a17226d8a9636a8779019c0ba0044063114806d00bc08600b803a15c98ce1aca3761c68bb60de40573e7907e848838d011c2ea96e85a5010d45602e95a500ac00698583960108006985802a80a81da49c800a03882c6011a14230b806603680568a7878e07a405700296a601d88867319d161658f0d010c0061b6805a49c8e7e468800a0b182be30b8056))))) (ReplayFast.packedGroup 6 0x22c800600280d230c8022051a02a013802a0328bbe012801a00d8042004805200380020098136071802e28f829600580460a6860203880f2016874e02284a238180a6037a0c9005c8b201a807201b88c20198b0a025400322c8012051800600d8002014814e04a9b89002c8b20018022012803605180420068012000800e167801643d80263f6814e0028212868803200b401722c800600d8146010801a25c8012014859e03d90ea005802a2d18be6015401743888aa2c880a1004c01e3838146004811600e40130028006012802222c8012018802600680360108032003802e80a821e216802a0d9812d004c8b2001a02a00d81160188012005814600640173a6803605180260028076010802a0c1a125004c8b21858e9a05f800e017801600f801225c8a5e208882d01dc7da1b440471f6804501ce366052406f845814901acaae05240230128eea1d28021019c18a02f8139014c01a28c8041000c0021c2404f0008c4d011c0022064043000950900fc0024e9403b000951100bc002537402b000950d009c0024eb40230009519005c00252f40130009451003c00252b400b517800300181da001a02a000829602e800a0d081a6013804a38f815d002c006027803600480ba96f8016561400300181da003802622781ae00280026c083ba04d400f00181da003401700480ba5bfa2e600e400f00a8026000800602e800e04d941a00d803e507400f003800600980161f187be016802203480ca80a8c322e18b8e0ec83ba00b808201c804223f8046014a54e3b49056380405300180360098002301801202ea5b623a95865bf803a0f38a327fa40478e7969e1d4923a2768d2d010c01202e904500bc166029969e2654017005800602e81da0064017000801202e958600180361a680260568039003c01202e800e1438a4e00180422f98b460098002019804200187e62d18be62c7800e009800207691228a19c9200b87c604d400f00980060108be62d180020168052003813625f83362c788b244880168e79c921ef8045019c33604d8c25014c69a016802601480060129a6601940530018042000802a02e93ca2d18be625f83362c787c6016802603e88b2570912206c8a468a19c9268c404300a8026000800602e80424f295ca00d81da57195c206c862603e8161010c04a010805a34a802603e800600480ba076805238d893a5bf405300181da00d80ba5b4a082607404300a80261f18006076803602e942201480b6010406700d803900ac02600a80020e28136001803600e803f28c9c1900ac026000838a04d800601d8026000800602e81da00aa132570402b00180ba00d8029009c00680a800600980620be804a000801202e958647a93f100ce022052402b0769809009c002001801202e9ad200c89fe56196fe5c18026038800600480ba00d803a0128e3604993f202c811a0168152044402702e801200080325bf80066b497060128026067800a03a80e600d802a00e811e0a3825e03480d6025402700a806d000c00600f811688d803e000819e0198006045804a001803600480ba01e4003001803e0458026000802a048863a499806e8e792b6179402700f8026019c0060459ad2013c01202e9705009c04a00f806a0008006045801202e80668959a8208080fe04080ee00996fe00e804e039802a01b80e224c8091019c03e00a803e01a8006045801202e8066047806e03f819e01ed6fe00e828e01dc0d20ed40673618eea00f806a001811600480ba0388066048820203f842e5bf971200e9f9e24c814a0468bd64fc4067001803e045810a0dd800203980ea019801201d8026013407704380da1f440030018116002806a00a808e0008122487807e0418af20ed4003001811601a9ad200a804a0008912002801202e810a26c970638d940d000c0ba0008d8a006406b001811688d403f053804a00f8be20198006076803600480ba4fc96fe5b8803a06c8a322d080062f980ca88a80f623b8fa2432807624d403f012806600480ba0be93f233e96e1008c03e008991a32a4067001801202e81c6411403b004805d00bdc1a01a802e0a2806d007dc1a0128006076803630c80d23c1801e004817e28a805d007cdda541401b5bf8012541400f00e800e6ff851e6f9400f695850e00380ae006801e3158cba3798a8e0019ad230ca59230b8aee2bca33e2e38b920128f063b58432083401f143801a021801e628818602f800630ca5922008065007c01a333850e520800630c80ce019400f003801e695406b6899a5201b8286696401f003850e006803a007807a01a9be26bd827e01b406b143801a00e800e007807a147802f026806d007d39e00785161479bd5007c03a5af9be1003c03a1d1801a9479172021850e01e8cce02a802e0038132030806a06180be179818a4ad8832007811a0f98bb204f8bc228540c302180c6))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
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
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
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
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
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
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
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
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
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
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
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
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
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
  have Z2382:=m.sepC 46 (by decide)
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
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  intro h16 h30 h62 h64 h78 h87 h92 h94 h96 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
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
  have good : Claims4 f s30519 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R (R Z697 u16 16) u30 30),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1514 u94 94),(R (R (zp true [31,35,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u104 104),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z162,(zb 39 5 (by decide)),Z162,Z162⟩,⟨(R Z985 u87 87),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [6,29] [40] 1 0 (by decide)) u30 30) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [23,33,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z300,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z300,Z300⟩,⟨(R Z1119 u30 30),(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2021,(R (R (zp false [29,54] [46] 0 1 (by decide)) u30 30) u94 94),Z2021,Z2021⟩,(R (R u120 (R (zl 55 1 [54,53,63,39,23] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z466,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z466,Z466⟩,⟨Z1283,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1283,Z1283⟩,⟨bk107.2.1.1.1.2.2,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u64 (R u62 (zu 63 0 [61,59,47] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z776,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z776,Z776⟩,⟨Z1583,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u96 96) u124 124),Z1583,Z1583⟩,⟨bk49.1.1.1.1.1,(zp false [17,18,23] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z187,(zb 44 5 (by decide)),Z187,Z187⟩,⟨(R u92 Z1017 92),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1873,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1873,Z1873⟩,⟨(R u120 Z2666 120),(R (R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u94 94) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z341,(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),Z341,Z341⟩,⟨(R Z1147 u94 94),(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2060,(zp false [3,6,33] [] 0 0 (by decide)),Z2060,Z2060⟩,(R u62 (zu 57 0 [61,41,25] (by decide)) 62)⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,22,38] [] 0 0 (by decide)) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1317,(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),Z1317,Z1317⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u104 104),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 28 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1621 u96 96),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,33,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 53 5 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u92 Z1033 92),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,54] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z366,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z366,Z366⟩,⟨Z1164,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1164,Z1164⟩,⟨Z2177,(zp false [3,18,51] [] 0 0 (by decide)),Z2177,Z2177⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,35,37] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1382 u28 28),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 7 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 35 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z932,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z932,Z932⟩,⟨Z1770,(zp false [3,53] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [20,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z268,(zb 61 1 (by decide)),Z268,Z268⟩,⟨(R Z1089 u87 87),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1979,(R (R (zp false [23,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1979,Z1979⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z393,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z393,Z393⟩,⟨(R Z1224 u56 56),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp false [3,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u92 Z610 92),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1447 92),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [9,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1518,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1518,Z1518⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z167,(zb 41 3 (by decide)),Z167,Z167⟩,⟨Z990,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z990,Z990⟩,⟨Z1840,(zp false [6,54] [46] 0 1 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z309,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z309,Z309⟩,⟨Z1127,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1127,Z1127⟩,⟨Z2041,(zp false [51,53] [46] 0 1 (by decide)),Z2041,Z2041⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z474,(zp true [7,19,35] [] 0 0 (by decide)),Z474,Z474⟩,⟨Z1292,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),Z1292,Z1292⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 24 3 (by decide)),Z35,Z35⟩,⟨Z821,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z821,Z821⟩,⟨Z1587,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),Z1587,Z1587⟩,⟨bk49.1.1.2.2.2.1,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z191,(m.conC 10 (by decide)),Z191,Z191⟩,⟨Z1021,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u124 124),Z1021,Z1021⟩,⟨Z1883,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30) u94 94),Z1883,Z1883⟩,⟨Z2681,(R (R (zp false [29,51,54] [] 0 0 (by decide)) u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1152,(zp true [19,37,41] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R Z2072 u56 56),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u92 Z1335 92),(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 31 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z905,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(zp false [3,5] [46] 0 1 (by decide)),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2521 113),(zp false [18,23,30] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 9 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1042,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1042,Z1042⟩,⟨Z1947,(R (R (zp false [18,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1947,Z1947⟩,(R u120 (zu 53 1 [52,55,37] (by decide)) 120)⟩,⟨⟨(R Z375 u16 16),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1172,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1172,Z1172⟩,⟨Z2198,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),Z2198,Z2198⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1388 92),(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 37 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z941,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z941,Z941⟩,⟨Z1774,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z1774,Z1774⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z276,(zb 61 5 (by decide)),Z276,Z276⟩,⟨(R Z1094 u87 87),(R (R (zp true [14,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1989,(R (R (zp false [29,30] [40] 1 0 (by decide)) u30 30) u94 94),Z1989,Z1989⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨(R Z402 u104 104),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u120 Z1240 120),(R (zp true [22,25,28] [] 0 0 (by decide)) u87 87),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨bk43.2.1.1.1.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R (zp true [28,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z753,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z753,Z753⟩,⟨Z1575,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1575,Z1575⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z178,(zb 42 1 (by decide)),Z178,Z178⟩,⟨Z996,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1850,(R (R (zp false [9,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1850,Z1850⟩,⟨Z2626,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z321,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),Z321,Z321⟩,⟨Z1134,(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),Z1134,Z1134⟩,⟨(R Z2047 u104 104),(zp false [3,5,6] [] 0 0 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z483,(zp true [7,19,62] [] 0 0 (by decide)),Z483,Z483⟩,⟨Z1301,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z1301,Z1301⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 25 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z828 u96 96),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1591,(zp true [37,38,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 51 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1025,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1025,Z1025⟩,⟨Z1887,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1887,Z1887⟩,⟨bk113.2.2.1.2.1,(R (zp false [33,39,57] [] 0 0 (by decide)) u104 104),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z353,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z353,Z353⟩,⟨Z1156,(zp true [19,38,47] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,17,18] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(R (R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124) u126 126)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1347 92),(R (R (zp true [25,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk45.1.2.2.2.2.2,(R (R (zp false [6,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 11 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z920,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z920,Z920⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,17] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.1,(R (R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z249,(zb 59 0 (by decide)),Z249,Z249⟩,⟨Z1063,(zp true [14,26,28] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1956,(R (R (zp false [20,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1956,Z1956⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨Z380,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z380,Z380⟩,⟨Z1204,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1204,Z1204⟩,⟨Z2204,(zp false [3,23,51] [] 0 0 (by decide)),Z2204,Z2204⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1394 92),(R (R (zp true [26,31,59] [] 0 0 (by decide)) u96 96) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.1.2.1.2.2.2,(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 38 0 (by decide)),Z141,Z141⟩,⟨Z958,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1781,(R (zp false [5,39] [40] 1 0 (by decide)) u104 104),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,33,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z289,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z289,Z289⟩,⟨Z1099,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1099,Z1099⟩,⟨(R Z1993 u104 104),(R (R (R (zp false [29,39] [40] 0 0 (by decide)) u30 30) u94 94) u104 104),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R (zl 54 1 [52,50,62,38,22] (by decide)) u87 87)⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1254,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z1254,Z1254⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1487 u30 30),(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u62 bk45.2.2.1.2.1 62),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.2.1.2.1 62),(R u62 bk45.2.2.1.2.1 62)⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 22 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z772,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z772,Z772⟩,⟨Z1579,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u96 96) u124 124),Z1579,Z1579⟩,⟨(R (R Z2486 u104 104) u128 128),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z183,(zb 44 1 (by decide)),Z183,Z183⟩,⟨Z1005,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1859,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1859,Z1859⟩,⟨(R Z2650 u56 56),(R (R (zp false [29,33,51] [] 0 0 (by decide)) u30 30) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z330,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z330,Z330⟩,⟨(R Z1143 u94 94),(zp true [19,28,62] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2053,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),Z2053,Z2053⟩,(R u62 (zu 57 0 [59,61,49] (by decide)) 62)⟩,⟨⟨Z500,(zp true [7,21,38] [] 0 0 (by decide)),Z500,Z500⟩,⟨Z1306,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u87 87) u124 124),Z1306,Z1306⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 26 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1614,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),Z1614,Z1614⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 53 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u92 Z1029 92),(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [17,29] [46] 0 1 (by decide)) u30 30) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z359,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z359,Z359⟩,⟨Z1160,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1160,Z1160⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,18,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1358 u94 94),(R (zp true [25,38,59] [] 0 0 (by decide)) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk45.1.2.1.2.2.2,(zp false [6,23,30] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z926,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z926,Z926⟩,⟨Z1754,(R (R (zp false [3,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [18,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z262,(zb 59 5 (by decide)),Z262,Z262⟩,⟨Z1068,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1068,Z1068⟩,⟨Z1965,(zp false [20,51] [46] 0 1 (by decide)),Z1965,Z1965⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z385,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z385,Z385⟩,⟨Z1213,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1213,Z1213⟩,⟨bk43.1.2.2.2.2.2,(R (R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u92 Z603 92),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1404,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1404,Z1404⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 38 4 (by decide)),Z158,Z158⟩,⟨Z971,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨bk43.1.1.2.2.1.1,(zp false [6,17] [40] 1 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z296,(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),Z296,Z296⟩,⟨Z1107,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1107,Z1107⟩,⟨Z2006,(R (R (zp false [29,51] [46] 0 1 (by decide)) u30 30) u94 94),Z2006,Z2006⟩,(R u120 (zu 55 1 [53,51,23] (by decide)) 120)⟩,⟨⟨Z455,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨Z1275,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u124 124),Z1275,Z1275⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u64 (R u62 (zu 63 0 [62,61,31] (by decide)) 62) 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1503,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1503,Z1503⟩,⟨Z2382,(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Z2382,Z2382⟩,(zb 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z724,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z724,Z724⟩,⟨(R Z1515 u94 94),(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z164,(zb 41 0 (by decide)),Z164,Z164⟩,⟨Z986,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z986,Z986⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [6,29] [46] 0 1 (by decide)) u30 30) u94 94),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z306,(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),Z306,Z306⟩,⟨Z1122,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1122,Z1122⟩,⟨Z2022,(R (R (zp false [29,57] [40] 1 0 (by decide)) u30 30) u94 94),Z2022,Z2022⟩,(R (R u120 (R (zl 55 1 [54,51,63,39,23] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z470,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z470,Z470⟩,⟨Z1284,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),Z1284,Z1284⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u64 (R u62 (zu 63 0 [61,59,31] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 24 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z808,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z808,Z808⟩,⟨Z1584,(zp true [35,37,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z188,(m.conC 4 (by decide)),Z188,Z188⟩,⟨Z1018,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1877,(R (R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u30 30) u94 94),Z1877,Z1877⟩,⟨(R u120 Z2667 120),(R (R (R (zp false [29,39,54] [] 0 0 (by decide)) u30 30) u94 94) u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z344,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),Z344,Z344⟩,⟨Z1149,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1149,Z1149⟩,⟨Z2062,(R (R (zp false [3,9,29] [] 0 0 (by decide)) u30 30) u94 94),Z2062,Z2062⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1327,(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),Z1327,Z1327⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,39,57] [] 0 0 (by decide)) u104 104),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 28 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 54 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1034,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1034,Z1034⟩,⟨bk109.1.1.2.2.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z369,(R (zp true [31,41] [32] 0 0 (by decide)) u96 96),Z369,Z369⟩,⟨Z1166,(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),Z1166,Z1166⟩,⟨Z2178,(zp false [3,20,23] [] 0 0 (by decide)),Z2178,Z2178⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,37,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1383 u28 28),(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [6,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 35 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z933,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87) u124 124),Z933,Z933⟩,⟨Z1771,(zp false [3,57] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z269,(m.conC 7 (by decide)),Z269,Z269⟩,⟨(R Z1090 u87 87),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1986,(zp false [23,30] [46] 0 1 (by decide)),Z1986,Z1986⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨Z396,(zp true [47,62] [32] 0 1 (by decide)),Z396,Z396⟩,⟨(R Z1226 u56 56),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨bk43.1.2.2.1.2.2,(zp false [3,30,33] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R u92 Z611 92),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1453 92),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(zb 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z749 u16 16),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u124 124),Z1572,Z1572⟩,⟨Z2435,(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z172,(zb 41 4 (by decide)),Z172,Z172⟩,⟨Z992,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96) u124 124),Z992,Z992⟩,⟨Z1841,(zp false [9,17] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z310,(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),Z310,Z310⟩,⟨Z1128,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1128,Z1128⟩,⟨(R Z2043 u104 104),(zp false [51,57] [40] 1 0 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z475,(zp true [7,19,38] [] 0 0 (by decide)),Z475,Z475⟩,⟨Z1293,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1293,Z1293⟩,⟨(R u107 Z2241 107),(R (R (zp false [5,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 24 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R Z824 u78 78) u96 96),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1588,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1588,Z1588⟩,⟨bk49.1.2.1.1.2.1,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z192,(zb 48 2 (by decide)),Z192,Z192⟩,⟨Z1022,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨(R Z1884 u104 104),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1153,(zp true [19,37,47] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R Z2074 u56 56),(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R (R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124) u126 126)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1336 92),(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 31 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z906,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),Z906,Z906⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,9] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2522,(zp false [18,23,51] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 57 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1044,(zp true [14,25,28] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1949,(zp false [18,30] [46] 0 1 (by decide)),Z1949,Z1949⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [31,59] [16] 1 0 (by decide)) u96 96) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1173,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),Z1173,Z1173⟩,⟨Z2201,(zp false [3,20,54] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1391 92),(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [6,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 37 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z953,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),Z953,Z953⟩,⟨Z1778,(zp false [5,18] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z277,(m.conC 6 (by decide)),Z277,Z277⟩,⟨Z1095,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1095,Z1095⟩,⟨(R Z1990 u104 104),(R (R (zp false [29,30] [46] 0 1 (by decide)) u30 30) u94 94),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨(R Z403 u104 104),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u120 Z1243 120),(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R (R u92 Z1465 92) u96 96) u124 124),(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),(R (R (R u92 Z1465 92) u96 96) u124 124),(R (R (R u92 Z1465 92) u96 96) u124 124)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 21 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z755,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z755,Z755⟩,⟨Z1576,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u96 96) u124 124),Z1576,Z1576⟩,⟨(R Z2483 u104 104),(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z179,(zb 42 2 (by decide)),Z179,Z179⟩,⟨Z999,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1853,(zp false [9,51] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2628,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z322,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),Z322,Z322⟩,⟨Z1137,(zp true [19,26,62] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z2048,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2048,Z2048⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z488,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z488,Z488⟩,⟨Z1302,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u124 124),Z1302,Z1302⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 25 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R (R Z829 u78 78) u96 96),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1592,(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),Z1592,Z1592⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 51 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u92 Z1026 92),(zp true [14,19,47] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1888 u104 104),(zp false [17,18] [46] 0 1 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨bk113.2.2.1.1.2.2,(zp false [33,51,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z354,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z354,Z354⟩,⟨Z1157,(zp true [19,38,62] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1348 92),(R (zp true [25,31,62] [] 0 0 (by decide)) u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk45.2.1.1.1.1,(zp false [6,20,23] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 33 0 (by decide)),Z87,Z87⟩,⟨Z921,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z921,Z921⟩,⟨Z1731,(zp false [3,18] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [18,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z256,(zb 59 1 (by decide)),Z256,Z256⟩,⟨Z1064,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1064,Z1064⟩,⟨Z1959,(R (R (zp false [20,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1959,Z1959⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z381,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z381,Z381⟩,⟨Z1206,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1206,Z1206⟩,⟨Z2205,(zp false [3,23,54] [] 0 0 (by decide)),Z2205,Z2205⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z596,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z596,Z596⟩,⟨(R u92 Z1395 92),(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨Z147,(zb 38 1 (by decide)),Z147,Z147⟩,⟨Z959,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z959,Z959⟩,⟨Z1782,(zp false [5,51] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z292,(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),Z292,Z292⟩,⟨Z1101,(zp true [14,38,62] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1994,(R (R (R (zp false [29,39] [40] 1 0 (by decide)) u30 30) u94 94) u104 104),Z1994,Z1994⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1255,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u87 87) u124 124),Z1255,Z1255⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,21,35] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1488 u30 30),(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk109.2.2.1.1.1,(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 23 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z773,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z773,Z773⟩,⟨Z1580,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1580,Z1580⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u104 104),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z184,(zb 44 2 (by decide)),Z184,Z184⟩,⟨Z1008,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1008,Z1008⟩,⟨Z1862,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1862,Z1862⟩,⟨(R Z2651 u56 56),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z331,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),Z331,Z331⟩,⟨Z1144,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1144,Z1144⟩,⟨Z2054,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2054,Z2054⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62)⟩,⟨⟨Z501,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z501,Z501⟩,⟨Z1307,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u124 124),Z1307,Z1307⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 28 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1617,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1617,Z1617⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 53 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u92 Z1030 92),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨bk109.1.1.2.1.1,(zp false [17,30] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z360,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z360,Z360⟩,⟨Z1161,(zp true [19,47,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2155,(zp false [3,18,23] [] 0 0 (by decide)),Z2155,Z2155⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1360,(R (zp true [25,41,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨bk45.1.2.1.2.1,(R (zp false [6,23,39] [] 0 0 (by decide)) u104 104),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z927,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z927,Z927⟩,⟨Z1755,(R (R (zp false [3,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1755,Z1755⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,30,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z263,(m.conC 0 (by decide)),Z263,Z263⟩,⟨Z1076,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1076,Z1076⟩,⟨Z1967,(zp false [20,54] [46] 0 1 (by decide)),Z1967,Z1967⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56)⟩,⟨⟨Z387,(R (zp true [47,59] [16] 0 0 (by decide)) u124 124),Z387,Z387⟩,⟨Z1218,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),Z1218,Z1218⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [3,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R u92 Z605 92),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1412,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [9,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 38 5 (by decide)),Z159,Z159⟩,⟨Z982,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨bk107.1.1.2.1.2.2,(zp false [6,18] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z297 u78 78),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1108,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1108,Z1108⟩,⟨Z2017,(R (R (zp false [29,53] [40] 1 0 (by decide)) u30 30) u94 94),Z2017,Z2017⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,39] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z459,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1278,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z1278,Z1278⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [11,22,59] [] 0 0 (by decide)) u87 87) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1506,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1506,Z1506⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 19 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z746 u16 16),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1516 u94 94),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z165,(zb 41 1 (by decide)),Z165,Z165⟩,⟨(R Z988 u87 87),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1833,(zp false [6,30] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [24,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z307,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z307,Z307⟩,⟨Z1124,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1124,Z1124⟩,⟨Z2035,(R (R (zp false [29,57] [46] 0 1 (by decide)) u30 30) u94 94),Z2035,Z2035⟩,(R (R u120 (R (zl 55 1 [53,51,63,39,23] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z471,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z471,Z471⟩,⟨Z1286,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),Z1286,Z1286⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u64 (R u62 (zu 63 0 [61,47,31] (by decide)) 62) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 24 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z810,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z810,Z810⟩,⟨Z1585,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),Z1585,Z1585⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z189,(zb 47 0 (by decide)),Z189,Z189⟩,⟨Z1019,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1019,Z1019⟩,⟨Z1878,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30) u94 94),Z1878,Z1878⟩,⟨(R u120 Z2673 120),(R (R (R (zp false [29,39,57] [] 0 0 (by decide)) u30 30) u94 94) u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1150,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z1150,Z1150⟩,⟨Z2064,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2064,Z2064⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u87 87) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z883,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨(R (R Z1623 u87 87) u96 96),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [18,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u92 Z1035 92),(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1939,(zp false [18,23] [46] 0 1 (by decide)),Z1939,Z1939⟩,(R u62 (zu 53 0 [61,37,21] (by decide)) 62)⟩,⟨⟨Z372,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z372,Z372⟩,⟨Z1167,(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨Z2179,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u30 30) u94 94),Z2179,Z2179⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z565,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z565,Z565⟩,⟨(R Z1385 u28 28),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.1.2.2.2.1,(R (R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 35 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z934,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z934,Z934⟩,⟨Z1772,(zp false [5,6] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [20,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z270,(zb 61 2 (by decide)),Z270,Z270⟩,⟨(R Z1091 u87 87),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1987,(R (R (zp false [24,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1987,Z1987⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨Z400,(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),Z400,Z400⟩,⟨(R Z1227 u56 56),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨bk43.1.2.2.1.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z613,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z613,Z613⟩,⟨(R (R (R u92 Z1461 92) u96 96) u124 124),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R (R u92 Z1461 92) u96 96) u124 124)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z750,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z750,Z750⟩,⟨Z1573,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1573,Z1573⟩,⟨(R Z2457 u16 16),(R (R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u94 94) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z173,(zb 41 5 (by decide)),Z173,Z173⟩,⟨Z993,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z993,Z993⟩,⟨Z1847,(zp false [9,20] [46] 0 1 (by decide)),Z1847,Z1847⟩,⟨bk113.2.1.1.2.2.2,(R (R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z318,(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),Z318,Z318⟩,⟨Z1131,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1131,Z1131⟩,⟨(R Z2044 u104 104),(zp false [51,57] [46] 0 1 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z478,(zp true [7,19,47] [] 0 0 (by decide)),Z478,Z478⟩,⟨Z1296,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u87 87) u124 124),Z1296,Z1296⟩,⟨Z2242,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2242,Z2242⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 24 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R (R Z826 u78 78) u96 96),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1589,(zp true [35,47,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u49 Z2505 49),(zp false [17,23,30] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,(zb 48 4 (by decide)),Z193,Z193⟩,⟨(R u92 Z1023 92),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1885 u104 104),(R (R (zp false [15,39] [40] 0 0 (by decide)) u16 16) u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [25,59] [16] 0 0 (by decide)) u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1154,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1154,Z1154⟩,⟨(R Z2075 u56 56),(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124) u126 126)⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1341,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1341,Z1341⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [6,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 31 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z907,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z244,(zb 57 4 (by decide)),Z244,Z244⟩,⟨Z1056,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1056,Z1056⟩,⟨Z1950,(R (zp false [18,39] [46] 0 1 (by decide)) u104 104),Z1950,Z1950⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120)⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [31,59] [32] 0 1 (by decide)) u96 96) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1201,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1201,Z1201⟩,⟨Z2202,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2202,Z2202⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1392 92),(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [6,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 37 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z954,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z954,Z954⟩,⟨Z1779,(R (R (zp false [5,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [20,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z283,(zb 62 3 (by decide)),Z283,Z283⟩,⟨Z1096,(zp true [14,35,62] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R Z1991 u104 104),(R (R (zp false [29,33] [40] 1 0 (by decide)) u30 30) u94 94),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨(R Z404 u104 104),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u120 Z1246 120),(R (R (zp true [22,25,59] [] 0 0 (by decide)) u87 87) u124 124),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,19,37] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1466,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1466,Z1466⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zb 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 21 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z758,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u96 96) u124 124),Z758,Z758⟩,⟨Z1577,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1577,Z1577⟩,⟨(R Z2484 u128 128),(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z180,(zb 42 5 (by decide)),Z180,Z180⟩,⟨Z1001,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1001,Z1001⟩,⟨Z1856,(zp false [9,53] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨Z2648,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z323,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z323,Z323⟩,⟨Z1140,(zp true [19,28,47] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z2050,(zp false [3,5,23] [] 0 0 (by decide)),Z2050,Z2050⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z489,(zp true [7,21,28] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1304,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u87 87) u124 124),Z1304,Z1304⟩,⟨bk43.2.1.2.1.1,(R (R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 25 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1610,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1610,Z1610⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [17,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 51 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1027,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1027,Z1027⟩,⟨(R Z1889 u104 104),(zp false [17,23] [46] 0 1 (by decide)),(R Z1889 u104 104),(R Z1889 u104 104)⟩,bk113.2.2.1.1.1⟩,⟨⟨Z356,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z356,Z356⟩,⟨Z1158,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1158,Z1158⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [3,17,29] [] 0 0 (by decide)) u30 30) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1349 92),(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [6,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 33 1 (by decide)),Z88,Z88⟩,⟨Z922,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z922,Z922⟩,⟨Z1742,(zp false [3,20] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z258,(zb 59 2 (by decide)),Z258,Z258⟩,⟨Z1065,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1065,Z1065⟩,⟨Z1962,(zp false [20,33] [46] 0 1 (by decide)),Z1962,Z1962⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z382,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z382,Z382⟩,⟨Z1207,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1207,Z1207⟩,⟨Z2206,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u30 30) u94 94),Z2206,Z2206⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u92 Z597 92),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1397,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1397,Z1397⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨Z148,(zb 38 2 (by decide)),Z148,Z148⟩,⟨Z960,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1784,(zp false [5,54] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨Z2574,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1102,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1102,Z1102⟩,⟨(R Z1995 u104 104),(R (R (R (zp false [29,39] [46] 0 1 (by decide)) u30 30) u94 94) u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u120 (zu 55 1 [54,53,23] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1266,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1266,Z1266⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u64 (R u62 (zu 63 0 [62,61,59] (by decide)) 62) 64)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1489 u30 30),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z774,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z774,Z774⟩,⟨Z1581,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u124 124),Z1581,Z1581⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u104 104),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z185,(zb 44 3 (by decide)),Z185,Z185⟩,⟨(R Z1010 u28 28),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1863,(R (zp false [15,23] [40] 0 0 (by decide)) u16 16),Z1863,Z1863⟩,⟨(R u120 Z2660 120),(R (R (zp false [29,33,57] [] 0 0 (by decide)) u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z333,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),Z333,Z333⟩,⟨(R Z1145 u94 94),(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2056,(zp false [3,6,23] [] 0 0 (by decide)),Z2056,Z2056⟩,(R u62 (zu 57 0 [59,61,25] (by decide)) 62)⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1315,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z1315,Z1315⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 2 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [17,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 53 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1031,(R (zp true [14,22,25] [] 0 0 (by decide)) u87 87),Z1031,Z1031⟩,⟨bk109.1.1.2.2.1,(zp false [17,51] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z363,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z363,Z363⟩,⟨Z1162,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1162,Z1162⟩,⟨Z2175,(R (R (zp false [3,18,29] [] 0 0 (by decide)) u30 30) u94 94),Z2175,Z2175⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u96 96) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1371,(R (zp true [25,47,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨bk45.2.1.1.2.2.2,(zp false [6,23,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨Z113,(zb 33 5 (by decide)),Z113,Z113⟩,⟨Z930,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z930,Z930⟩,⟨Z1756,(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),Z1756,Z1756⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z265,(m.conC 1 (by decide)),Z265,Z265⟩,⟨Z1077,(zp true [14,28,62] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1969,(zp false [20,57] [46] 0 1 (by decide)),Z1969,Z1969⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56)⟩,⟨⟨Z390,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z390,Z390⟩,⟨Z1222,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1222,Z1222⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u64 (R u62 (zu 61 0 [63,57,53] (by decide)) 62) 64)⟩,⟨⟨(R u92 Z608 92),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1441 92),(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2328 109),(R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 39 1 (by decide)),Z160,Z160⟩,⟨(R Z983 u87 87),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨bk107.1.1.2.2.1.2,(zp false [6,20] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.2,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R Z298 u78 78),(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1111,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1111,Z1111⟩,⟨Z2018,(R (R (zp false [29,53] [46] 0 1 (by decide)) u30 30) u94 94),Z2018,Z2018⟩,(R (R u120 (zl 55 1 [54,53,51,63,23] (by decide)) 120) u128 128)⟩,⟨⟨Z460,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z460,Z460⟩,⟨Z1279,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),Z1279,Z1279⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1507,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1507,Z1507⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z747 u16 16),(zp true [11,28,41] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1517 u94 94),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z166,(zb 41 2 (by decide)),Z166,Z166⟩,⟨Z989,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z989,Z989⟩,⟨Z1837,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),Z1837,Z1837⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [24,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z308,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),Z308,Z308⟩,⟨Z1125,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1125,Z1125⟩,⟨Z2038,(zp false [33,53] [46] 0 1 (by decide)),Z2038,Z2038⟩,bk49.2.2.2.1.1⟩,⟨⟨Z472,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z472,Z472⟩,⟨Z1287,(R (R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96) u124 124),Z1287,Z1287⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 24 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z812,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨Z1586,(zp true [35,38,47] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z190,(zb 47 1 (by decide)),Z190,Z190⟩,⟨(R u92 Z1020 92),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1879,(R (R (R (zp false [15,29] [46] 0 0 (by decide)) u16 16) u30 30) u94 94),Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z348,(R (R (zp true [22,59] [32] 0 1 (by decide)) u87 87) u124 124),Z348,Z348⟩,⟨Z1151,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1151,Z1151⟩,⟨Z2067,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z2067,Z2067⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z512,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),Z512,Z512⟩,⟨(R (R Z1333 u28 28) u30 30),(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨bk107.2.1.2.1.1,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 31 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z904,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),Z904,Z904⟩,⟨(R u64 Z1634 64),(zp false [3,5] [40] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 54 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1038,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1038,Z1038⟩,⟨Z1943,(R (R (zp false [18,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1943,Z1943⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨(R Z374 u16 16),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1168,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1168,Z1168⟩,⟨Z2180,(zp false [3,20,30] [] 0 0 (by decide)),Z2180,Z2180⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1387 92),(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [6,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 37 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z936,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1773,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Z1773,Z1773⟩,⟨bk113.1.2.1.2.2.1,(R (R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z273,(zb 61 4 (by decide)),Z273,Z273⟩,⟨Z1093,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1093,Z1093⟩,⟨Z1988,(R (R (zp false [24,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1988,Z1988⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨(R Z401 u104 104),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1239,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1239,Z1239⟩,⟨bk43.2.1.1.2.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.1,bk43.2.1.1.2.1.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(zp true [11,14,41] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z752,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z752,Z752⟩,⟨Z1574,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1574,Z1574⟩,⟨Z2474,(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Z2474,Z2474⟩⟩,⟨⟨Z174,(zb 42 0 (by decide)),Z174,Z174⟩,⟨Z995,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1849,(R (R (zp false [9,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1849,Z1849⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z320,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z320,Z320⟩,⟨Z1133,(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),Z1133,Z1133⟩,⟨(R Z2046 u104 104),(zp false [53,57] [46] 0 1 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z481,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z481,Z481⟩,⟨Z1299,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z1299,Z1299⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,23,39] [] 0 0 (by decide)) u104 104),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 25 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1590,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1590,Z1590⟩,⟨bk113.1.1.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z194,(zb 48 5 (by decide)),Z194,Z194⟩,⟨(R u92 Z1024 92),(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1886 u104 104),(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨bk49.2.2.1.2.1,(zp false [30,33,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [25,59] [32] 0 0 (by decide)) u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1155,(zp true [19,37,62] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1342,(R (zp true [25,31,47] [] 0 0 (by decide)) u96 96),Z1342,Z1342⟩,⟨(R Z2294 u124 124),(zp false [6,18,23] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 31 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z908,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),Z908,Z908⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,17] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [18,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z247,(m.conC 2 (by decide)),Z247,Z247⟩,⟨Z1057,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1057,Z1057⟩,⟨Z1955,(zp false [18,51] [46] 0 1 (by decide)),Z1955,Z1955⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨(R Z379 u16 16),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1203,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨Z2203,(zp false [3,23,30] [] 0 0 (by decide)),Z2203,Z2203⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1393 92),(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk109.2.1.1.1.2,(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 37 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z957,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z957,Z957⟩,⟨Z1780,(R (R (zp false [5,29] [46] 0 1 (by decide)) u30 30) u94 94),Z1780,Z1780⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [20,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z285,(zb 62 4 (by decide)),Z285,Z285⟩,⟨Z1098,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1098,Z1098⟩,⟨(R Z1992 u104 104),(R (R (zp false [29,33] [46] 0 1 (by decide)) u30 30) u94 94),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R Z405 u104 104),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1248 u87 87) u96 96),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u43 Z2225 43),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1477,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 22 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z767,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z767,Z767⟩,⟨Z1578,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1578,Z1578⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z181,(zb 44 0 (by decide)),Z181,Z181⟩,⟨Z1002,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z1858,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1858,Z1858⟩,⟨(R Z2649 u56 56),(R (R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z328,(R (zp true [19,22] [32] 0 0 (by decide)) u87 87),Z328,Z328⟩,⟨(R Z1142 u94 94),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2051,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u30 30) u94 94),Z2051,Z2051⟩,(R u62 (zu 57 0 [56,61,41] (by decide)) 62)⟩,⟨⟨Z499,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z499,Z499⟩,⟨Z1305,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z1305,Z1305⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 26 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1611,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1611,Z1611⟩,⟨bk113.1.1.1.1.2.1,(R (R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 51 5 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1028,(zp true [14,19,62] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1890,(R (R (zp false [17,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1890,Z1890⟩,bk113.2.2.2.1.1⟩,⟨⟨Z357,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z357,Z357⟩,⟨Z1159,(zp true [19,41,62] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,17,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1353,(R (zp true [25,37,59] [] 0 0 (by decide)) u124 124),Z1353,Z1353⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 6 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z923,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87) u96 96),Z923,Z923⟩,⟨Z1748,(zp false [3,23] [46] 0 1 (by decide)),Z1748,Z1748⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [18,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z261,(m.conC 8 (by decide)),Z261,Z261⟩,⟨Z1067,(zp true [14,26,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1964,(R (zp false [20,39] [46] 0 1 (by decide)) u104 104),Z1964,Z1964⟩,(zu 54 0 [50,38,22] (by decide))⟩,⟨⟨Z384,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),Z384,Z384⟩,⟨Z1209,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z1209,Z1209⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp false [3,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1403,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [9,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨Z151,(zb 38 3 (by decide)),Z151,Z151⟩,⟨Z970,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z970,Z970⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2575,(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u94 94) u104 104),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1105,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1105,Z1105⟩,⟨Z1996,(R (R (zp false [29,51] [40] 1 0 (by decide)) u30 30) u94 94),Z1996,Z1996⟩,(R u120 (zu 55 1 [54,51,23] (by decide)) 120)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1267,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),Z1267,Z1267⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u64 (R u62 (zu 63 0 [62,61,47] (by decide)) 62) 64)⟩,⟨⟨Z676,(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),Z676,Z676⟩,⟨(R Z1490 u30 30),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z775,(zp true [11,41,47] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1582,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z1582,Z1582⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z186,(zb 44 4 (by decide)),Z186,Z186⟩,⟨Z1016,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨Z1866,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1866,Z1866⟩,⟨(R u120 Z2661 120),(R (R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u94 94) u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z335,(R (zp true [22,28] [32] 0 0 (by decide)) u87 87),Z335,Z335⟩,⟨(R Z1146 u94 94),(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2058,(R (R (zp false [3,6,29] [] 0 0 (by decide)) u30 30) u94 94),Z2058,Z2058⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1316,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u87 87) u124 124),Z1316,Z1316⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 28 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 53 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u92 Z1032 92),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨bk109.1.1.2.1.2,(zp false [17,51] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z365,(R (zp true [31,41] [16] 0 0 (by decide)) u96 96),Z365,Z365⟩,⟨Z1163,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1163,Z1163⟩,⟨Z2176,(zp false [3,18,30] [] 0 0 (by decide)),Z2176,Z2176⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1381 u28 28),(R (zp true [25,59,62] [] 0 0 (by decide)) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2312 45),(R (R (zp false [6,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 35 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z931,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z931,Z931⟩,⟨Z1768,(zp false [3,51] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z267,(zb 61 0 (by decide)),Z267,Z267⟩,⟨Z1088,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1088,Z1088⟩,⟨Z1975,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u94 94),Z1975,Z1975⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56)⟩,⟨⟨Z391,(R (zp true [47,59] [32] 0 0 (by decide)) u124 124),Z391,Z391⟩,⟨(R Z1223 u56 56),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [3,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u62 (R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30) 62)⟩,⟨⟨Z609,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z609,Z609⟩,⟨(R u92 Z1442 92),(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2329,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u30 30) u94 94),Z2329,Z2329⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 39 2 (by decide)),Z161,Z161⟩,⟨(R Z984 u87 87),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨bk107.1.1.2.2.1.1,(zp false [6,23] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z299 u78 78),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1114,(R (zp true [19,22,25] [] 0 0 (by decide)) u87 87),Z1114,Z1114⟩,⟨Z2020,(R (R (zp false [29,54] [40] 1 0 (by decide)) u30 30) u94 94),Z2020,Z2020⟩,(R u120 (R (zl 55 1 [54,53,51,39,23] (by decide)) u104 104) 120)⟩,⟨⟨Z463,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z463,Z463⟩,⟨Z1281,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),Z1281,Z1281⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1513 u94 94),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 18 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
