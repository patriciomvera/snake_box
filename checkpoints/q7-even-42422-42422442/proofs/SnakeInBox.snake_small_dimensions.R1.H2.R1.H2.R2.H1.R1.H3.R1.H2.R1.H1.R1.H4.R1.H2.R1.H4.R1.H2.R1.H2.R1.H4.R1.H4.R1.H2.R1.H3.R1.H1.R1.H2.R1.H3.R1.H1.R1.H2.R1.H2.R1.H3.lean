import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s25284 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 927843787484020794) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691389105) (lf 8265096218100487585864) (lf 106115691389105) (lf 106115691389105)) (node (lf 108807751456828358694338600) (lf 8707628891700623392780) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 92919001325701) (lf 878288798956634136) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538124849165) (lf 7600896311467144855576) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 1062972117538930708) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248690353) (lf 12348522552) (lf 17248690353) (lf 17248690353))) (node (node (lf 3422773267) (lf 1008900885470511148) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 819747494782418984) (lf 12282388627) (lf 12282388627)) (node (lf 1777815) (lf 1004400585250062384) (lf 1777815) (lf 1777815)) (node (lf 17248985325) (lf 8781695104366632828964) (lf 17248985325) (lf 17248985325))) (node (node (lf 12550627467) (lf 1117015865977405536) (lf 12550627467) (lf 12550627467)) (node (lf 136901614182553) (lf 9150512896649229615148) (lf 136901614182553) (lf 136901614182553)) (node (lf 1153045214564909264) (lf 140753059438696) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260721) (lf 1071984262045827132) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 116557896908876) (lf 128104984289447) (lf 128104984289447)) (node (lf 55530505183301) (lf 1004407179635572744) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742763) (lf 130851414065166) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 1008913529116033048) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693907596) (lf 1008889885857775640) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8191291231262545068174) (lf 14966980688) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675405039932047444) (lf 107764890763326) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 117108257235077) (lf 136352529055790) (lf 117108257235077) (lf 117108257235077)) (node (lf 134152768077988) (lf 864783492532666408) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510288969) (lf 140752455073840) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 7231916403891613597738) (lf 17248821441) (lf 17248821441))) (node (node (lf 999903581552427150) (lf 86871082647582) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1126004372998013082) (lf 1008911876090232878) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 6493992579054663139336) (lf 1892547) (lf 1892547)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034107016) (lf 6862945483724127797272) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503843527) (lf 1004403881369075724) (lf 15503843527) (lf 15503843527)) (node (lf 15906726061) (lf 114360215797796) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 1116999920575774750) (lf 1171471) (lf 1171471)) (node (lf 61027123585067) (lf 837756396002197534) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085524113) (lf 1004407181514620964) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 17181868148) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282224791) (lf 1008913531397734458) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 927836086473179180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 1098994319904112696) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 8707908131370195288106) (lf 3326217) (lf 3326217))) (node (node (lf 11611218085) (lf 927833891879370792) (lf 11611218085) (lf 11611218085)) (node (lf 35738356146207) (lf 9150485880549023481910) (lf 35738356146207) (lf 35738356146207)) (node (lf 7852564517) (lf 7231952413996934955016) (lf 7852564517) (lf 7852564517)) (lf 3391821))) (node (node (node (lf 13355835527) (lf 107213659177000) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131685) (lf 9150359763266782461976) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 1004396184921784334) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960177) (lf 129753781469226) (lf 16040960177) (lf 16040960177))) (node (node (lf 97316511015053) (lf 94568939110444) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686313) (lf 7600959365160463040542) (lf 11879686313) (lf 11879686313)) (node (lf 1098997070630109380) (lf 1044957720237375526) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812360920) (lf 1153019372147982372) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972878684850667668) (lf 954873085252239432) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639145) (lf 7822257251347178405932) (lf 12416639145) (lf 12416639145)) (node (lf 2056395) (lf 1004417078864248894) (lf 2056395) (lf 2056395)) (node (lf 3522847) (lf 1153051258790969392) (lf 3522847) (lf 3522847))) (node (node (lf 127005875298439) (lf 105562780467246) (lf 127005875298439) (lf 127005875298439)) (node (lf 105015911309471) (lf 7600959383852160712768) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449927719) (lf 96766418878476) (lf 7449927719) (lf 7449927719)) (lf 3424599)))) (node (node (node (node (lf 155659) (lf 3211625) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 900825488254632000) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231119024) (lf 1117009263874179148) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257865) (lf 1153018271025725452) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261243017) (lf 878296495538143256) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292645) (lf 7379562404179991855128) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 14161362986) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153052362329948336) (lf 127555697705016) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1220629) (lf 102265520603182) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 6863008542915004121128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827015) (lf 122607358148656) (lf 1827015) (lf 1827015)) (node (lf 16779215084) (lf 765703200144965670) (lf 16779215084) (lf 16779215084))) (node (node (lf 1261708) (lf 83572547764248) (lf 1261708) (lf 1261708)) (node (lf 33539064487979) (lf 837769590141796398) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564909264) (lf 140753462091886) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359031) (lf 140753863868476) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289445) (lf 1008919575893114958) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 1071979315988381704) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 140747018305550) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 107212987285534) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994347) (lf 756691601904173086) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 16376389748) (lf 1712209) (lf 1712209)) (node (lf 16712114389) (lf 17181425726) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295408773) (lf 107214598144054) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 900812289551695912) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 1004407182454145074) (lf 5973286937) (lf 5973286937)) (node (lf 17248821441) (lf 8707691958588081111082) (lf 17248821441) (lf 17248821441))) (node (node (lf 352291) (lf 900806796556959774) (lf 352291) (lf 352291)) (node (lf 1423172670715281452) (lf 1117002666804314158) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1990851) (lf 8707601867903835865096) (lf 1990851) (lf 1990851)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 7822176175558769311768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 1004407179904008204) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 11140562982) (lf 15906676909) (lf 15906676909))) (node (node (lf 87420906365067) (lf 92369915854888) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123585039) (lf 7084369466302363254814) (lf 61027123585039) (lf 61027123585039)) (node (lf 696403) (lf 1062972118612672548) (lf 696403) (lf 696403)) (node (lf 2039929) (lf 6494019616045590200356) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 105564055633984) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 6863008545114027376684) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 116011630624828) (lf 680011) (lf 680011)) (node (lf 3293461) (lf 882802288551755824) (lf 3293461) (lf 3293461))) (node (node (lf 15369314469) (lf 94567664042028) (lf 15369314469) (lf 15369314469)) (node (lf 34638576148511) (lf 864793388137316410) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638241477) (lf 1062924286098374664) (lf 15638241477) (lf 15638241477)) (lf 3440975))) (node (node (node (lf 40133852209157) (lf 102265521307706) (lf 40133852209157) (lf 40133852209157)) (node (lf 33538124898341) (lf 900803493190025240) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 122605076447246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17248936145) (lf 101166881374256) (lf 17248936145) (lf 17248936145))) (node (node (lf 97316510998665) (lf 837764099630121004) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751733905) (lf 954849988058906654) (lf 106114751733905) (lf 106114751733905)) (node (lf 1098995421161226388) (lf 140752454991910) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445854497302006923448) (lf 882795691481989156) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269787) (lf 1117002671837872200) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 864785691555921964) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 1071979319612260414) (lf 6510321749) (lf 6510321749)) (node (lf 3260709) (lf 1153049060304551992) (lf 3260709) (lf 3260709))) (node (node (lf 8486322021408760414342) (lf 136349106503726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105565935550622) (lf 954868679756578880) (lf 105565935550622) (lf 105565935550622)) (node (lf 16577847527) (lf 6125057699778824273932) (lf 16577847527) (lf 16577847527)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 57728186064937) (lf 1008911879311720512) (lf 57728186064937) (lf 57728186064937)) (node (lf 140750441873584) (lf 1004392885984198664) (lf 140750441873584) (lf 140750441873584)) (node (lf 16712016101) (lf 1062926485121630220) (lf 16712016101) (lf 16712016101))) (node (node (lf 7379454317793767399558) (lf 878304192119652376) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739125925) (lf 8265006119719660945432) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 14161428530) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255332403) (lf 12751192124) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268876947) (lf 109964249595950) (lf 10268876947) (lf 10268876947)) (node (lf 12013838485) (lf 8264961092519480180776) (lf 12013838485) (lf 12013838485)) (node (lf 1630359) (lf 1004410480854859824) (lf 1630359) (lf 1630359)) (node (lf 210014909087806) (lf 882796790993616934) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 1288063580369010710) (lf 900803498022076440) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 94905178124558541550600218) (lf 1116992771199516718) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 93467615510536) (lf 942183) (lf 942183)) (node (lf 3277113) (lf 8560226103384309628990) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222793) (lf 1117015862554853472) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 1004384090159480844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 96766955749396) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940491) (lf 878307491057238046) (lf 9731940491) (lf 9731940491)) (node (lf 26941189316623) (lf 774706000413687838) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 1004393987374891044) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 17181474884) (lf 2007253) (lf 2007253))) (node (node (lf 3691241495) (lf 1008913531129298998) (lf 3691241495) (lf 3691241495)) (node (lf 93696104703966975552176150) (lf 954855485617045544) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885013) (lf 122607895019576) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 1062942977796046890) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 1008893187614048286) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 7379562420672666271798) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 6494019600652427411464) (lf 7315726437) (lf 7315726437)) (lf 3260741))) (node (node (node (lf 4764803079) (lf 107213658325027) (lf 4764803079) (lf 4764803079)) (node (lf 129204227498123) (lf 6715389545532692463640) (lf 129204227498123) (lf 129204227498123)) (node (lf 57729796874309) (lf 1062972117002059788) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927759) (lf 17181229094) (lf 7449927759) (lf 7449927759))) (node (node (lf 113810124955787) (lf 837761900606865448) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416605737) (lf 837756397210255390) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 1004399485067329574) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466164312) (lf 8707628904894762926116) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573011789929414664) (lf 954870336271843392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279136297) (lf 7600878308063751618604) (lf 66524279136297) (lf 66524279136297)) (node (lf 614427) (lf 127558314950716) (lf 614427) (lf 614427)) (node (lf 3473689) (lf 140749300006960) (lf 3473689) (lf 3473689))) (node (node (lf 1368103) (lf 900814493138354220) (lf 1368103) (lf 1368103)) (node (lf 4228341791) (lf 900822185156345914) (lf 4228341791) (lf 4228341791)) (node (lf 15906676901) (lf 8560145008904202862600) (lf 15906676901) (lf 15906676901)) (lf 3244369))) (node (node (node (lf 84122371432583) (lf 109964250185800) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723179) (lf 7379517368183718068248) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769480) (lf 1071979316391034894) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906709713) (lf 114361021104176) (lf 15906709713) (lf 15906709713))) (node (node (lf 936828446616682632) (lf 864785690951942188) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446778294416) (lf 6862963506918730334248) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 974919) (lf 1004407181917274154) (lf 974919) (lf 974919)) (node (lf 1007675) (lf 140748494700580) (lf 1007675) (lf 1007675))) (node (node (lf 1302683) (lf 123158389325900) (lf 1302683) (lf 1302683)) (node (lf 12953526441) (lf 9150449846254446313516) (lf 12953526441) (lf 12953526441)) (node (lf 1827023) (lf 1062965523690389572) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 936856480001851452) (lf 3211559) (lf 3211559))) (node (node (lf 31338833174565) (lf 100065222426678) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356260913) (lf 8265096213702441074752) (lf 35738356260913) (lf 35738356260913)) (node (lf 15503777959) (lf 7010501415318493364236) (lf 15503777959) (lf 15503777959)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 954873081829687368) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 1004400582565707784) (lf 1630403) (lf 1630403)) (node (lf 15638012073) (lf 8707908114877520871436) (lf 15638012073) (lf 15638012073))) (node (node (lf 2885804043) (lf 107212584878104) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577741) (lf 7822320290746845429784) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920481182758551566) (lf 1728572) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 66528306159701) (lf 15838576700) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876933) (lf 116559171977262) (lf 10268876933) (lf 10268876933)) (node (lf 16443187365) (lf 837761894768394280) (lf 16443187365) (lf 16443187365)) (node (lf 6510288981) (lf 1062972119417978928) (lf 6510288981) (lf 6510288981)) (node (lf 17249018081) (lf 8781505954281794551846) (lf 17249018081) (lf 17249018081))) (node (node (lf 105014031999119) (lf 1008889889079164952) (lf 105014031999119) (lf 105014031999119)) (node (lf 138001528610987) (lf 900825483422728238) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925349) (lf 114358336749576) (lf 1925349) (lf 1925349)) (node (lf 3195197) (lf 8707908145663846449220) (lf 3195197) (lf 3195197)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 7379409281792660979736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217785703672605851654) (lf 1004393985764278284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639370194860933164) (lf 855765297222090772) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 95117487743109) (lf 927831144039825438) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060943) (lf 7822194193255813709854) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206735) (lf 1004400584444756004) (lf 15101206735) (lf 15101206735)) (node (lf 974963) (lf 129757942218856) (lf 974963) (lf 974963))) (node (node (lf 12282175639) (lf 900827140340645946) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 837764092583591980) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272217) (lf 1044957721445335096) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 1153025969620500522) (lf 3178761) (lf 3178761))) (node (node (lf 10773348923201055662114) (lf 819747500822282280) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4362592315) (lf 9150449851752004452406) (lf 4362592315) (lf 4362592315)) (node (lf 7852630117) (lf 792708305234821128) (lf 7852630117) (lf 7852630117)) (lf 3408201))) (node (node (node (lf 10134560903) (lf 89620399390744) (lf 10134560903) (lf 10134560903)) (node (lf 1053936882281627786) (lf 774702703892070424) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877828) (lf 140752454778892) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407344877774) (lf 11408998442) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 927828394321764490) (lf 107213658619944) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1369129474381430828) (lf 7379562407478526738462) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726248130400632900) (lf 122606687060006) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496542763149099064) (lf 7674638258362913259556) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10330573028832560971784) (lf 1116999922857476160) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524816023577) (lf 7084387488397454164012) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826971) (lf 134154579509308) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 1153029268558086192) (lf 3408159) (lf 3408159))) (node (node (lf 88859811084653856798556166) (lf 1008900884195442732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 1008908577555447866) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 8707908112678497615880) (lf 1892455) (lf 1892455)) (lf 3473749))) (node (node (node (lf 110511187370119) (lf 116561319952468) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416805) (lf 9150404799263056248856) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 1004399483859370004) (lf 7181279307) (lf 7181279307)) (node (lf 15906513073) (lf 17181311024) (lf 15906513073) (lf 15906513073))) (node (node (lf 936845489248239752) (lf 94568939356204) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11289920815357227327522) (lf 7600833269868454576168) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1777875) (lf 1062972119015325738) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 8560172045895129923620) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671579283) (lf 1117005970372755534) (lf 10671579283) (lf 10671579283)) (node (lf 16711622825) (lf 954857684640301100) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401323098192) (lf 140752455336016) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195179) (lf 1044949469739221052) (lf 3195179) (lf 3195179))) (node (node (lf 26940786663433) (lf 1116992772810670134) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238779568176) (lf 1117002666804346952) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66527500738633) (lf 6494019602851450667020) (lf 66527500738633) (lf 66527500738633)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (node (lf 31339370061861) (lf 954865385248292922) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197744825) (lf 9150539933640156676168) (lf 141300197744825) (lf 141300197744825)) (node (lf 13282196222757367775272) (lf 1153014972490792972) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 92919001391241) (lf 756694357796782104) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723173) (lf 7822257240352062128152) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947140) (lf 140751649538068) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153052362330144976) (lf 104465953177656) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10134659219) (lf 1008913530458210348) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 837761893560336424) (lf 16308953267) (lf 16308953267)) (node (lf 1728711) (lf 950360688256548912) (lf 1728711) (lf 1728711)) (node (lf 140754267570412) (lf 1153049058962374692) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10403094669) (lf 711652313672171544) (lf 10403094669) (lf 10403094669)) (node (lf 9150449853405433495704) (lf 8265096202707324796972) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 123709958062288) (lf 1071986468652433516) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162419) (lf 140753058463804) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 123154966773836) (lf 128104447402121) (lf 128104447402121)) (node (lf 55531042086981) (lf 1044957718224109576) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960491) (lf 17181032462) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 1116999920173121560) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 8265069170114444247064) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297806) (lf 15571083368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114419) (lf 127556100358206) (lf 16712114419) (lf 16712114419))) (node (node (lf 1220741) (lf 878304194132918326) (lf 1220741) (lf 1220741)) (node (lf 134152768077972) (lf 7822284270745919422504) (lf 134152768077972) (lf 134152768077972)) (node (lf 8120967257) (lf 950360688390766642) (lf 8120967257) (lf 8120967257)) (node (lf 17249018081) (lf 8560081977201117233194) (lf 17249018081) (lf 17249018081))) (node (node (lf 1335331) (lf 819742003264143390) (lf 1335331) (lf 1335331)) (node (lf 1126002723126591642) (lf 1116998268757737518) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990891) (lf 738665109706276872) (lf 1990891) (lf 1990891)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 7084306412609045069848) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165191) (lf 116007872462860) (lf 13893165191) (lf 13893165191)) (node (lf 1941733) (lf 129753378816036) (lf 1941733) (lf 1941733))) (node (node (lf 43432789794827) (lf 774711497837576227) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049810447) (lf 864777994169073694) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399313) (lf 1004417077119418404) (lf 14027399313) (lf 14027399313)) (node (lf 16577880247) (lf 747687702123823140) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 1116999922454822970) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 954857684640055340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 140751649833016) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 9003074050948594499626) (lf 3195149) (lf 3195149))) (node (node (lf 95119098552453) (lf 954855489643642920) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 954863182198439990) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 882780298319200264) (lf 6778560549) (lf 6778560549)) (lf 3440973))) (node (node (node (lf 13356032135) (lf 107213927612460) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350187) (lf 819738698689396760) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614661) (lf 1004399483456716814) (lf 114912455614661) (lf 114912455614661)) (node (lf 17248936169) (lf 130853293113386) (lf 17248936169) (lf 17248936169))) (node (node (lf 114908697059469) (lf 107213926809644) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766673) (lf 7822320294045380313118) (lf 106114751766673) (lf 106114751766673)) (node (lf 972894631594852500) (lf 1062972118746890278) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445854497302812360888) (lf 7231952429390097743908) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7969822186296669536392) (lf 1008916278633300040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639129) (lf 8264979109117012951084) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 1044957721847988286) (lf 1663131) (lf 1663131)) (node (lf 3178789) (lf 140749836877880) (lf 3178789) (lf 3178789))) (node (node (lf 819747502366670982) (lf 109960827043886) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 105565935583414) (lf 7822320312737077985344) (lf 105565935583414) (lf 105565935583414)) (node (lf 16040927463) (lf 9395732492) (lf 16040927463) (lf 16040927463)) (lf 3473751)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 105562780565568) (lf 57728185999397) (lf 57728185999397)) (node (lf 140750441922744) (lf 1004379691844468744) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257833) (lf 855760899175579660) (lf 15638257833) (lf 15638257833))) (node (node (lf 6198790635083801870468) (lf 89620398587928) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292621) (lf 864774696439644184) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 14966669354) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153052362061512880) (lf 129754720993336) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 46730922074131) (lf 107214866432046) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416606373) (lf 7084369471799921393704) (lf 12416606373) (lf 12416606373)) (node (lf 2023647) (lf 950363986791481392) (lf 2023647) (lf 2023647)) (node (lf 17181868268) (lf 792724797909237798) (lf 17181868268) (lf 17181868268))) (node (node (lf 10335977612) (lf 819738704729260056) (lf 10335977612) (lf 10335977612)) (node (lf 33539064487963) (lf 864791188308672558) (lf 33539064487963) (lf 33539064487963)) (node (lf 843877) (lf 6051162634893771505672) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 7674728344649111994430) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 1117005966950203470) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026937276696404162) (lf 140751649439752) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726059) (lf 8781505941087655018510) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 819744752982736926) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 6715371534432717832222) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 2097235) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040053) (lf 114362363281476) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 927848737836482614) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 7600959370658021179432) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 1044957721042681906) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 855777391849996330) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 86871082893342) (lf 417827) (lf 417827)) (node (lf 173727132655674) (lf 123151745384494) (lf 173727132655674) (lf 173727132655674)) (node (lf 1990819) (lf 1153011673687425032) (lf 1990819) (lf 1990819)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 8264898033328603856920) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874311) (lf 1004410478438940684) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 114360350015526) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 107213658374184) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 8264961087021922041886) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 1071979317867429924) (lf 1745107) (lf 1745107)) (node (lf 66528440393833) (lf 765702100633337892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759301641) (lf 107215269232704) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 7084369473998944649260) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007699) (lf 122608700391484) (lf 1007699) (lf 1007699)) (node (lf 3375385) (lf 936845484885508144) (lf 3375385) (lf 3375385))) (node (node (lf 11611185285) (lf 819749699845537836) (lf 11611185285) (lf 11611185285)) (node (lf 4228341815) (lf 7822284280641524072506) (lf 4228341815) (lf 4228341815)) (node (lf 15638241445) (lf 1071931485487333384) (lf 15638241445) (lf 15638241445)) (lf 3457359))) (node (node (node (lf 40134926082057) (lf 107214867136570) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 1008889885857529880) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 1004407180038225934) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17248936113) (lf 11811651632) (lf 17248936113) (lf 17248936113))) (node (node (lf 114908697043081) (lf 878304193461829676) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953460905) (lf 7822347315643144585246) (lf 12953460905) (lf 12953460905)) (node (lf 729159) (lf 1004399485335765034) (lf 729159) (lf 729159)) (node (lf 9445854496202495295672) (lf 936838887815741476) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2080595987) (lf 113262784528460) (lf 2080595987) (lf 2080595987)) (node (lf 101717107875993) (lf 7600923344060025405484) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321741) (lf 1099000917376532542) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 882809985133166652) (lf 3309861) (lf 3309861))) (node (node (lf 1035927981061849222) (lf 837769595913191478) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015844192414) (lf 1008911876090331200) (lf 105015844192414) (lf 105015844192414)) (node (lf 16040911047) (lf 6272631652368769122316) (lf 16040911047) (lf 16040911047)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 1116998270368809024) (lf 57727649128457) (lf 57727649128457)) (node (lf 1597507) (lf 1004393985495842824) (lf 1597507) (lf 1597507)) (node (lf 136904835899561) (lf 140746884087820) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454317793767399556) (lf 864780748853870616) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130303739125901) (lf 9150449835259330035736) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197523471) (lf 14966734898) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 13153894460) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876947) (lf 10939367470) (lf 10268876947) (lf 10268876947)) (node (lf 16443138213) (lf 9150404808059149271080) (lf 16443138213) (lf 16443138213)) (node (lf 2023575) (lf 1004417077924724784) (lf 2023575) (lf 2023575)) (node (lf 210014640652350) (lf 1044926379994873894) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1288063580369010702) (lf 83572548010008) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 94905178124557991190806554) (lf 864793387331960878) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942187) (lf 96766150443016) (lf 942187) (lf 942187)) (node (lf 3391803) (lf 1153049060707205182) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 128105521225897) (lf 6198817661073102192664) (lf 128105521225897) (lf 128105521225897)) (node (lf 1026937276495052932) (lf 14161117196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250155) (lf 9932603412) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743115) (lf 900809546275553310) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060967) (lf 6715389548831227346974) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513254010252525640) (lf 1004396186398179364) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2023543) (lf 127557308317776) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 1116999922186387510) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 8265096200508301541416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 950363987328352312) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 140748897353770) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 1116979578671136798) (lf 1466531) (lf 1466531)) (node (lf 35738356244535) (lf 864791189114060854) (lf 35738356244535) (lf 35738356244535)) (node (lf 7852597349) (lf 7231889363602151653384) (lf 7852597349) (lf 7852597349)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 13086605347) (lf 2617368583) (lf 2617368583)) (node (lf 129205167022219) (lf 6862963498122637312024) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535120437257) (lf 1071979316256817164) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449731119) (lf 96768432144426) (lf 7449731119) (lf 7449731119))) (node (node (lf 113810124955783) (lf 878304193193394216) (lf 113810124955783) (lf 113810124955783)) (node (lf 11215908654132681343016) (lf 7822257243650597011486) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1744981) (lf 1004400584578973734) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 1153014974101405732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330573028832560988180) (lf 1008911880586788928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136281) (lf 7822239236948668891180) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007643) (lf 129756532932668) (lf 1007643) (lf 1007643)) (node (lf 3490073) (lf 8707718983484380266544) (lf 3490073) (lf 3490073))) (node (node (lf 30239724216359) (lf 94567664287788) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638307647519) (lf 7600959380553625829434) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443547845) (lf 8707745983091911983112) (lf 16443547845) (lf 16443547845)) (lf 3375445))) (node (node (node (lf 92918464454791) (lf 13087408204) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 819738700165857304) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 140752454795278) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906709681) (lf 127555160834096) (lf 15906709681) (lf 15906709681))) (node (node (lf 7674638247921714299016) (lf 878307491996762156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 7084324435803647606824) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 1004410480452206634) (lf 581655) (lf 581655)) (node (lf 2056435) (lf 8707718976887310499876) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 136352529055820) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 900814488574951468) (lf 12953526425) (lf 12953526425)) (node (lf 1826975) (lf 1062972120760156228) (lf 1826975) (lf 1826975)) (node (lf 3227943) (lf 1044942872669356092) (lf 3227943) (lf 3227943))) (node (node (lf 22542605918217) (lf 927841588460765238) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356228145) (lf 9150593972437638709312) (lf 35738356228145) (lf 35738356228145)) (node (lf 9076870068535266164902) (lf 8560027917512914272268) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225)))) (node (node (node (node (lf 1335435) (lf 3342701) (lf 1335435) (lf 1335435)) (node (lf 128104447402149) (lf 1008916277358231624) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 1004403881100640264) (lf 1663171) (lf 1663171)) (node (lf 136904835670185) (lf 1153051256375050252) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9597722763) (lf 927848735823216664) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 8265042148516679974936) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920481182758518798) (lf 1826876) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 66528306045013) (lf 15972810812) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1253525) (lf 116561319460910) (lf 1253525) (lf 1253525)) (node (lf 16443187349) (lf 7822257249148155150376) (lf 16443187349) (lf 16443187349)) (node (lf 5973385289) (lf 1071979318672736304) (lf 5973385289) (lf 5973385289)) (node (lf 17249018049) (lf 1153049059096592422) (lf 17249018049) (lf 17249018049))) (node (node (lf 999886538786652302) (lf 1116976280136253464) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 855786745484361882) (lf 105558217064494) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163)) (node (lf 3244349) (lf 8707908152260916215888) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 6346436649659320827928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893181639) (lf 1004396184787566604) (lf 13893181639) (lf 13893181639)) (node (lf 13429720636300764741676) (lf 93469494558756) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11611021453) (lf 927848736225869854) (lf 11611021453) (lf 11611021453)) (node (lf 34637770743847) (lf 8264916051025648255006) (lf 34637770743847) (lf 34637770743847)) (node (lf 123709085573265) (lf 1004403882979688484) (lf 123709085573265) (lf 123709085573265)) (node (lf 974903) (lf 17181769832) (lf 974903) (lf 974903))) (node (node (lf 10671546515) (lf 107214866579514) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 864785690750468140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 1062965522885083192) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 7674728333653995716650) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 837761899331797032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211759) (lf 900819986133090358) (lf 35738356211759) (lf 35738356211759)) (node (lf 7315693637) (lf 8560081958509419560968) (lf 7315693637) (lf 7315693637)) (lf 3424585))) (node (node (node (lf 11208302727) (lf 107212585435160) (lf 11208302727) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 7600833261072361553944) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 14966439950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960233) (lf 107763548586026) (lf 16040960233) (lf 16040960233))) (node (node (lf 927828394321764486) (lf 927848736896958504) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1369129474381414440) (lf 864777994974527518) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102762089264516544363790356) (lf 1004407181648838694) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775456441) (lf 8560081973902582349860) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101715094462601) (lf 109964249628744) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279021593) (lf 7379535393577343860780) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728715) (lf 17181597756) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 8707800048277673082928) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120682653817520134) (lf 1116987275252531244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691405495) (lf 8265096210403906191418) (lf 106115691405495) (lf 106115691405495)) (node (lf 7449944167) (lf 1153049057083326472) (lf 7449944167) (lf 7449944167)) (lf 3539285))) (node (node (node (lf 110512261111943) (lf 123158389719136) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538393350157) (lf 7084387477402337886232) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 116008409333780) (lf 13893197963) (lf 13893197963)) (node (lf 17248886993) (lf 11945869362) (lf 17248886993) (lf 17248886993))) (node (node (lf 1204243) (lf 107213927055404) (lf 1204243) (lf 1204243)) (node (lf 11289920813158002606098) (lf 7822194198753371848744) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827033) (lf 1071979318270083114) (lf 1827033) (lf 1827033)) (node (lf 16846250171) (lf 8560226089090658467876) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579275) (lf 1008922875703066708) (lf 10671579275) (lf 10671579275)) (node (lf 16711622809) (lf 1008900880974053420) (lf 16711622809) (lf 16711622809)) (node (lf 193520556802136) (lf 1062977069569114216) (lf 193520556802136) (lf 193520556802136)) (node (lf 3178801) (lf 1062963868517138492) (lf 3178801) (lf 3178801))) (node (node (lf 57727649128487) (lf 864793392700719162) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047702584) (lf 7822347338732888768584) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66527500509225) (lf 765688906493804556) (lf 66527500509225) (lf 66527500509225)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 26940786647049) (lf 1008908580776837178) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744817) (lf 9150593976835685220424) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282196222757233557544) (lf 792710504258076684) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 110511187435657) (lf 878294296514854936) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 8264979098121896673304) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 14966620196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1153052362330144944) (lf 107764488110136) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12013707411) (lf 100066497314862) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 900812289283047464) (lf 12550824083) (lf 12550824083)) (node (lf 2023635) (lf 1004403883784994864) (lf 2023635) (lf 2023635)) (node (lf 17181917428) (lf 1153051257985663012) (lf 17181917428) (lf 17181917428))) (node (node (lf 10335977612) (lf 756688309945958424) (lf 10335977612) (lf 10335977612)) (node (lf 1531963) (lf 9150539918246993887276) (lf 1531963) (lf 1531963)) (node (lf 140752589668568) (lf 1099008066416705644) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195187) (lf 140753326932028) (lf 3195187) (lf 3195187)))) (node (node (node (lf 872488965) (lf 3195253) (lf 872488965) (lf 872488965)) (node (lf 101716705222821) (lf 136349106503756) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681079912863791333380) (lf 1062965519663857672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8255266859) (lf 8560027918612425900046) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476885643) (lf 774708756708950046) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693858444) (lf 8265096191712208519192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125265038) (lf 15839518828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007283) (lf 129755123646526) (lf 2007283) (lf 2007283))) (node (node (lf 14295408773) (lf 878307492667850806) (lf 14295408773) (lf 14295408773)) (node (lf 134152365310100) (lf 8265006128515753967656) (lf 134152365310100) (lf 134152365310100)) (node (lf 6510288921) (lf 1004403883919212594) (lf 6510288921) (lf 6510288921)) (node (lf 17249018049) (lf 8707655929791062081578) (lf 17249018049) (lf 17249018049))) (node (node (lf 303139) (lf 837756401773658142) (lf 303139) (lf 303139)) (node (lf 35738222026797) (lf 109956263641134) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925315) (lf 7231862342004387381256) (lf 1925315) (lf 1925315)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 7379454317788934766616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 122604942229516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 17181212708) (lf 15906676909) (lf 15906676909))) (node (node (lf 43432789794823) (lf 774711505823563816) (lf 43432789794823) (lf 43432789794823)) (node (lf 61027123585063) (lf 900806791724908574) (lf 61027123585063) (lf 61027123585063)) (node (lf 15101206673) (lf 1044957720103157796) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 8707610890496253411364) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 900825489529700416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 1008900880973807660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 140752455139384) (lf 1007709) (lf 1007709)) (node (lf 3293453) (lf 1153051258388316202) (lf 3293453) (lf 3293453))) (node (node (lf 125905692598437) (lf 1008898685172187176) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 8265096208204882935862) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 936823494652952584) (lf 15906709733) (lf 15906709733)) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 13087408174) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 837753097467314200) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147973) (lf 1004400582968360974) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927441) (lf 134151828045866) (lf 16040927441) (lf 16040927441))) (node (node (lf 97316511015049) (lf 819749701120606252) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460909) (lf 8265042151815214858270) (lf 12953460909) (lf 12953460909)) (node (lf 1098997070630109332) (lf 1071979318001647654) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854497302812229816) (lf 1153022670682914852) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878684850667656) (lf 1008916280780783688) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16711622839) (lf 9150422824656682041388) (lf 16711622839) (lf 16711622839)) (node (lf 2056347) (lf 1062972120357503038) (lf 2056347) (lf 2056347)) (node (lf 3195173) (lf 1153025970560024632) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981128999074) (lf 116557896908846) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 864796144299327646) (lf 8265042170506912530496) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15638257863) (lf 127552744914956) (lf 15638257863) (lf 15638257863)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3260777) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 927847086018904128) (lf 57727112224777) (lf 57727112224777)) (node (lf 140750441922736) (lf 1004380791356112904) (lf 140750441922736) (lf 140750441922736)) (node (lf 136904835915977) (lf 936825693676208140) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379382255801213173892) (lf 107212584632344) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577771) (lf 7600923333064909127704) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523106831) (lf 14161412144) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 130854232637496) (lf 1990771) (lf 1990771))) (node (node (lf 46730922074117) (lf 107215269134382) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416606357) (lf 7379517376979811090472) (lf 12416606357) (lf 12416606357)) (node (lf 1826967) (lf 1004407182319927344) (lf 1826967) (lf 1826967)) (node (lf 210014909153390) (lf 1153018272770555942) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 1212556) (lf 837753103238774808) (lf 1212556) (lf 1212556)) (node (lf 32439015923739) (lf 954863182198259758) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 630578718649188360) (lf 876645) (lf 876645)) (node (lf 3506487) (lf 8560172060188781084734) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 1008922874427998292) (lf 128105521160357) (lf 128105521160357)) (node (lf 954873085387358340) (lf 140752454746120) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16846282987) (lf 1153025967741452302) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206988890263601156) (lf 878301993499017246) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026184060971) (lf 6862945487022662680606) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412365) (lf 2097363) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114405) (lf 127556503011396) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080579607) (lf 954870335600754742) (lf 2080579607) (lf 2080579607)) (node (lf 34638441930791) (lf 8265042157312772997160) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272277) (lf 1062965522482430002) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 936842186350624810) (lf 3252619) (lf 3252619))) (node (node (lf 1351843) (lf 927828394321231902) (lf 1351843) (lf 1351843)) (node (lf 173726931304492) (lf 7084387493895012302902) (lf 173726931304492) (lf 173726931304492)) (node (lf 8929278100447367282850) (lf 747672308961034248) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 102815948431499) (lf 9150341748868272947224) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120453641) (lf 1004417075508805644) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960527) (lf 129753513033766) (lf 7449960527) (lf 7449960527))) (node (node (lf 113809185431687) (lf 819747502097350696) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416622125) (lf 7084387480700872769566) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 140752454975524) (lf 1728707) (lf 1728707)) (node (lf 66528440393785) (lf 7010528450110397169700) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31337759285257) (lf 927848738507571264) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 7379517379178834346028) (lf 66524816023607) (lf 66524816023607)) (node (lf 679963) (lf 122609505796156) (lf 679963) (lf 679963)) (node (lf 3408153) (lf 1044931877553012784) (lf 3408153) (lf 3408153))) (node (node (lf 15369347237) (lf 837764098355052588) (lf 15369347237) (lf 15369347237)) (node (lf 34638576082975) (lf 8265006138411358617658) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443613413) (lf 140746615652360) (lf 16443613413) (lf 16443613413)) (lf 3490127))) (node (node (node (lf 9740205152082650513412) (lf 105564056191040) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926403964965) (lf 6863008534118911098904) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 1044957718626762766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040730801) (lf 104465416306736) (lf 16040730801) (lf 16040730801))) (node (node (lf 114910844559501) (lf 864785690750451747) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879653521) (lf 774711497971826728) (lf 11879653521) (lf 11879653521)) (node (lf 974937) (lf 1004403883382341674) (lf 974937) (lf 974937)) (node (lf 2056315) (lf 1044925280483246116) (lf 2056315) (lf 2056315))) (node (node (lf 2080595979) (lf 116559171977292) (lf 2080595979) (lf 2080595979)) (node (lf 136901614297257) (lf 7822284272944942678060) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820749) (lf 140751649882174) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 1062953972912341052) (lf 3326245) (lf 3326245))) (node (node (lf 1384489) (lf 864791193677463606) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 1116998268757835840) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 6493992581253686394892) (lf 16040911015) (lf 16040911015)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 109960827076680) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 1004396184519131144) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 1153025967607234572) (lf 16712016073) (lf 16712016073))) (node (node (lf 1006739467) (lf 878307490654584856) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 900803493458673688) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551622) (lf 14161477688) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9224480056519836713138) (lf 13959299132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220755) (lf 13086851118) (lf 1220755) (lf 1220755)) (node (lf 16443138197) (lf 7084387486198430908456) (lf 16443138197) (lf 16443138197)) (node (lf 9076798002143725928598) (lf 1044957720908464176) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1720442135784570942) (lf 140748628918310) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 1288063580368977934) (lf 927825095786348568) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 105015911276715) (lf 1008908577555300398) (lf 105015911276715) (lf 105015911276715)) (node (lf 106994141370981130044981282) (lf 9127297032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 8707800059272789360708) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289417) (lf 6346391613663047041048) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 14966423564) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 114359142055956) (lf 15772246187) (lf 15772246187))) (node (node (lf 11610988683) (lf 900827138461597726) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994319) (lf 6862963501421172195358) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448521) (lf 950356289404665892) (lf 14027448521) (lf 14027448521)) (node (lf 991351) (lf 134154378182736) (lf 991351) (lf 991351))) (node (node (lf 10671562903) (lf 878307492936286266) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 9150539916047970631720) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1004407182856798264) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 8707718980185845383210) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 774711504548495400) (lf 1351717) (lf 1351717)) (node (lf 35738356244527) (lf 7822284278442500816950) (lf 35738356244527) (lf 35738356244527)) (node (lf 7047258181) (lf 7674611221371986198536) (lf 7047258181) (lf 7047258181)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 10939293742) (lf 4765048839) (lf 4765048839)) (node (lf 837764100167843978) (lf 7084324427007554584600) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 1099000914021089292) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503516619794991923246) (lf 97867943788586) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 711647915559436422) (lf 900812295390167080) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11215908654132681343016) (lf 8264979101420431556638) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327672045637) (lf 1004403883113906214) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872496543863466033208) (lf 792723698397610020) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84628054252196339615170568) (lf 1008913531800387648) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953443865) (lf 8264961094718503436332) (lf 35737953443865) (lf 35737953443865)) (node (lf 12765696388744587329562) (lf 129757338239036) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3522841) (lf 7674728336952530599984) (lf 3522841) (lf 3522841))) (node (node (lf 56628540153895) (lf 927836090902626348) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228309039) (lf 8265042167208377647162) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 1153029265873731592) (lf 16443547813) (lf 16443547813)) (lf 3391829))) (node (node (node (lf 110510650499207) (lf 113262785069134) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350181) (lf 7822239225953552613400) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 1004393986301149204) (lf 1663051) (lf 1663051)) (node (lf 17248919761) (lf 129754184122416) (lf 17248919761) (lf 17248919761))) (node (node (lf 936845489248256140) (lf 900814494413422636) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 63225878470707) (lf 7379472340983537303592) (lf 63225878470707) (lf 63225878470707)) (node (lf 974871) (lf 1004417077522071594) (lf 974871) (lf 974871)) (node (lf 2056427) (lf 1153025969217847332) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 954876383787122766) (lf 1269899) (lf 1269899)) (node (lf 16711688377) (lf 8265042159511796252716) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 140751649931332) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 1071964470836232252) (lf 3326247) (lf 3326247))) (node (node (lf 57727112241189) (lf 954863186225037366) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738222010417) (lf 927851479636213832) (lf 35738222010417) (lf 35738222010417)) (node (lf 1908841) (lf 8707601870102859120652) (lf 1908841) (lf 1908841)) (lf 3440993)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 101716705222823) (lf 1117002668415320136) (lf 101716705222823) (lf 101716705222823)) (node (lf 1613893) (lf 116007604027400) (lf 1613893) (lf 1613893)) (node (lf 9150634525732254580904) (lf 9529950222) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403029131) (lf 954870333587488792) (lf 10403029131) (lf 10403029131)) (node (lf 792728653582860428) (lf 9150485864056349065240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12322920480632667160590) (lf 14966833214) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1675405039932162148) (lf 16375513148) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 14295441557) (lf 123158389325870) (lf 14295441557) (lf 14295441557)) (node (lf 16443023509) (lf 8264979106917989695528) (lf 16443023509) (lf 16443023509)) (node (lf 8120901717) (lf 1099000916437008432) (lf 8120901717) (lf 8120901717)) (node (lf 2105569) (lf 792726996932493354) (lf 2105569) (lf 2105569))) (node (node (lf 999903581552459926) (lf 756691608480841758) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1126004372998078634) (lf 927847081589604398) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (lf 3277117))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 756688303369289752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503794375) (lf 1004399483322499084) (lf 15503794375) (lf 15503794375)) (node (lf 1639370194860736556) (lf 96768029491236) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 11610988677) (lf 954870333990141982) (lf 11610988677) (lf 11610988677)) (node (lf 25841409253391) (lf 9150359766565317345310) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448465) (lf 116009483075620) (lf 14027448465) (lf 14027448465)) (node (lf 16712130803) (lf 134156257230956) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 927848738104918074) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 900814488306303020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 1062972119954849848) (lf 14564270233) (lf 14564270233)) (node (lf 3227913) (lf 8707746001783609655338) (lf 3227913) (lf 3227913))) (node (node (lf 10773348921001831055364) (lf 900812294115098664) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356211743) (lf 7600959378354602573878) (lf 35738356211743) (lf 35738356211743)) (node (lf 7315693605) (lf 8707655911099364409352) (lf 7315693605) (lf 7315693605)) (lf 3457353))) (node (node (node (lf 13355786375) (lf 107212988088350) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578863022218) (lf 7822194189957278826520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527523827993837576) (lf 1004392886386851854) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 17248936173) (lf 114360618450986) (lf 17248936173) (lf 17248936173))) (node (node (lf 927828394254614662) (lf 1008898686447255592) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766697) (lf 8265006123018195828766) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632852) (lf 1004410480183771174) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956283625) (lf 8707655926492527198244) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 828746454143238280) (lf 927851485340483656) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11511056563710617518104) (lf 837764093791649836) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2056403) (lf 17181696060) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 8707908134668730171440) (lf 3473695) (lf 3473695))) (node (node (lf 100616656707719) (lf 100065222246446) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115691405471) (lf 9150593969139103825978) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047274567) (lf 90169349013516) (lf 7047274567) (lf 7047274567)) (lf 3359063))) (node (node (node (lf 84122371432581) (lf 136350381768824) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477755949) (lf 7379535382582227583000) (lf 59927477755949) (lf 59927477755949)) (node (lf 1053955576127045770) (lf 1004407180440879124) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248886961) (lf 130853829984306) (lf 17248886961) (lf 17248886961))) (node (node (lf 3422724115) (lf 927836092177694764) (lf 3422724115) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 8264916056523206393896) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777863) (lf 1099000916034355242) (lf 1777863) (lf 1777863)) (node (lf 17249034477) (lf 8707800041680603316260) (lf 17249034477) (lf 17249034477))) (node (node (lf 12550660251) (lf 1008922877850550356) (lf 12550660251) (lf 12550660251)) (node (lf 136902151184553) (lf 1116987273641558060) (lf 136902151184553) (lf 136902151184553)) (node (lf 193520556802128) (lf 1062977070374420584) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211569) (lf 140751447654460) (lf 3211569) (lf 3211569))) (node (node (lf 31338833174537) (lf 900822189719748666) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187619047702576) (lf 8265069196502723313736) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282196222757368004648) (lf 7010528436916257636364) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3539297))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 1116994971833925690) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115624272048) (lf 1008922871206674508) (lf 106115624272048) (lf 106115624272048)) (node (lf 16712016103) (lf 8707655913298387664908) (lf 16712016103) (lf 16712016103))) (node (node (lf 110512261177481) (lf 774708756306296856) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477723149) (lf 9150422813661565763608) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827885064449117683724) (lf 14966636582) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1071986469257216176) (lf 114361557975096) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 7748434236364146507923) (lf 107214597963822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308986035) (lf 1008898681950552104) (lf 16308986035) (lf 16308986035)) (node (lf 1728663) (lf 116010288382000) (lf 1728663) (lf 1728663)) (node (lf 17181917420) (lf 6494019617145101828134) (lf 17181917420) (lf 17181917420))) (node (node (lf 1261716) (lf 774702708455473176) (lf 1261716) (lf 1261716)) (node (lf 34638710399019) (lf 9150593961442522431532) (lf 34638710399019) (lf 34638710399019)) (node (lf 140752589668560) (lf 140753327874156) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227955) (lf 140753461166140) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409359877) (lf 3228021) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 954876380364570702) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115941660810297348) (lf 1062972116733624328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181262891) (lf 792711603769704462) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 878296495940796446) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349415) (lf 6346436652957855711262) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 15973736558) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 130854635290686) (lf 16712114405) (lf 16712114405))) (node (node (lf 1745045) (lf 900827140072210486) (lf 1745045) (lf 1745045)) (node (lf 134152767963284) (lf 9150449844055423057960) (lf 134152767963284) (lf 134152767963284)) (node (lf 8120901705) (lf 116010422599730) (lf 8120901705) (lf 8120901705)) (node (lf 141303956119745) (lf 1153018273038991402) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 319523) (lf 864777999537930270) (lf 319523) (lf 319523)) (node (lf 1423172670715281452) (lf 1008916274136809518) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622626) (lf 7600815246673852039192) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1646665) (lf 950363984375562252) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 93469628776486) (lf 1941677) (lf 1941677))) (node (node (lf 43433863667727) (lf 878296496611885096) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049777679) (lf 6863008537417445982238) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 1062965521542905892) (lf 1728595) (lf 1728595)) (node (lf 1117028513516142774) (lf 1153012775078117412) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1253401) (lf 900827140743299136) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 1116987273641312300) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 122608297689148) (lf 761883) (lf 761883)) (node (lf 3277077) (lf 855780690384879664) (lf 3277077) (lf 3277077))) (node (node (lf 11342749829) (lf 1116985076229275688) (lf 11342749829) (lf 11342749829)) (node (lf 34638576148527) (lf 7379562422871689527354) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443580645) (lf 1044909887320457224) (lf 16443580645) (lf 16443580645)) (lf 3359055))) (node (node (node (lf 1122313) (lf 107214598701110) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 864774695634190360) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595131529) (lf 1004403881503293454) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927409) (lf 17181261866) (lf 16040927409) (lf 16040927409))) (node (node (lf 114908697059465) (lf 878301994438541356) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686289) (lf 9150485867354883948574) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 1099000915765919782) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9187586568371679461560) (lf 855774093315112996) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878684850651272) (lf 1117002669690388552) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719513) (lf 7379562415175108132908) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021966727823514) (lf 1071972722542493758) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3227941) (lf 1153029269094957112) (lf 3227941) (lf 3227941))) (node (node (lf 1035920284480454790) (lf 123154966773806) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 105565935583390) (lf 9150485886046581620800) (lf 105565935583390) (lf 105565935583390)) (node (lf 15638257831) (lf 129751768203276) (lf 15638257831) (lf 15638257831)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 954868683783176256) (lf 31339370061833) (lf 31339370061833)) (node (lf 1153027620231119024) (lf 14966390792) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835915945) (lf 1044912086343712780) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454313395251101828) (lf 837759151089598488) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 95119232770189) (lf 7822284261949826400280) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 14966718512) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679219) (lf 17181376568) (lf 7852679219) (lf 7852679219))) (node (node (lf 1243039678052057092) (lf 109962102112302) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16443187379) (lf 819747496258879528) (lf 16443187379) (lf 16443187379)) (node (lf 2023623) (lf 950367285326413872) (lf 2023623) (lf 2023623)) (node (lf 210014909153342) (lf 1153022670817132582) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 1302559) (lf 864774701003046936) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 1008906378532012078) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 639585917903945736) (lf 876647) (lf 876647)) (node (lf 3522871) (lf 1153029269497610302) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 1117009265485086804) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026930679425286276) (lf 1004380791624548364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 93468420816916) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 878304192522305566) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637904994343) (lf 7379454321087469649950) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412361) (lf 2097375) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 129755526299716) (lf 2007269) (lf 2007269))) (node (node (lf 3691192343) (lf 1008906383028650038) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 9150485872852442087464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368585) (lf 116010825252920) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 1044928579018129450) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 954849992085504030) (lf 1368227) (lf 1368227)) (node (lf 173727132655660) (lf 7379535399074901999670) (lf 173727132655660) (lf 173727132655660)) (node (lf 1876069) (lf 8707610875103090622472) (lf 1876069) (lf 1876069)) (lf 3227973))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 129205167038635) (lf 774702701878804504) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259986953) (lf 1044957718492545036) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960495) (lf 130853024677926) (lf 7449960495) (lf 7449960495))) (node (node (lf 113810124972175) (lf 878301994170105896) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416622121) (lf 7379535385880762466334) (lf 35737416622121) (lf 35737416622121)) (node (lf 1990867) (lf 1004396186532397094) (lf 1990867) (lf 1990867)) (node (lf 66528306077753) (lf 8560054952304818077732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428896601853558792) (lf 954868685058244672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 819749695282135084) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007691) (lf 127557509644348) (lf 1007691) (lf 1007691)) (node (lf 3424537) (lf 1062946276330930224) (lf 3424537) (lf 3424537))) (node (node (lf 8412490009117514285188) (lf 864785696119324716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341807) (lf 9150449853951027707962) (lf 4228341807) (lf 4228341807)) (node (lf 15906676933) (lf 7231979435594699227144) (lf 15906676933) (lf 15906676933)) (lf 3539279))) (node (node (node (lf 79791760605869319544422404) (lf 107215269789760) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538124898317) (lf 7084369463003828371480) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 1062972117136277518) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17248919785) (lf 107763951239216) (lf 17248919785) (lf 17248919785))) (node (node (lf 792713258540826760) (lf 864785697394393132) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 6715389554328785485864) (lf 12953460881) (lf 12953460881)) (node (lf 729111) (lf 122606955495466) (lf 729111) (lf 729111)) (node (lf 1007723) (lf 1062939679261163556) (lf 1007723) (lf 1007723))) (node (node (lf 3959676955) (lf 116561319460940) (lf 3959676955) (lf 3959676955)) (node (lf 136901614297241) (lf 8265006130714777223212) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 140752455188542) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 1098982770468175932) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663461) (lf 900819990696493110) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356260921) (lf 9150512907644345892928) (lf 35738356260921) (lf 35738356260921)) (node (lf 16577781927) (lf 738667308729532428) (lf 16577781927) (lf 16577781927)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 927851484065415240) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 1004399483054063624) (lf 1614019) (lf 1614019)) (node (lf 16712016041) (lf 8707800028486463782924) (lf 16712016041) (lf 16712016041))) (node (node (lf 2885787659) (lf 900827138058944536) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 7600959361861928157208) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322785372643846045710) (lf 14966784056) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2007157) (lf 15570108476) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 113262784528430) (lf 14295408787) (lf 14295408787)) (node (lf 12416491669) (lf 7379535391378320605224) (lf 12416491669) (lf 12416491669)) (node (lf 1777753) (lf 1062965522348212272) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 7231979452087373643814) (lf 2105593) (lf 2105593))) (node (node (lf 10551816850382935736334) (lf 954846693550620696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105015911211163) (lf 1116994970222805038) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892581) (lf 104462731952136) (lf 1892581) (lf 1892581)) (node (lf 3178813) (lf 1153035866970128452) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 6862900447727854010392) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302198343) (lf 1004392886252634124) (lf 5302198343) (lf 5302198343)) (node (lf 1941613) (lf 17181081620) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 107212987531294) (lf 9731940485) (lf 9731940485)) (node (lf 61027123601455) (lf 7084324430306089467934) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912858284177) (lf 1004399484933111844) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121147447) (lf 17181573200) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 900822190994817082) (lf 10268893319) (lf 10268893319)) (node (lf 135802505339063) (lf 819749693805674540) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 950367285863284792) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 8781505956480817807402) (lf 3547567) (lf 3547567))) (node (node (lf 10773096719422698307588) (lf 92368640786472) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356244511) (lf 8265006136212335362102) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047258149) (lf 8707628889501600137224) (lf 7047258149) (lf 7047258149)) (lf 3375433))) (node (node (node (lf 9597689991) (lf 107214597963811) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578930204834) (lf 7379472332187444281368) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874249) (lf 140751649472524) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911055) (lf 101166478721066) (lf 16040911055) (lf 16040911055))) (node (node (lf 927820697673220230) (lf 900827139132686376) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1369121227842879528) (lf 9150422816960100646942) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 64327135043605) (lf 116009617293350) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543862660726840) (lf 7231916400593078714404) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10330573028832560988168) (lf 1116998271643877440) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023593) (lf 9150404810258172526636) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056415) (lf 130856849883196) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 8707746005082144538672) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120685952419553314) (lf 954857688666898476) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228309023) (lf 9150485882748046737466) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 8707800026287440527368) (lf 15369543845) (lf 15369543845)) (lf 3424597))) (node (node (node (lf 92919001325703) (lf 116559172468820) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 8264961083723387158552) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1004396185324437524) (lf 5302231115) (lf 5302231115)) (node (lf 17248919729) (lf 130853695766576) (lf 17248919729) (lf 17248919729))) (node (node (lf 936845489248256136) (lf 900827139401121836) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11289668611578869858322) (lf 774711499985092648) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12618104419557378146326) (lf 1044957720505810986) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2056379) (lf 7674728330355460833316) (lf 2056379) (lf 2056379))) (node (node (lf 1532059) (lf 1008919579315667022) (lf 1532059) (lf 1532059)) (node (lf 12416524441) (lf 927836086473424940) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401323098192) (lf 1062972121565462608) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162411) (lf 140750642249788) (lf 3162411) (lf 3162411))) (node (node (lf 31339370061863) (lf 1008906381753581622) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806208975238779568176) (lf 1008916274136842312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66527500754985) (lf 1153011673955860492) (lf 66527500754985) (lf 66527500754985)) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 113259361976396) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412161093) (lf 122604673794056) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449976939) (lf 114358739402766) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 1008895936929988632) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693907620) (lf 954846689524023320) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125297862) (lf 14966882372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675403390463279188) (lf 2097212) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10268876933) (lf 136350381572142) (lf 10268876933) (lf 10268876933)) (node (lf 101167016476820) (lf 9150422822457658785832) (lf 101167016476820) (lf 101167016476820)) (node (lf 5973385241) (lf 140751649767472) (lf 5973385241) (lf 5973385241)) (node (lf 2105537) (lf 7010555475006696325162) (lf 2105537) (lf 2105537))) (node (node (lf 999903581552459918) (lf 774706006990356510) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1126004372998078618) (lf 954868679756480558) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 17180983304) (lf 1925351) (lf 1925351)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034123400) (lf 6715371531134182948888) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13490512007) (lf 950360685840629772) (lf 13490512007) (lf 13490512007)) (node (lf 1941739) (lf 11006345252) (lf 1941739) (lf 1941739))) (node (node (lf 774698310208405636) (lf 1008913529518686238) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770743823) (lf 819741997224280094) (lf 34637770743823) (lf 34637770743823)) (node (lf 15101206729) (lf 122606552842276) (lf 15101206729) (lf 15101206729)) (node (lf 16712130791) (lf 17181818990) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546503) (lf 954870335869190202) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925142) (lf 94563100639276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711884953) (lf 1071979319209607224) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 8707800044979138199594) (lf 3293449) (lf 3293449))) (node (node (lf 10773348923200854310916) (lf 92368641032232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592311) (lf 8265042165009354391606) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 1153018270757289992) (lf 7852564549) (lf 7852564549)) (lf 3375437))) (node (node (node (lf 11208351879) (lf 92369916657704) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 8264916047727113371672) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 1004393985898496014) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960209) (lf 127554758180906) (lf 16040960209) (lf 16040960209))) (node (node (lf 79724190736521) (lf 1008913530189774888) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318390276241) (lf 900806791993557022) (lf 97318390276241) (lf 97318390276241)) (node (lf 134704470204565) (lf 1004417077253636134) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956283577) (lf 1153018272636338212) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 972861642219094152) (lf 927851487487967304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526455) (lf 7600896322462261133356) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 1004410481794383934) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 1153049059767681072) (lf 3490079) (lf 3490079))) (node (node (lf 127005875314855) (lf 102264245534766) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691372703) (lf 900825483691229248) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047274535) (lf 93467883945996) (lf 7047274535) (lf 7047274535)) (lf 3408215))) (node (node (node (lf 92918464454789) (lf 136352529252472) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416781) (lf 837753098675372056) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 1062965520469164052) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638077617) (lf 17181327410) (lf 15638077617) (lf 15638077617))) (node (node (lf 3422740499) (lf 927848737165393964) (lf 3422740499) (lf 3422740499)) (node (lf 12550856883) (lf 9150359772062875484200) (lf 12550856883) (lf 12550856883)) (node (lf 2023641) (lf 140752455024682) (lf 2023641) (lf 2023641)) (node (lf 16846332141) (lf 8707908128071660404772) (lf 16846332141) (lf 16846332141))) (node (node (lf 12550627475) (lf 1117009268907638868) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184537) (lf 8265069181109560524844) (lf 136902151184537) (lf 136902151184537)) (node (lf 193520556769360) (lf 1071984269629177960) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244337) (lf 1062977062656868412) (lf 3244337) (lf 3244337))) (node (node (lf 57728185999399) (lf 102264245682234) (lf 57728185999399) (lf 57728185999399)) (node (lf 1441187619047669808) (lf 9150512912042392404040) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 13282128667113555558440) (lf 7674611223571009454092) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p25284 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c12222c2f3073d01865798061154e139c576834706f628ec36d84449d7f1e843d388450ff61d5c3fc81911c6f151c2bd46db878a388c82f86db109a05a43fd875f1f45388e35585530a8a3e8c843909889cf32bc1b284e715fa14dc2c244e786f628ec5798061154e0f1475483470d562bbc1f281770db61bb4382406195e6139c0304aed8e322bf2273c1710ae60d1c28085170a7e14c429b8fa514762bec57e85690af61fc43fc88450ff61e2442187a7214e139a461c3bf20ae41a2413d0391085018638b80608bcb20b441344e795e21bc436d844586ca2bba030c57300c2161457e406182e22bcc1a3837b1476139c2228af10de21b6c57781410d8232b42b986ab0dc214542f2861500c11b6e292812f20d2210c422907289cf15cc8548fa4888b32b43558ec102e21b2446288c307c2111436d86bf1d7607942d98e510bbe17f4408879f0eda06e47228ff5062e3ac471b84e709ae2bea222caed0d56231437086150c0e079472880610332388c15882c71cf2199c75f4061995a15cc463819b0a2a018422280cf136942a67548141077e2bba853c3b107c20ffc5778aed0d7604bc38982b3066542160b785790fe2211409683cd2109421e84387569f773eec0c850a5819e1282851c4cb09c942667d3857b15f6145c29284cb21314286098904aa13f3a0c1fa8e6ca13b132c270509b8ff61fe284cca3b212f0474272509586ca1b927ddcfbb02a5024e096904a812302440068092a1270d2c1ff509189de15ea847c2ff0735423617f839ea11714fc0b0508982ca026c02b9052a10f21143f850858eae0642841c57307be05040ce50818de20f440b7907f8af61fc483ec84520f71d5c4219042a0f314fc820507780463f5609f8fd4a0eb05ec064819aa0e71d2c838d06702a51e3e3d5878ea0df14ec30a86e8a08b41143ea47278ade14dc393506d8fe241ae4228842a0d31aec1df870ea0cf04240c350658fe23e9a831c11b030d1b7e20686df080d418608e8186a0bf1aec1eb870ea0bb0f840a08faea0b714942bd50598e1e415e42188450f420fea82ac7f30af5414e08c81110045414620f8af6a09f15bc2c2504d887611c2825c3b702de0642393c7270b091ee642087b88faf20d43eb50498992146426e90478f9a3e9a822c841108d410e7e18190a08304e40b046a785fe0cfa351c6a30d4e16b281fc7fb0ebd40f63fc87fb107140ee3ab9039908a1e8281bc3bd069a3a0a7f4c1351f5d06ee2b78fe8806b00d40dd50358a5e138a819c3590a56055a3b7c09f1fd917c6036876f107a1ce22f7c5f10bde14522d3c5a70b3e016c0f35031907240be3fd8752a05b1e0c3b1502b807e008a40dc62b013e0a4c12d432d90361d920ebc32d0bc2075a813c0a50acd408e31582568ef3144c0b146238c460b0c04c82488b1f179c110900c8b17014c15e81a50ef207642c5858f0372408c8134779834a1dbc3b8883d107e1d8c3bc81b90b1a409a814c81d0f39409e04c82bd0491075e0d281f1058a075a812c0a304b1408e3bb87628f671fbc3d941bf834a06fa810c5df0c01407e145809f04a94076145825aa03710fc0115019882a135c2134f9f8c463e7a80bc1a50b8206e27e5c61f0c711d9e3b3882d0f360e9a375c0471f951b8e37184ff0dd5202e416880a8e571cac00550158c66159a809c825107e20223c1c83d0f051d560ab87378e6e1d52398c69f021e1cc441550118c3e176c31c8595102620f43ff4433882e10ca807c7b110532074414500d80be079a3a1c743103720fc3be47338e66206a3b9c83d0edd1cb63968772a0171dbc41e877aa0131dec16b4ffd842e06b480381cf0b2e16647fe5007801a003c0f3859f04b140163158258a00703f417b5001882e01242eb842e8e93105c02485d708611cc639887488eef20f43bb47858ee220fc3c24473835607fc19584729fff027c12c447388e6001c17d4ffd83ce005412c4ffb8a020d0a7fccfc503151d163f787449fef14bc27247af905a1eba7fac1ad0092175c0e74ff3905a1d9a7f8c5bd006206fa7f7c72d100616527f6c63104b13fae3bb883d10253fa629685829fcf06a402982bd03b1036e422875681b3036400a80da947f0d5c1a68359147d3f961a8835b14dd3f8e02785df03b13f8627d84f902ea3f7e05385669fbb0dc420846298bda18a432c4fdb8d6a1b5c7ecc3ff106620d43d24fd785ce02ec07a44c18ade14d426085829fab032c7e84fd38ade14dc39185849fa305c40cd4fc18ae23f02687cd111a1e1452623cc47189214527e7c63304b11be637d86f90b593f360bd802288e7177c0ed446d88e613f42364fcb882e137c2e984329f93105c2eb8127086518b6317862d0acd3f1e29e81629f8b05cc0ba80228f9b1fcc302c8410fa9180e302858b0c05121623b84848e6b213424a87350f993f0e27a870e9f8310ec2524fbf8dee1c227dec63104b93eee3ab88450e953ee61b7853f02c93ede0b786f103263ed63878fb38ebe1fec426439d8aae1bd428a86c50b59059e12a825902ee18cc31a856682bb059c280815c87370e742b2839a9f63188431c46418c8219242d64faf82fa06727d6c52b06a61b527d5c3bd1f453ea61bb81629f4f14642b4857a9f4b05c40ce4fa3826206427d0c5250aed028604e80a10acd3e7e0d482c1070e091a7cec1a50375) (q (ReplayFast.packedGroup 6 0x20bc883c84510861c3a3c3c82d0f0d425636086ab2129441637883cb0d761c3a83fd07f220713bc2768af6a2031b041b786e8a18715bc86150ff8a461bc41e8907ea14b15cc21d84b721490d461a890fd8d6e1b5a878c53321e1136e26484da95db2bb441945858ae614e42c250fb8e1e0f3c59d50f987fe1e843d28845106a1d5c419819121ef13d436b50f586ae0ffa22fc43708bd40ee298903aa1e706b419050bb864242ec1914aff878a1ad41ab812d0a562bfc3a6472f8f160cca005c00b0fde1cba878c6b11c453fb60d88feca1df04b40a950e78596130c343509787ae3e8a83dc4c90212137283bcb3b07a63e8a82ec51102bd1f1e42287c6a00b1bdc355870482b306c4802414f82b213bc0a750518e3a160257ec3d515f940ee26584e4a06f1afc30386e09fff3aa41f88e9e9f6b0b3c1e183fe89cb1aa42724ea18f1221143d083fe9c47132c84b4aff908a1e84417874b07fe1b5c109815695fb074c1994afb896a3f0257ac3b7025a0fec81d904a95e30f4457b4aa7a1b61b5251dc1150246008a36dc1290db51eae37b908c8ebf132c81b474d8eae210c0c886fb8aa61c3a19ec35f0815018637d8af10e9a1eac85c8aa715ea15bc85f87210a7228ec096806107a23aa2030c74d0f5642e4553816f00c22bfc1d881910ebe1ad437887fb109a1c3a19dc33b0a260cf257ac74d0f5642e455386fb15e205bc0308aff15ea28ec09686b507a21bc457bcfb503212bd63a687ab21722a9c37d8af102de2bf40308aff0a460d9c1e886f120fe15a457d88c5823a2bd237dc74d0f5623141ed817705fe0e6c1cf81890df63ffa57ac1390a660582579c6f120f526d635884e4918f15cc82e474da1ce28ec0308aff0a5641dc553812d15e60d643a68af120961d5c422874b02a604241db8e23118e43bc29a852d15ea2bec4da818d016e2bdc216841f07ce3a823a6ce2321de14b457d853515ea05dc83b8aa721ce28ec0968af300c22bfc1ac852b030e04240a9874b108a1d5c3a68547078a06423a6c06115fe14ac0a9874d10821f54264905109b543be8748e22a0ef388c2b787ab118a231c0b881411fa2061c0c489b5022a048c04d9076a15714e485b4e2395fa018457f8af30a4642ac55390e7147604b48778af120961d5c42287f11c4543be8558aa721ce28ec0968af300c22bfc1ac852302ee061c08481530e9e20d43fa8e239c4615ea873c7ab118a231c1b1811b20c605740ba8173218226d285bc13906c642da855c7ab0ae605c40a090ab1f4a2bc48738843108a1fc47d38afb21db049c0c350eb832240ec1ff50e98ade1c742c250e780c22bfc1d890e58d6a1bc438750e38d6a1b52870c56f0e52430a86dc6051061430603e8071004542c638f82ef08213fde2658ff68f2721043c95089908a1e22577c1710ae604d429c8fa51fa2161420181892112061a3d5c7ab15de2bf439090da95df018457f852315de4304553813107ae42c40c3810920c628ec1a990d382a6434c3a550b195de0f5c0b481771f462bc43af86f12161437e0bb84e721bb0c6c0c350c180c22bfc29187ab15de2314463857302e243440c48187147600fc084812f06a6054c3a5874f108a20d43c488430fea43047d383b115f63e940cf8117027e026c01150db8ade161c26289b4a1b305dc0c350d7a0d620ba86ac4370fbb21143ee84f6a1a721143ab88431f46417e2a9905ea06f047429984e495db20d486945818ade12fc29a85808f572bbc0308aff15e60d3457683831d1e1c7457e8aef15e61eac553806115fe0d345768a3b0a560e0c81b90d502ee0f9286ac3bd0262061c8398109108a054c3ab874f1f4620d42a390d38fea15ea576caf30f562a9c5778aed15e2429e0bb90628f572bbc0308aff15e60d3486883831d1e1c7457e806115e643441c18a3b15de018457f834d0a5604bc0b886b7077e3a0c83988450f12210c38785450de215ec57887fd214e1ea63d587a8a1a305c483150cf90961f2e41087caa19b1ac438250cb85e604bc19750c986e60572863c6b70de20f2c38790c5a0da15ea861c4c50b0d43060308aff0d6e1c3c37686f115e205f47d783dd025604d41cf8a3b05e60d4c19750bf8e42161283dc3d102de41ea85cc1712105420626785669c4715ac57b4af981620622030c71721721c9c57e80610d562be45538e2315de1b0437285170a622bec2b4908108160f6c5784e2395f22a9c85c87271c462bf257cc9b521721c9c57e90bf147614940b8908315de1aec2b980610d56430437285010a6214ec7d78fd11f4a2bec57a8af1019e0ec42b486f115f21c3c2578576a18342e40b8857300c2144c7e8841101c2062285fc0610a7e04d485b47038c0e1c0c3798704a17342e457950bd897a129285dc123039d42e635580611d1e1b8c74f870b07ea19cc73c50b78236058285ac6c10dc91c0e30887030b5942ce20f8eaa8e0718fc37a87029f5f15cc7d750b18ff6213482f4faf87ba3eba848c7a10f4e21143fd87570ff242440c850afa0b604b4856c7fd03221d863d58760a1570f847d750a981ce05922bbd06d0aed388e1eb8e2280c30dd403050a18aca1c123c5c8350f1542663fa9057906a1d3a81cc6bf0d7a16b2711c6ab1c46417c421884d108a1fec3f8875f2132151c7d14aed8de242847d9905e8db7045c01144e78dee) (ReplayFast.packedGroup 6 0x15fa801c477092923c6188821b068105b622786d68217295406581ed11e223b4085816d20ed3fc617f833a9fcb143c3734fe3808e2bca7e5c41d083e2d9c30d846c9f931724215473b8392071c219472ba0020c9a085c027021601b4395873a9f6f10ec2344755869e1d5202ec05d0a292bf609e80228e071c5c38141678362059a422c16f21fd210635d8afc907f1494842483d8ad2412241ac523218d20ce0208fc8905b0f447db48258ae242f201ac5c3006920862d88fca903f06c4811481d8362407240ac3571fc906ae0d59002902308047f148058362401a3fdc1a51fe10bee0d582fa85f306ac17c42fd83560bf217bc1ab05ed07660d381d8849306a4124424583520912125c1a90495091e0d48246884b10542124427882a109a0dcc1a50371137626484dc89b3132426c41bd834a06f20dbc1a5036d1f9e3fd87e68fbf1fec3ef473d905a1cf23f4c83f0fd11cae41f872a900320fc41247ad907e1eb23ccc83f0f311d9641f87648fff20fc40a47c590421f123f0c8350fc11fbe41a88328fc721043f147c190821f023f2c8450fc91e7e3cf881e8fdb1e7c40844398fde10e239fc7ef0e7d1e4640e87908e8f20743a34595907a1ffc2ca47eb900a16523f4c8010b2915563f585548fcf1fb42aa47e58fce15523f1c7e90aa913de3f184f68fc31f8427b47df8fca13da3dac7df09ed10e63da8438a04b1ad4578c6f102de2bc2808c5df03b7069c0ed500d82e204d40ce4fad8d6e3eb27fec53f22013fa61b790789fab15cc7f44fd1899640d27e7c56f217d188e0d486229f7b06c48124fb9835e40323b7c1b10edd3e962b98fd49ed315cc7e84f0f83623f3a772c1b11f7910ae20b842a8863105c2184695899e1a52083c4d1020d073e0d681ce83d306bc0f441eb835e07aa12ac1b104a9161e2b785868b0715bc2c141e7835e079a0f2c1af03c9078e0d781e289d3132c27444e38996138a23ec41b08f910b620b842c95e7105c21744a18ae212822c4c56f0b1109760d8825c84af06c412b425b8362096a12cc1b104b1128e2b884a2893f15c424f44a58ae21292253c571094d0c260d98308903704e47dc41a18ae606820cdc573033506762b9819c833f15cc0cf48038362206a2c7c1af0b1d1f561448ffc8eaf02dc058874f8046414c099815e8197032c4e785f78ade131438e8586819717dc0658a550e9e273a381c6ab0e061b8a3a7cb6f10062d9c421806100d614942b48fa70fe21fcc3fa8845108220d43ea874f0e2e3a3c1a78b4b0eae2adc2b981710282066c6cf80cf01ce2dac2578eb68eaf1d5c030806b025a05440848af316b205bc88e83cd16752bce26482ff06461a5c3a984d8947715cc7d2484396da139629884e490070184477853b0c2a130c38b86e90a1e1b0435f847108d22d2c03a8ff5069e07a47728f6903ea3c3a272c4cb024e13923fcc43d0a291ee62b98fd50162037c011813b1fa117de5b785f701951e7621d84b708e11d56097852502ae42647d0474d8a4a1d547d345f78bee14c45b68a5500c21d345b3806b068e14941b28b4b1f4e04bc3aac7550ff91e2629d87170c2a1b823a6c53b0bef29542fb80608d331ef401145f7868e0d944da8b4b16da3e9c3f888450f1204bc35d87b8829f1c5c35590370e0a448488a40cb829e032a16cd0d70da9053e5b88b6f14aa01840a78b6708ba15a45b689b509f614042fb414f96de0b641c18b7114aa26d45b68fa70fe2211442186b5029e0e7655b857302823e941f0839d16b1193e01b808a81972dbc06584fb0a020b6452a806116ce2dc42fbc5fb06b6149435a86d7223e20bc419812d108a20d455b88430fea15ec2a2870f07623e9216cc52f16da2dbc5b88fa70fe2211452a88ef11e61ad40a78ab7139e05c428084fb1faa061c3de8a3a829f04b4579874d16b20ec41eb81770f562d2a065d0fb14aa2dbc065814f16e21ad45b7856900c229541ad852511da23c42bd87f10ff221143fd884310721b5436b86990d3617dc74083af0f361e74416881d10061e042ca86ef0e1a193c8088e8b0cee0b64734414f96e2053c87dc9b516d9350e0978332873b1bc487d414f80c215a41ad852511de23cc0a785130a0a143c3598fa70ff21fec41c91210daa1a5c273870516b21bcc1ce90c71695053e2b4835b1a8a149447788f30d6a350c7d387f10ff221143fd883922421b5434b84e70e0a2d6488a8af3218e10f455b8b4b02821452065c06114aa2dc45b78b670bf6053c0658b6ca24b02dc0928184a247061c0c48125022e41d24dac4cb024e26d20a7cb6716e22954030814f1f4d448632186af0e1543de0c38189022a048c83ac0b100451ef62b990748f732bf459d4753883e2da23a8c437090a116c270c7b90f81117682d814f8ff21fd43fd883510721d3c41b40cb899601ac295835b029e13d427881570ea21d4c41087fb0f7a20e422e86d9083a1a5c27040c98192032c01148378a560d6c03585fb21ed053e265852b06b617ec88f86d709e620dc41c88210ff61ef43a9845d029e107408484e2a23f14ac1ad806b0bf6055c81886d6a23b04b40c8445f895e117a88dc6ab0dc9446641383fea22f17ec36b51158dea1bcc2d651138aca1c223ddc8350f75444684c814ea217190c885510f8a52055a886c06b13a143de87b8156a21718fc2d651098dae))) (q (q (ReplayFast.packedGroup 6 0x15a42bc51338e364012898c41f1ee144be2b383a1225b18d405382588d4f140427f83db0d4d44ae3c6878b207e2bf64248afca253294c83fc16f07a21bc483f51278b32096288fc1770f5544060bb83db0f5543fe187839e8c37186c3744b718fea415c3f89089025e054c0ab810900ce0c8c11f82f303a20cc25acc16f20612d2e0e7800d03cd2ade30b86e288c3173c579417b82f603440cd40cb8196046c065846121b22d647e98b710d6a061c855817116962adc118c131046143ee01b8ff8a12f1aec824c7e11091273e84d857a91df0ddc0ae446191de118406588f38a66047447988ed823a14cc47648f3a0be138a477c461019604744779049139d23be23080cb0a6604742718429212e11840658533023a428c47788f302be04dc7e290dca18f408c0c55049810a0572742c4770fc92dbe27f851302bd2db6021842c96d3144c0b04b67886e400a1c0c53f0c2e0e043744461a09211823abc5690a3212c420f814a875f0ebc26e44618eae2d9c5b78b6d0ad214640658b690962107c2bc87f30fea18143f787bb09b243ec5b890c702ba019c23085fb0d9e0184040842d1d0943ee5b6875716ce2da45b785690a3212c42bc87f120d6032c7f490fb169543f602f81eaa1f7441486c8b58a1b71b3c74550d7a226061a863c0cb06ee0d8c0308b4b06a317ec1a850bf8106057285ec1350f7a3e9482946138c2616b2859c5d70865425e04289ce8fef1f2c3fb507b826a059283bc4ad2005417e021818c8eaf1d5c4e74fa3879205bc7d1474f826e1d3a82ac5f50da11d5e065853d11de23cc042904902be04dc3ab818ca093046c065503580b608ea553caa709b940c61e8911ca047010c579500781a63da27fcc09b017d3fb625a87cc9fcb0d847474fcb824e062a7cec1df0d8a17ca118c16f04613ad63e5875c9c971a5c83d4e418c6e02ac2454e358f8e41ac71a46c38d860c0c34a4e35892a38c62a7870c96d7028405f4b3b81b641ac57ed05f212d2be629689b494ab14b42c4413d827a3e72478c0a31fd9210e3c090311f59032e06589ce907f00dc05f801501191fa635a870e8fcf0d4c87e47cd887612823cec52f13691e06097835302ad17e621b8496821717f43f488088197042c25485f901951d4e0a18afc8197042c25480cb16de0bb45b484b1095a2d9c5b580870c321e74236852f01f203dc02180cd0866165c2eb823d04820d840f5473d8866173c2e987088d371f3426c44e189b60ebe3029054873b126c86787108297136c30287f30af1042e08584c502950cb63f3884c85a702dc0c641bb88b21384241414b94aa2dbc0a590070fe241ac1ce8a5502962dbc292810b200e1fd482b81bb02a60d4c5a582d3156e05c40a0818901c6066a169ca5502962dbc292810b200e06ec3f9860516d215ac169812716da136c20f84c316cd0b4e0dd8b6f0216032c0f68a5521b238cc0c68b59075e03b441f90291c621e0416941bb8212042c47788f303762db481a8ab71f4a05c4892818501c602c47b4822b8276008a0ddc109217a2dbc0a581090ad243644228b5882972dbc5b8814b14aa042c39e87f520ae1494115806701ce06ec0a8422b8d360cb4115473d8a4a15fa34dc10b019623bc479869b00e601fc0758ff88d37210c196d07714aa149406585690af21fcc30284dd09b61a5c20e832d0ea62d9a196c53b0c363f94237414b96de2dc40a58842837704ac0968f69156d052e52a85690212061c0bb817116b22cec55b410b829606ec5b6832d0216032c52a8e351fa62dc41a98b4b1fa62dc40dd8b6d068e07b447788f30b0613fc2808af91d6a1a6c3678eb30e7a1e6c7f988f10372390257cc123022a0c541a081dd1f8a2be4011414b9c9638d40a5822a9c97052c5b68a550216032c47788f3021205346cc807300fe021c725835316963f1447681850a0202c40118f9d8602041a725c0cb14aa042c0a681091b32021c03f814b16da2dc429888ed89c6428c366c5d315e5052e5b78a550a4a0cb47ce810b11da032c26485690af21fc43f9860509b6137436686cf1d66052c3cd873d875e3a520a5c52503da3fcc39e80351c8208bc10d8d991c96052c015804f0fba11240364f9d96de3e74196856914aa14942bc87f10fea41ac82b8151073b13d4097812d073a2d2a7cecb7116de15a452a85250af2032c033832d0fe6181426d8fcb16d10cb6269810b019629540a68d9900fe021c1968b669ce3436c26c410b821617e638e8586865b2da421690b2846f14dc2c142318de20f2457b410b96de042c71a90230457049c5b6410b821641245b880cb03da3a1c6cc8237045608c40438eb31c8239c45b385f900623e7419682da821742fc0858b6d024e38d285fc109206a42f655b906782e2061a81ac10916de43645ac90350ad62da281acb3b14a9042e5b7810b156e05c483390238ad2295429280cb1d0e15e43fa905702a604bc1b08b4a9d5715e43e684dc82172dbc2b484d3099241245b88a550a4a032c0968e870af2408c3f887f502a6036c1b08b4b0d6e40d43f080b700a22da4085841f088e10b475550858276041a83cc5ed03d541de1bc80caa093032c1bc8e868e571cac274400b80161faa81bc44f0fb92cee41f8b3aa06b0424096818b02d205dc0c883c916b1408e52a8b710a56415c3fa857ea03b1fc42bf50078a56) (ReplayFast.packedGroup 6 0x75c8f2825f187a34241498d190b7a06e43b187690ee61e4404f81b104ba3b942cf85a51a36088466891d718c60b24640823303ba47a2119c3b10a1614340f5832906c20cfc682830107de0d740118037007e305c0a68c78844315c42b985e1058a0764025805301ba318a0ebd1e50132097c0eb8d09053e33ac11087630eee3e7c68d865d1a4108860d285090a16143427d8035036e405c68780311a3a1bac63c41d7a3ca097c2b88573048e31cc3b1876d0ee61ddc3998c3b03ae0b047cf8623190231a416f80d883af097c0eb882119ed075e6b98c810466088467681d7199d35ce16282c9199e163c6304c818ae62c0c1e88aa89877097c8f78f9f18760a6467c4c73834a097c01a81b7037200a401885b70b8216f48f889b70532312c6058c31057631524dbcc27190236146b982bb89be10c2123d1e50576091c4db866b19fd26de63982bf05ce0b844db51f19afa0a6462751ef9aaa0a646224c738ae215cc173866b01b231ca123c25f0ae215cc6298cfb1afe355c14c85b7070e360c0dc86210ec61ddc12382bf18e247b607080d88577479412f866718a633ec6ab8299070e360c31085bd03721d8c3bb824705760afc672858f18e147ae2f081d8a3bb47741f351e98ae62e228f3cb2d165612b459451e5813232128edc5710c62476a2f1c5710c62178c32c51e386be0d0a8f0c31d0315477e3f89134a3bb15642ab91dca26b146489a51dd85fe0e8a8edc5ed0cb132a62ff8c938fda1dd23ffc559030d0b5608d91648133070412f8c35051e0a6c14a8c8b194a326c64791db192e0fd416a8ca7191e326c64b83f501310b5631082ad05aa1dec3be87770ffe091c1c48c93062632a42dc86388133188412f85710ae6477416a877b0eee092404c8c5b017603628eec2ab054e316c64385ed1f71476e2ab83190e11476601681b6a3af15c42b980a300be03728e8d1d11a7234141038cbaa3ab14e482751d38a7e1ba28e8d1d11a2a082c65b51d18406084466251cf879e0f6455a51cd80c6017c250500b8c560a347de474380a6402a057c2d70e8602ba805c5df05620b5c80581d8a2371c6c88d51cb8ca61c428e4c437095e125a8e3c5310d524272233c6570882127a218c4670b9200f421851c58a4212bc2bc51c38a4215fa71ac521086e12bc329857f1c6a1fc2856c4eb09e642b42bc51c1909621343e5909b092a13ac2bc41218a6601f4090815ea24b047429984e32146174c892818501622bcc042874f02bd46fe7028ed5050a3d3a8dec25704ba027c15251bb8bf601828dcc11d09c546de177840ca36b173c2e9870a9e5f3cbc7a88edf05023822797cf2f1de209dc7094f2f84ea09ec6fb4ecf9d9e3cbc77682611e993b3e8da826304ea3b3a8dacedb04d23c8a8d6d1ad1da6380c1408f32a35b46b413782691bed46b68d68ef0a35346d48d48dfb04da37ba8d4c273235146d67088eef04d63cc28d9d1b304de0a0476851b39c0209a46fa42bb8576091a8d8c2731ef507260e486af064146be2e881ce9d57146475551518a3245428d6ce1304d63cca8d5cddf04d237728d4c2851d95469e0d681b11da540f681e86d6a1fb17b487e51a58a5a413a8d1c5230af5468624c85430af110ee30c843aa33f15ac2bc40d181a603440114fd182621adc29183d71fa245068a0857aa2db45b43f9474787360e7c0c08258821f1d1c087519d8a56054a8cdc177031146663208706a32f144409f84a1232b11ec01151938a5e11c2891c2ab0572398a7e6c03f0086138a169c12505a51cd6329843708ee1cd438a47eb82e20622064d18b019111e624b87cb09ed06867e29122819303248c581a1033e04fc7e6407f80fe01cc01144398136035a028c54908ee11e43ee87eb00a210e23dcc0cf01ea03dc05b87b8a323021c07b518f8de245528c6c17d033d45fe043917ea2cb02ec0c650878d6a45927d0d0871f410ebe2b483aea0eb02dc83a50858d760cba0bcc1792109462e09d8a3aa31317fc03691878e7e203a8c2c4770931460e3238706845704fc11544bb8976161a7e4c51d0a4e2a627c9cfc91f253ce61218f38a30309548bb517f8c32130c236517d8c8e0a928bbd17722fe45f478e82811bf145fe130827704ea37ea8bec26904d638128bbd1771daa37b41378ec8a2ef45dc6f5827b1d9545ee130827904ea3cc28bcc26904da3d3a8bbc26504c637ba5c4d17717120f641e78ac697132afc1e88b88a2ef0f541e583d7158145c62919170a2eb191c14f4fbb825a3eea023c047086545ce2a2857a8aef15dc38951718a3a14ac55244dd8ada13728b7c56909b945b63e08488a2d709a413a8f26a27744ec0aa51698c8e02fa8b3c6bb22ab45542bc51658ad22a9a8b1c12f02a545862b68aa6a2bf107c26d503da07a15e28aec00f04b1456e37b870722ae0e8a8acc4b90b0d455e1498158a24f027c8934fd18a8e151457b42dd85ba0a92758c4551d6110ee21d84b508e110a621481251fa145361eb914ca2ab441c3f851538c0e1b8a8a8d087226944368868060a16b14ec30a846886d30da485a514f8146008a8a6c3d9166d452e33c8588a2931bc41e7870ea27f44fc3855147860e16b20e8c06703a208fa8a2c09f04b1450e7d3914196761fc2327c05b0c9d44fe33986e2a27b106c2b3513b80ce11b289cd09b1f4d44de81e8fa6a26b)) (q (ReplayFast.packedGroup 6 0x32140f98c0e955715642ab8c9d0efa0e7c18787088c4715642ab82c107421df46b28cf11ac631ac2d88fb11fd6188a3bec77d15560f3c0254c3d8bda079261dc319196d30e61728c8e986302ec0c44c2f8586322a606c1ed18ce3174105820918da16bc6064c29880a32ba60bc31d0e1107de64381f7192d178e285850d23c5170668485c10bc634c2563c39f23d2305a34ac5570a1615cc3618695060e0faa3bdcac70ef6308a60bcc210426358a563c213041e34e2556cd0d0ab2155c67583a1070e2aae555877d87861df2555c57300960f645664aa99552334460b81f3196d2aa655481ef03f23042554cc13040a32c2025c57300961e463b28790936f15cc1e183cf07b20f54566876515911e463c88ac3077e2afa3c8c3c507ae2e2a3bec57307720f14560477b8422084c60d47698c52336a3b2c5590aae42323a2c745042a082466247459846082c60846eb863e0a3c0c546918bce06e232dcc0f0b5e328a101d1d10d22080c68281f10412196a348d1d103da32dc65d81f7041e32c42d78c10840707b40f78203040a33542d78c1a8cb707b48e88cd10b5e305a31dc05b03cd18c66668d4503da082c0f8820919d218a60f281e30bce016c61145fd80b6078a2f1c1f719b117060f68d091a62083c1088c1f1aa216be02d85e703cd16362c6829f0bc6476c2c5458d8ae2196c314858b8b161634658820719c116360fd81ef1989162e65b8d1503ea334226fc5572305000600080ab05890e9e68986751a410136026806c872b32041ec8573079e2ab21aec37522350ce62018cae84631aec11843018ae60e541f342db87de325a164c52117c50b162ac818885771a3c34e42b7878a0efc1dc8ac6856b1d8c3c182f8815b02b43b542af9936323c124c3f5192d091e188818a83af15642ab850b0a1a15cc1cf834107d106e60f380190b5902b63a280ac836f07841a040998ad241fa025c57317260f445614035809e47aa018c05b0bda079a003c5710ae6039406c4001a3ca026412f857103ae0b2c0008007005206dc3b687650fda1df40188035054a314c315865b189e16dc32c865f0bb206ac626403584be075c000800723ca00a40db87630ee61d943be809900620b5c03382cb0ae215cc01a863123b619642f185d9047a0b6c1f683c3009635bc1f4832919d2069602781da809718c42b886590bb2178c04f8ee523b6097c01481b70eda1fb4033850909f619a423881a5009506ae22b85fe834b15c42b780bb138a27044de86b51c69012e149850b0a1a15cc02583e9072a0d041b280bb138d012e6b28d630b7a17f201ac001194d00c6165825f053e0a7416b85710ae6012c04d80dd00be321c1538c8a800f00040eb82cb23ca02642b88573000e0a7c14e80310096026c01a80dd182a017c1538c12809715c40258629034a31841538c5e834b0aac1588cce809733ec1558c708063097c0188ca6806b15c42b98246806315c42b9865b006233dc6118035048e31b201ac65b0ae2162c3148ce0806316dc0dc87650efa0b5a003c00103ae479412f80070526314c605865b189e16dc0dc87630ee600c401a91db187100d62b885730bbe07640258053185e028c06e40318ae215cc3148c39056230bc0518034800f00040eb82cb23ca026412f82a5013e00c43b187690eda1d943b9878320521ccc3be82c9034a001c614824918e20ac415a8ce51ad20b6c2b983ed07ea0fa419a8d3e800f027c6078ee5070a18c42b886590bb2476c124800718be338c15a85bd19b60e5466982af03560be463a85930d1e18ec67386eb19d23374334847f19bd0abe2b9832907d20fb41d34007870a0ac41578c6b072a319415b81db000e0bda15bc57306520fa41f682da849315c42b98034834b15c42b98d57183e476c66c82b118d200d602b80dc8063069401a81b70372405c01885b70b7a0b12000c1d723ca0aec124800104be0c0415982b9056e0b6c2b983ed067231a462f8c6b07ea0fa419a8c668673475c643430180020b2612f82d6849347940eb82bb0002097c12482d6855b176c2ff42498ae215cc15682b30572333c630805f01360372000c1a504be1dfc3bd8ff30eee00d40db81b9000200a401885af0b1a16dc2e085bd058a0a4c16482ad04910b266798c7719fa137c02342c5936e35f215dc1d70596479404c825f053a0b1416b877f1fe606dc15d81b8858b0acc15c8c3923ae30ba15dc5c118aa16dc62785c3189600a40188c0b057630c20ebd1e50132097c284850b0a1a15cc27d81d7191e31cc3b1876d0ee61ccc162828d0516314462385bd059230e48ed8c530c3e316420283e906720cd418f832118a21a0431d8c4d08fe1bac62542c9851615cc1648c2f00a60b7462985e3189e0b94808832907d10b7602982c723d50b262b8857305ce0362162d1e5191e31cc3b1877703ae097c2b88573058a312467882c91ad2188c8f68c6a859319ac6b742c585ca0b062b991dd07d1091e06f80d8846712b48aa42218d2203fc0b58af683af02642ac85570762075c1d0839f05fe323c146828b04420f641ea857315560b741e18ac8844315cc11083d715520efc11942218ae62c0455f82dd078a2e2a0ebc09903ae0884146828b0582091c1e283d917260b7464042c1848e15cc5608aad07860b7456642478ae60f441e783b9190208ce16e8ac28443) (ReplayFast.packedGroup 6 0x6f62e381bd06c20fb42ac85570ae60fa41cf830d030d0ad62ab86770e1106f615a82c507da00040de81e581d20bc20dec1e5056a0b141f680010a1213ec17880ed01c2162c35780610ed211c465786770cd61e440de8cb1198a30446618c5d0ef6332a0dec50909f611c42de8ca1181e00a40de87630ed61dcc39f87ab08ae338463682dd1afd1eae2b88573155e2c14595806d018e013c62f47918a1213ec2388ce31afa360c6bb8c2718de1dee22b82c716091da633e86730e8b33346c382831ab91abe357867d19d233340f98c2c8d5f1abc6588cc504023042357c6af182607d461146af83e6083467041e58b8e0fb400085590aae15cc35783e903ca078c2cf801504b20e82357c5c70ab20cd43d5464f81d2193a1d3c05b01150ad61d385c707da0ad418687fe8b8308146074095812a323a15ac5590aae15cc15a839e8b17171c16280010ab2155c020830b039e449c1d143a78b8e0b1400085090a160e9c0088013006e010401f8aa900c2162c2e0863f0cba19bc38086430be6451c19245c18d221dec2e0458b9a42333413a8d5c874f1da42c583a70b8e0b142ac85570e0a0c3c1d1809f22b50e9e35783a70e8a1a443bdc27d04ea33223a2c5710a1215bc27d866f0cea190c3b68d511a9a26d421987451a951db613a8c84874f15c4284856f09f634242e0866f0cea190c1d38d15136a10cc688874588d211448f3458b8ed20b443a28d090d5e1704337858a8e8b00043a24769800201842e385570ed21abc2c5866f0e120c6c86c46af86160c5c18c86ae8ed30004030874599d234840f781f903f63334616822f1b01171e1f6857307ce171a399c1b104b6169401146af8002155c38491af06491a561308cbe8d2335546848279197d1a362b5907e8cb7357467f82711b0d07c632d868d198a07c4670468d83fe082c658465b99aa34e40fa8cba8c7317540e745c78b8e3272314c041235d188e2cc81ce8b8f0fb43be45c18aae3464384828318750b6e16d8c9c8b1b027c12a44318b960ea602081ce868b15cc3ea828d07d10ce661a8c850502326a15ac33507d109261248cb704f632fa144c01504b1092613b82811a1106e62f385c50371091e46f88dd218108be2e5822f044700ec0e740fb844603ea0dfc1bf050a0a046aa421185fe0fa2107c7451976306c1068d38837f32fc1438cc8815b155c384409583da32140f78207190e03ec651402d805a025405681be83ef191c38441e987a22eb207dc5e70097016c0f4400181f6000402582470422083c0fb4211841e15642ab84fb06160c6418b90a304220e7c8f48cdb1ad631f469481f903f61a3c07e8c211ac610c46af803309ae16fc39842118ae60842107c1ed0ae607940f185e700b61dec185820f04230ce41f4420f8ab2155c56340fb8002012c07d835f049207b464b8211041e196a124c001009603ec1af81f683c315a442240fb8002012c07d82cb056a09242e040fb856a0a241948247039a072c0d6804b059600040f6825f0ae617041a283e705820c041c2824d049e0ea43cd878701f607840dc86a50d2903ee0f681e70b42179c01180fb05ee34941088d2a868b07b4285850d0eca0cfc3be83031a6a08441078d631842169c34842b58512091c2ac855706160cd41cf86ae85130a24146c50b0a1a0d0c1a0830105810a2612385570a1614341858319068a0b041488708848f012c000824703de3212123c0010096321c0f6824703ca078c2f3805b051233141098c10851307b410382050c51091e165820303da0d7c19a87650efa330410382050c45012e12f850b0a1a30e42c6804b048e0b04180834123b60ad46828d3f05120a341458cbb1a7a31042de861f005a18e40df42b59872091c160804b0a1a142c2c683010682476c0d8857307ce093c1268385000207b412f8559056a072c0e68289051e0a446808d1b1a32171c0dc91e10d29171e19485a10bce07840118d1501f6208417b8787102d0ad615a8c39048e0b04025850d0a161634180834123b606c42b983e7049e09341c283290002097c101831f064232e4665828d19921a942e385a10bce07843a28cc500722084011881301f61e0c17b45c783da079c0dc805b0b8e1d1215ac04b0a1a142c2c68c39048e0b041808341036215cc1f3824f049a0e14194800103da097c0da820b0412080c18f8321051a0a2c3998745184e306460585e70b8e16f401681b9037e1a3415a473380b600e40f385a10bce008c6be8c4f1a5603ec2de802d05ee40b40df42478096163461c800103da142c2868765048e0d0c3be8d351982082c10486239ac616bc610404b8b1a30e4000857307d2091c311873305b626dc025473383da34c465f81f1041608243148cd88c4707b469a8cc103e2082c1048768848f091c61c85590aae0a241d086ae848f163461c80010ab2155c68482031a1a2ab4147877d048e0e7a2c6cc390c46000412f85570c8e1c2468c83190636163465b8c791a3616f43fd861f0c731db439986388c47155c31186610cd61c1a357c77d1939188e2b986230d5e35a43be89b70f211abe31186af0cfa35fc000857307d20b0419a828919ca07d466546af9b12188e65785730ae20b9c06c800103da097c2ab85090a1619dc33e862303620a2455583e907ce0cd41b1824f0be61c2435786a50b5a0064009808b190e)))) (q (q (ReplayFast.packedGroup 6 0xc9c18f86930611057e45588ad004501e609b807902bd303682f8af29817046c0c680eb02b92d2e86b8e4103192d060c38115205606223e6c17721d912de25b87cc960b3e4c7c74ac787720efc4f54aaf89864642556c54b0fd104fe2b6915e820704fc08180228e8707ec3a14aab8a46421a421c52b10852aa62b48eaa936f09848bc47e78a561f9a3c0c52b0f01193e10f864e904314ac7e440a381460952353c35f0d4d20760d8901e829714642b4814a902f04d47d744e38a5a138a3cac5391f9d196e37883b90fd10e3e1c787950f2640fc423865a902712942518443232912562578437092920460be819a8fff105c09384e28ff711dc8e447aba13e0fbc1f88e688f2302ec150477d8e361dee355870a8edb08c4498476b8a4a147c4be47698a5a42723b3c1270d62435a3b2c5710b811d1e08d818c8e8b089c0e746af871a1c1234ac0bb0c8e1a460c486678aca1c1a286c4c30a19196e0b7863987a2410a0c8c4f503210e362b28186871742243f28333065e0e2c1c681f31d9518c6858818d0c27062418d90a08bdb0dc42f1c2eb082106d60da91a9050646ca2e5d1bd053d171e37b87068b83106c26681770dee159a2dec4a9068a169e2d384ad0962257a2d3c96b095e256a2c7c5332371143620b8419010a14f4235450b895644c21cac6470e150d1620b841921690cfe29f9094867308a421843078a7e133420c86c102721452180d15103210ba639883a2858b252c20f89508587027c40e42c186b2467215fc1c106410abe25a8fb6851b183c309420f93aa031c4e4420ba0da4412104c5450aa642ba101cfd1166d00060038001006207f638f8410812b02540fe8cef04ea32ca0fec2630d2902566848cb704d233aa000c001012a00c41b88061000e16f204ac007012a32142e08c8e812b00c40fe835f000e02520fec0070405078e0068015017d06f634881bd04ea0a0c68c41bd996e09f466441b9808603662e784328063000405680cb000e323c64d803104c609f46458731194900c66478c9b04f630d2003c5590aae06f401883b107421df41758001006215642ab81bd07620e843be91e906be178c00381af0a16143419f8303055e0e5406c8c0d03c633b465982090d5e082c60a8cf70b4e06e20f1c5590aae0ec41d08395057e078c02d81e70bce07f4134838704de277c0748c3683fb34c46a8820b197d078e10781e304d2307c1048d3083c732fc13886731991036601885590aae06f41d883a10efa47a41af850b0a1a0cfc1888186800f15c42b9800701b20ba41ca81e31f72163c2cb81cf041d078e2b8857303af003400780dc806306f46458031037a075c64e82c103c60a3462d41e383c630d41378c9a83c700042b8857318b6325c00380d9181e0ba4030821503fa328c2c78c8683af32740de8401058100c601881bd0002078c0eb8c2f0585075e0f181d7006206f4330865a858733ec6ab82bd04de09a41388ce518a6332c6c182170c51075e0de82c319e219ac0eb42c3837a101416041e3806206f40f18ca7195e0b0c24786770d0235dc67a82711a990b0e0568571173a101464e41e38cc219ac32d4031837a02b400080cb03c6100420282c5006236241618cfe85b7194c5c041f18bce085c2e58b4a80630bac333806100620b6c15e8ced03fe33da018c1f10062083a16dcce90ae217b416d41e3800202b406581bd0ae233c40f18cc1058a0b0c15e8d6919b617b410b82db83ce1964006862283c7000405680cb036a078c162c2ef1391078e00080ad019615c416182bd1ad2336c2f682eb0cce196403085a7187a0d7c10741d7858635a20dec0ad0002155c0de82c5201618ac33082570e8e09641c28765060e0054007801d013e075c16d8cc11a8e31ac6b48c4905020c041638cdb03c607b43b391d8860319846b485711682123c33c8d6085b70b140de82af0002198431582570aae1d1c1838259001e00740eb809f0671075e2e881d70452073a162c1bd0ab2061c2ab80010312027c12a839f062232743b582af800215cc1578ab1229a0f443b28b38855f00042b983d9055e1d948e742b586220e7a157c57315620f5455941e58ca62fba0ebc62b0362142428587d50ba217cc2d641bd815a00040eb87d5037a0abc202876b019506f60eb87d5000206f4056881f0c56096400a809f03c60f6c0f242af83ae1f540de80ad0002333415780cb00c210046a2863104120f6c61685a704ad0abe0eb87d50ed5075e0eb8cae837f06fc6228c37050631420ebc0ad000215cc20280cb07ce0c040eb8677056a0c643b5428d8ae215cc8f641bd837a08946148344837b06f420282c50aae027c8ab8706837b02b400080cb037a0a3404f91570e890a3600080ad03cb0ce406541bd800202b406586770ed502b6000857307da0b142e381bd0ed202b40f282af07d20b0417f828d03ba027c12c831f0b4a00fc08a8022855f0b6c64d41e5837a32bc15782b5015a06f415782170b8e0fb418981d6815b06f465782af058a000433b80ad0c720fb40de82af195e0004162876d0cfa0794107476d837a32bc1578677058a0004056876d0c73010431c476d80c21dae64d8ca5050632123b4c5590aae1d8e0d981b107451cc604f91568d5f1abc677826d1aa91abe134828319f116f6647876d1935069e0d388108b1703f4013868f0e61) (q (ReplayFast.packedGroup 6 0x12602490b2863733ac36c87211f9e14d42c3851722b20bac33c870b0e0e1a5c37685650dee061c08486b50636102c1d88cf30fd2211c42486050fde137436885fb15311b666758fcf0e4214d417582ef0b0e14ac8ac86790e161c1c34b85650dee061c08486b50db20d6c8b08b1a99d733c48708fcf0e4233ac20685170a6a0d1c1b88cd107624564679898d19de2642679ca491482291c264856d19e533c6675837121c23f3c3908cd10a6a10340488ced07620dc41a391590d6a14ac36c8b1b099215b467889fd142e33ce0b786f108ee0cb43f44b1b940633bc50c46d9825a2c6c26489bd138226ec23b843702de1bc436c87b4963704b45788b1a99e3107c0358dd499df17ec6734ceda36a10aa675c721082110260c7840899d32a14673c6b50de20f448844cd182ee43648cd830d19a1339600a817521ed1b360bb8d331a6a1b32671c23114ed33860848b4b8d2e2d2a66fd12b07ae0cba66ec6d5105e036c83586fb2239336e82284dc99b3010c0c545cd89d23fdc2e690c699ab328c03d82408d9b059c1d044e38a5a428c36684e299a7049c0c64c0d824e3032668c6f707460e7c39884030e0d333e053825c999b09d47824ccb8c56096a2a1c07303ba08e2245c1ad03620a72243c4870a86122a606c7670b9a1ac43ce8c0c9993070414e4cc596c61bac52f4cc389fe14041a04cc185e60c8265fc30d074532ee3948cb785ca1042575c50109fe0d0460f8aea9967175414a83a898e708ec6398240994f0c646384c0d981a13a2643cfa314ed313e27d85668b9b17342e784e8982314742938c0096e3307c8604b0188ee12b432991c10e2524be21f84708c131a5c26e443b8a5e10ea204c4091fa21822422c4ad233d18262048609108a28cc4cc484593321c7c1948c108c1310241a9852b0c1204241eb8c4e83a317d40e844098c1224bc2048b01108a28cc4c548458ad621145364b018c1224bc8808b009607027c05f4b0188120d7c8588cb68813148c0848c610fe21fd4835905721de0d1c1ad8b0322021ad463183b107b22c042044b03825a148c0848c610fea415c877835b068e1fc483586b518c640941d883d908120bac58144098e3e1022497c92f16e132166598410925f24bc519910113ed28ce38f90df216124be497871f216246dc1af83ea896f11d425b46099466182464390d9065232144d84c878c1228cc86c8c8698e33fdc6384c8784620ca46428a0495fb1d6c57e4c858e3e30461f591b6978b0d4c35b87ef0f163eb4197869705e60c8a565cf331e4e09d4769460994661824565835f216226c2304ca330c122dc653b835f21622662357c391048629aa318cbd50bf62c72304ca330c1218c45df89f721620e34357834706e2329c34b8b11178a17ec2b6841f1821182651986090c630d7c8588630925f1bac50246318c621bae09690248c631bac5024609926224bc38f912113ee130c1c686af0c62061c38386a5016e3f1431f80750b5a182463c4aeb83ba008a519cc850d6e148c2b58aeb1fa22dc451c84b10af21fd43f78a3321622dc44c14a33868e0dc45194b718652321c2918b71233e12c44d44b718fea1fbc7d686970fce17d41a986b70a462dc44d485fb13392bae64283291fa22bac6438982883b107426b913a95d704bc1a985230ad632ec3f38fad0bea1a5c7fb871f0e0a1c2c2b28637031602ac0dc857b0fe61fd43e090570f024674033846d095212d4245848909ae11dc5754cbb8ad62bb265cc56b0af51abe38f86ae96e30bac1b88b709467445c5194ca39946090265bc56b108a2632659c3470da932c61e79154994f1c7c8664ca589fe3fea580c2eb1601328e81a808c994305cc09e4c9d86be42c2642cc8506be42c464e4c2f985e3d0264ec6eb0a4615ac64e89a5218a1ad48a489a0993b15ac291857b0fe241ac35a907f19422632375c35f07b61bac1af83db1939328663183d913bd1bae0bb82ff0dd60e6a64ec17705fe0e6c18f818b013e010405f4c85990a321e177871f21b20fac2064c859346262c63087f101b6061c86c8169206227aa640c12720cd040e0b88a3b033e026c0814c7d8762447a63cc79d037211b263bc53d216d31d608d90c8868714f41a140478b9e011a1a1c037080e0d0c074821f00b6023a34dc4b1083e1a6c2bc4c7380b607aa638d00109d131be258915498db06b418f4c6b9f8a43da634c4750941319e121839098cb01d4238472b824e1ac43954c6384121c3a630c56b20b5317e1e8918e98bb426482d4c5b8aa6064a62cc177186131560968af0885b2db461b842c98a70f1462684ef1fb5314675a84969897036c8358c4a989f04bc8694af5874a2bd2626c6b5078a0ffc87587a10aa6441a625c3c518931fa42a9911c988f0ee488c865a988b036c83581930aa61fa2620c52b06b21b5a61dcedd136e3c9261cc0bd186f048c0c64c3582ea02d40c44c2f9e521b3c7a140b98832133428a40b3816602e40114c2d8e760902608c51d18211d3e280874e820f0c14099810698533d2476b82831ead309e27c850702c12da627f8b68984704dc0324c218aca061260fc1b3035e0d0260dc5650311306671c8f6b09ae3dba60ac4fd20b9304e238846b0b9210ca36cc4c90ada1f8a369c6d309da1b62608ce710db104862c78e2302421b32607c36b02c922ae1bb90be8d27) (ReplayFast.packedGroup 6 0x132435a80ad06d61b5436b86970bf63efc4e2864706ee05b469b808116d505b635a887b06ee34dc6e080a10a1627dc0988afd0fc21fbc0b6450b86ee04e417f8163063e0104575438f8a3a0f140b786f10cb608c442389f70c0a0d8c26c869706460c9c179838f074a27640e089c506ae33ba03ec1c900fa021608d80850a7a43c460a818d016e0a662618c1280fb072408d81c905320d1c1ab815d217e237c46e807d00e231aa14cc1c921b2459414c90f1078a30440c7850b07ca22ac0c6842d107625ec5ea8b630c622c7420f8f8d05a22c14218866f0cfa30a24bdc3c50d6a196c67388490fde1b5434b8c19074a46ec5ba483b982230045ed8cef1665142e0e490d922ca04e441d906306c642dc0c6842d0ac6302c0ae8b6909fa02dc03880df183e3f14250894112ca240c4bb83a50a1520ee4bd897d19ca0d8c65090c102b90dae41d89e6811304e4044836b1f8d2be631b848894ab3f14892495383920a644a98955142243c45f8851d0236418c67290a7115600c40c6855f02e643045e68b25016e057460a8b6f0e9e0d1c28a8ce70a7a17ec5f2489f87ca3aa23ecc17703151f1623a87e28b130ec41eb911f14dd072614c81c9190611142c485f70f8a41444c847c5932a12ac29384770e3a2be44cb84c90ada107c196898d0dee139c34b84d90e0e1f6431b87c509050cb60b7832c8b1317dc222818f0e3a12e452a8589132e13e427e84c90ada31a44c686f71546227a634c6b502de20b419680c118d1321e1ab834d068e05dc37b876314e233f45224c838532072422285f7131d31f67ec86d498b718d423e4c4da0d6196a296c52d214530ae278900289bb106480d4445888a13745dbc35902ee04b441fc52b107d2a9e1e08aa5859a0ffa551c71d230529de22787e0907f312c83944dda0a21372243c637090d20c62e08b2319fa2ed2271c6f702ee0bfc17444dd888a05dc271852b031e17dc4188353107e04245078a7717621c7488f84e707621a5c62487d309b929de2b6852b22be1f4c4f68c7d189120fe37b817703161c743838647107e0534641889e907f1bdc38e87070c8e20fc615889e94d70bfc18f83a30382071c5814831888a17dc0bb84e30a56283c418871d0d6a139c34b86d5105e1fbc6248afd0762447c5d848318ada107c41886970e3a139a418c52b09b2181441890e289c7049c271489f82ee15bc369c6af04211b3635783a289c7062c2968fcd09c513be1ec89e0888b111437590510bee2be41ac812d031e1ad41e28aff189220bc3a58c41206627f44dd871d08aa33b47b38f8f06c20f92222c6eb0e3a430c4fd430d86b214ac35a83c519b90aae1b08f6684a7098477841c985320c3454888a1113e0aac0bb86f704a61f3486c8aa5024615b42228347069a0d5c53b8a4b05fe072415f83a30d4a093c12685ad0ea61b140ef8340888b1f3455290d9021245c435a8aa70d2e0c3a129c30d05322a44155825314ee0d3435b86f702ee1112129c6f702ee02b444f88a105fe0e8c277834706ae292c0e486af0a0e141426884cf068207740ef85ad04a6008c0e38123063d1abe7ef816689df1ad452f8a6b059a1bdc0bb82ff0746447c1d8889f114220ec1ff8c4d0f4213bc67c906b0daa1b4c38986970c56190c32984e70d8609642d68aa30cea029c23345438d6e0d3436a439386c2070416f854285570c3454282991522196c426903f0d5e297c6438a9114d60aac1ab8a4b0382266405d82df22f90aae5488a850cb6213c3d4884d207e21243f788470f261bc435a816f19e6412c4168fb5188e13bc1558a4b0daa0e4c1b081c10d2e3302357c299061a2a44542865b108e1e4c378816f19e60e9435742c186b21fbc82b878b0fce3eb41609033065e0ccc34780fd18b50c366628bb70532063c1868cfb02ee436437b83e9073e0c54187c6471f7d0c365db80ad06b22e540bb86f7061a43648cd812316d62c0c65f8c94861b2edc6628b95015a2e3c1ac8299031e0fa437b8177073e0e84187818b061a34cc7ef86cc861f1bdc0bb839f074202c439886cd061e3efa662cbb7198a447c1d88359025a4364084919d18921d2a662cbb7198a33ee1ac812d204a2bfc6268a05163a0b2c05d81c122f933165db8b9586b204b46628af5172a0b346264c5b85fa1e140d34b07960e0b340304bb7853233ec1a98bb70a56316c0bb86f7223e0bfc1d883a321b2466c3e681090e622fc46248fbf0fa6182267ec6f702ee0bfc1d1919b19ca30c487b8cfd02ce0774282834099fb02c405b875299f7316c14c8ba10dee05dc096852b031e1ad41ec8c49105e1d2c36a81530d2e04247df818b19bf1cc4108c3a304220e8262dc2990dd62f32222ca770262063c1f4844519bd2e3e1e083bd171d1b4e41d86b50e121a5c36a86d309de149c2fa8c4d1536439c4cc483b878a1ad4417883b01b641ac3d487130fd20ffc15c8c5a8f230b9c3c84c4981b641ac6244cf98d6a1bdc325871310921fbc36a869709ce1974384432d8de20cb432d4cf781760b7c14e4cf58f961f62679ca91076e2a12678ccf107820edc5ca4cf1979a0f345d04ceb8b4216a436380b88637106c23d905285330c6c08d83730e3e0a6258dc37321610a66208818d02ba061c613803701d215642b28b6b05321c1a36cc4a70cd21282204c22719650c6e606831b0811))) (q (q (ReplayFast.packedGroup 6 0x2a4453d868d151514ce04486230a660722369c17718b21b4a299c0890c4604b41f9c08918c21fc4835902515d50e362b286f50dee1bf460d838d18623a6405883170196096c71f83f184da39621f7c81514860d4c5854299895a3ada090ce4503de3942089cc61039102260908299068e02242fb812105da0a641a68359068e0fbc5348c0d015a048408983f10dee43640bb85c102121d8c67e879e87e30484176878516e10a6609083f1053214cc176818f07d20fca2a6c6d502ff20bc0bf8838853304841f882ed031e0ddc14c43f18bee044c29383f10eea2e3c53486b5025a312c41f882f0e9615342a98c4120661fa422790488eeb1dd41f88113105a3f4486c8c0d02121e7e53a875714e51dd61f885f70eea1e7c0969025119b07245ec479f99c62a123bac3f1105a3f445368c0d20fe15a453a43f1824214cc1f846cd9f7643bc2a38c5c8a6702b41b082ff192a1bdc0bb8c590d990fc609082ed031e0d8414cce69147a0fc4740415b8f3e1dd2090c299214e0a6429988d1119a04840ad48cd868e0d3446788cd17b6046c038815c82b717dc58e82311621048646881130a6604848e187f120d63f4432d8b088243234408982990a660f142fb818f07ca291c0908e8308ae056c6cb48d18532429c14c81390bee14cc08989cf0242470c3f8906b0cb623444698ce5023629aa4e7c1c9139d048622384b11632048483f85691661291e293888319ce2c7231ec43723861fc43e390768a670a64853853302260a640c783e5078a17ec7548ea30cfa291c31e8e6c948f0d5c2fd85271105273e08d9063194205d44b88a548a670d5c08985fb05320f142998c530c7b17dc16881c9023645945bd453386ae17ec293863d21f214cc1ff4885939e1e9a441c6b510321b5c2a28aec90331ad4884463d85a20d5c2fd852706c63a3c744867b0cc619bc7438e8d1d1612c430f863d103240a426e8ce715050a662fb8298907f0d6409685270d6a312c1e28af7105e1d2c88e854b0dae40cc53b875a85330a641ab83591496220c4428c0d0d6a0f145ed8a491f4e1fc48358c450e260304523864b0886209214cc113053220fa541c3ad07f528f61f38e82907f20fc5258c0d0d6a0f1426e8a4907fe3e9c3f8906b188a1c4c15c8a3c907f149c2fd883f14d217ec62c83c509ba314c7da82d1149d20fe6068ce90d6a339c36b913715050a660968aff107e04b441690251639044e2fb8298820f044c08343f386ee0fca26ec5230f421e9c0bfd06b213605fa14cc4dd214e0a62550c0ef01f20304254849689bb0a6404284dc91ab0b3c1ff45338f4e151c4e744dd853213741a3835711a9137614c853309ba0b2c623453395422f52090c5330241137614c818f0236418c8b2817509ba2db45508aa707ca3a441d28fd116992a9e831817302ea046c8b2836314aa39a446a82d111ed2a868318175023624e45358fd1175d235608d9063115605740ba817311aa235c86044dd82360edc1de893914d62eba14cc29909ba13042ba8aa089bb2edc14c83c509b92a860e48a9485b31ad416c865a95031ac4296483f82ee20fa26ec3590a5613042ba81c909ba2f4457a8b7285330a645348a8105320d6429581c921b2316408490ef16f62eac82b87a5154d2a0614c8a69053233c41ac852b09ba2e52534c1c915411eae0fc803489bb4594618810902d23eea14cca81053229a21f9c7ab1d010fbe1f783f31cd50a6605686f7031e1f3486c919b02ee31642e08bcd022a02c43b190f709ba01d410886af09f20a62540ca69105a063c1f384c3078a30347488a8102de0e945f8819301823f5c04c8a5c97e31d84427865a9503299454186b51f4e1fc48358c450e260304063864b1f822a02557c2ed155d291e51e80c7148d2f6e6358bcd816e30da5b8c7ab1d212dbe0d981b107352d9e358870894d32d9c5348b6d83922fda534c569015a20b444b8b6d190e20b47d387fd0f52316452b8aa714d12db683f8a7c96cf303454c882d18012cce08d88aa964b10dc255845a95d72bac5c94b0587b22e62575c6b507b2318a03ec07d17d529ae6508a5586c604e40ae8b6916e128a65f08947004643040668443239a308a4bdc0870c3245fc1768c2c91e713746324623825a40945e4405780ae008a1a8c52706a105b60b688f282ff45cc3f4410782fe041a110c2f704420be2040c081023e0572147c041013e0a3c311825892a71a7c80985fe8f0b063c1f341d985fa1e140ec48ed86c6410246ec1c9132520ee2558b66905b148c1e286b5025a312c104878d8fe238dc57b47438d6e04c4197878d213640fc3a147f98a8620bc41c80db21361d0e71b8faa8c631adc1a683bd02620ccc36b83ff0e860652285ce791b3e081472241e987ae07a20e4c07d039211d638e91d4871f163c476811d19b10dae36287f8865b0a3c581416d8a7a047421480790b1e105c52a4089823642fa03ec1c912a601f408d90f1145a13242b6816d0a7a0cb4502817703160dac1a6835713ee02244e2436b945a147426486b506d61b5436b86970bea3efc27381b909c627dc33a813115fa11a421a87e0865b1ad4196882d08ea11dc0608fed145105b64a9807d039243c4516856d0236286c20f838f140a05dc37b818b16da05b41a3834d06ae27dc53589c482db046c0bb818b020e1bdc8788a2d0a3a) (ReplayFast.packedGroup 6 0x1092524c4d72032403c35044b3891e12ca1b5c1390a7a0daa523c015001e023a51ec015001e022a514d1a923660a1c1388dea85f71a3c17d406d865601b24e7c34b22c52726394915892f704fc67a849692a71c748ac43c1824602f40c54193818e0f040c990ad18a1253e6e684551eed252600d8011017d174e2e9902291c70a7c3848fbf0dea09722c8c5232079069658382cf05a22d12036c7730f0606942c882fa804b009403641ab8b62177c0d5481b9c7e098472c475590361d5246ac1350e8e31d47b480df21f518ce319825a91a7419c09a81190d7923460bb82e9233523162b98171099908d611a83ea915742f483348419082224e836865a9083148c2bf44998f8e41ac24c470d8a560d6436a433d87be0cf235ec1710fd63fe40cd46118d7e1af42d686a30c21177683587c70ca6177438646e58a7e1b920cfc171033d206e40d884104ea09dc70848419036381c14091be90370a0c14282791c091d5640d87551bda0a1c8df475584fa1d5240dcedd1bea09ec77745e38d760cca2d7c63304ad13d60b88c3089e715ac742449b87da01f224cc49b093213c471842c18fe241ac32d87fd0f5242243fa83590d6a04bc1df83330e260ffc15982c086fb06540c984f309ea15442a9849d219e1c521b4c37d0bc508d61bf853f0272206c7f486c11ffa0da418a82350b5e0d0241fc5f713911fe63158fbc84071bdc8974089811220fc527408981121fe4101483f81121bac59c83d722022cda044c0cb01122722418c38507d5087e0b2840700b6087c0f347f998ee1fe434b871f2142418a3fcc367118a2d0c3fc8b450ad2147459e869b167d1fe63fc8727168d1fe62ba88e311c22cfc0e48aef15611d761e2875c8fc704e4360836f183d1eb60b786f1220615fa3bac53f029d1d7683580db0ee90e0e3ae83830f9613ac24d47358a3245ba25bc519096d04fe28d813e80f314f403c46358c6a333a123c083048d0b4e255873483430b4c0d0479f8276465a3a8c4ab0ea11e6661087048c7305bc83580db0de218e23c6cb3b0e951e161e2907c8eeb064c0ca85531f851dc6290851917f5064606d906b0e221c4c2a981908ec70f143d087a71d7e41ac84d91731f851d5613f8dee8e971fc42be4743851a090239ed09902a11b4e3a5905701b61fd4369473b869e210237cd09b207e1b4e82d854722390f5e292812d07ae1aec8a082090a8e2bda366c06b0ea918c61ec91ca8c47006400e841901aa1282308c6110dc5182609681948bbb12b4615417f8a4605fa2c5c1090fb1121e05584868b13082409685230d6a31243c6456381861944005432d80820cb21e6c3cd175915061ab88d4877b0e941de44cd899a44f2299c26f1e4d0ef616683fc85630d8c18f41d9836631b2029c5230ff20d341de87430d1e04c475f83ff0d6e014c2bd8fa70afe151c2a08fab0eb61fbc3c587e10dae0ccc22585b30bba07ec4a94053869a0ef41ff86b702621fc43fa80db21121fbc7d18fab032a18c419986d702d6014c15882d10bbe076226ccfa70b1512de2b484d888cf186423443f38f5a20221f7c7990ee10eae08a8ca083a3074419943918ae2119c2d686f921010e0e3ae80db0f961fc48d04377824e1f621adc6b1024e433438585650b990d461c8884681030ddc040407d811201f41a885f717d50d460e4807d8aea01f2089cfb3032d02162b58b0080fb022403e8085022602241a8807106b6044c1a880890a4e15ac25885790fe61f0403890f102360e0c20f8b4b0d350e0e4a8894f17b50d46293811301120d441c18bb307ae046c455815d214e2c841a38bc90bf61bc440c43518a4e044c04484b10ad615e43fa87ef07561adc1a88b3318be429c58a43ab8a4e15ac25885790fea1fbc08990f101120eac3ab810902ba0d1c1b186b50dae17ec4558b0a87572ed41c1c363023605721adc94b12922f6a042c113214e0224089835b0a3a1ad40428bdf17ca251c4a28bc720c62f34672856d18be158c0b984a9095a28a21add0f1010a2f8a0f4c0ab1541044e0f485f7011201f46068bcd22e2044c44a889315162a3c5ed856b099212dc53d86f721b21cf4084917f0eae2a22089cbcd181a0bb4089808722fe2abc30c897b09861cec06c8361047a43f43434113811201f4295812d006230340f683f30756044c86c81770b8204243b1835b0a660d1c1a988310eae2eca089c07d0a5604b4311856b022612c43f987c107de1d5c1c1869a875700c40448947128a0eac7e88bb10a670d8467e43f380fa04b42b286f7030e188c08483ab0eae0fbe8128bca875740945e343918f260e421c6c1b3035a0c7c19081090c110e0e20f8ce0844305dc3b141e9811208841f786c9070602240f48089181a436408485f722e201f41ad8fd114dd0d6e87790570fea044c7d38be883d3063c1f281e91d0508861c68c0d00620ca4044818f0bee45c403e835b15161ad42b5907f14f60eac17f85890a661e6c648878704410d6e044807d181a0fcc1ad86d31646447c7d383b118921fc21f9c08900fa0fcc86c911f02120ec436643f3825a022403e83f30c4512de35a816f07a21bc48aa87e909622a242568847151a1f8c06684b6871b3a7c2fb8089031e326c64c838d0a661dd4369c12d06b6409458a45338dee1b4a1c6c5f71932326c044818f1d020e3436985330eeb)) (q (ReplayFast.packedGroup 6 0x2c8c6c8804f044a395c0f6802b08aa0aec732839f863a0c4c7178e55029a03f4036c06f00da1ce215dc4550b621b3c1cf86011c5e2024188880105763952350c3f11c7618dc12f86a11cbe10c458046a1964636441f88e3b04be3fd472d863708aa1a8418e8e65062e395c10a86cf165e1c5c38546a1964636441f88e3b04be3fd472d845500562cc431b8e2f16021a7e7fa8e5b0b7632cc73284d720321ec441486a10d3e1b3c3478e5706163952591cb231663394c13e8e5896470fc471d825f007618dc1138b0101d2291e52380be96032c046f18ddf04e2379a590ce3b1c8609c471f4b1d963a0fc614183f0963b39841348e988e8b00ec3a24b19963238ec1408e58963309bc1358e3e962b324c3004b099d7211547574b079d7a436c75c4b01960239841378e9896030a1c1398e5890373b0475d86cf1d1d0286050881b13ca09ec57bc2651cb127966f182631bbd206e0508e531bc209bc73540a181422bdc4f2826310352bde0508e531c762bce13a8e5881432bcc12f8041017e2ab46448c8b01421bf47334af384be010405f8aad15e6098c6478c8d01421bf473c4af39932326c05086fd1d3d2ab65538aad1cc2098c74c4aad84fa099c72c4aa79ca639d41388e6a951b3e940d04a819f4a41d253bc3a518cd29ce1e281908c3714ec360836d0c3529a621b839c945f0d6462346db8db640ea516c71f230507a621b847703d212121cec65307391f2655391348a9f153c3e44a27823a419a510c569154125ee7b48019003a035a408c47712f51b0e37986c2892b471432987f10f8e41ac71884948e9f14fc1bd81628c5f04d4408447d878602120b2c62f08f904ce2b584ad14e501c629f80b1016e059403890c120a604cc84541658e9e059250cc3cf0ca61bc438a4a0f8d6a1c4a501cf3b08aa36d24fac4551ded27967298e6b04d238f24e1c647136f1c5c2e34137826e401a1dec3b5077926be888857a880f1f5420341298d621c8454087690e1604a42e7858115e5265e3558379156d10e6071843891df269c0e48a0a91a7046c477483f97262b0c1e48b8a8d5f20fc5a2439982ee0e6435747238e46475227fc4ff22f626dc78e44ff9daa3bbc1338eca868704e41b990b718ea1d1c27f834290f30424833487782361d1c63a8409063d0fce7c486cf1f050e7e01385b308aa135c21383f30c010cf6159865485a73e945ed405783a228bc19e899705a6283c02b887707b627d41a989e507622a341cf882f1f5a1a5c273487785a6283c546805721be102a19ed0a700ad08d60be8123020606220e8c057200a0b4c38d8a0e82c31ca42c0405780ae28b41698a0f02c21c9c517416180ae28840b081c9135d058602b8a2d05a6283c3908795132e280c19e89f5220a21243f78fad0d2e29a438540d38246040a02bca0301a627d488288490f160b4c507805706e20dcc4e18997025e1cec4f2405793ca280c06989f5220a21243c590570fde1aec1e582d3141e015c4cb812f0a4a1cec4e182eb08221c945178bc506a61f9c08481d102a9034e50182d3141e29dc556907e80af015c51781610d6a0b4c50781350f2a28b443c887711a6419c7b48a210fd602d4042905301a6289a0b0c16105a60dcc507416185a6283c38f82d3141e102c1698a0f0f2a28b4510856b1406015c51785230de21ad41f59155096231dc50c405785a6283c1bf871b00ae102c11a841080af0b4c507853f06fe04d40b08165007204d443c887711a63da40888c3500ad0e7e8358a8d21120b4c50786b50fd2452438985530dda280c58089f515ee26bc40b83dd02fa265c865839e96030b4c50783db19a23d9257bd08901b604c42f182c7032d2a36169871f141d29ce32984772382472a52ac6470e2e1dea169ca5515ee0b4c5398a8d14052bde1698a2d155b15ac51049d7910a0ff23e4c4f109390fe638c900485a70b4c4d785751fa628bc0e48a2085a73f4c51790511432149c16989f50d6e43a44a98a210a0214e451384ab14763da44cb843708ee0ec4060812f092e1f243e587e110962ab2169cfd3145e21e443b814102e228ec7b488c713ca0ec450186b50cb61bc4424884f0fde1ea4855899706b22bdc1fc83a50312275c05a8a211682034c51382d320a2286257bc997188217d416582cf059a270c4eb905118720d840e08ca280c7018c0f34aef841615ea576c5390b052bae09a8ab182360dec8454aa789321fc2546ca2d154228bc546887910ee1c0e1b287029543148c862865a94e705dc5508a728ec71e843b1909120d61bee27686fa954328b454688c7135e20b45178a918e2e4012546ca2d144215ac4fa86bb151a265c292812f069615ec3f887fd211241ac3d483330e260ffc15989e4951f0f8c8064a8d944215ac8538a0320fe43444d74a85828228ea541c719212929de85c89ae82a704bc1a9815291870d2c4614a75904e4412539d063132d29be35a835920b129ae7c28ef104da3cca3d6c7ad0c721fc2534c71d1442414450c8fd322b2161c5178a270cf21ad4534840d0d2e29ac2738a0294d70ec435a86f105a62792534c71d0b0e19e48ac8a2720a228643ca89970a52103453483b10e26194c4f24a6990921fbc7e98587145e19e46424a5587862792356c50709f23ea22e2c6ad0b8a1b8a279c4ad233e13cc3f84a498b7e2922525c47f08a6) (ReplayFast.packedGroup 6 0x41407280f1020610bc23c810f0276049447c88fb1156296209dc8fd11fe22ac52d41258ad64414426909b095a15f2087d105109a426c292810f108a08ca087c8fd11fe0b4a081c103085e2d8c5ae8b5f07aa1aec0428b3881e303940818fa502e21654067813b021e23ac4749075097a061407880390f3d043e21784790b2a144c087856b0ad22df447d8b790e2e0492087d105109a426c2ca81350a02416c5308889110e053a072c103085e03945aa88e711ca2d3c5a488ab14a2149465c87f1021e2d4425e80cf0f72067c17783e2821f1bc42ee8b3681cb040c2b9842f028242e47b48a3b0b2a032c06083b108e62dec5b186af170e2dfc38b86f10ca61b040d591cb10961f2c0879185093a2dd425484350a76185430d851508e206940728d1e88e7050451d83b10b2a1ef40818fa508e62d745be88f911f62cfc5bb86f10db6472c5bc9139109911ce0a08a3b07623da40608595020611cc5c088fd11fe1c0a239c4ad08e61f1c3e587f11096467c27680850e1e1bc459c447388ee12b42b59185092e194c27584f1231e2ce2082c105020610bc35a847316c62d245ae814121722ce42ca80cb08fa2d7a239c47307620f3c51d8141166d11ce217847308f3240448182d288e71bc43f4884d2136148c65c823391f223ec16941058d6e10bc081810508e60b4c20d8903118a23ac47b88fb214a148c37683cb0ad608cc47f44738d6e240447a88e911f2148c88286f1079615ac42491550f1612b447e8595019e04ac09a8aaf11c2221c39d8060820b10bc35b81030a4e041423982d2820b240c46288eb11f61bb40824473920223a447c86f1020b0f2c2b58c6e82073e940b885730dee170486c919b044200fc83a810309a204141cc83a2885f17dc38e842f0c0216147e9898713b6413c09786b70a5614047b480c1234a015c2648587095211cc4a989d513a610dc23b84788c0318042fb89ca885f17dc7e9842e8c431a9436146018c0217dc85589868c0318847e986010bee276a300c5f706b218044cf8aff0e3a3f9403046218c02032c7e990e1085f15d421746018c0242e406546038d82185c1b686e88c0305044638f690aea1abc1e180c108e615d4357871d0bee254c2c384a9139a27543788a688bff05047b445db825e1adc3f390370f0117261ed83428b7329cc8324595819e3da2217c99f085e274a298c7bf091111ce82885f713a110be0e489da83d32c9403381e8884b274c25889d0881f1afc30386e887ab0f541e58b38873f1aac1cf43f185de103a1cfd13f0821051600c8021028a02e219ac06b221d0bee20f875085d305bc7dd42bb866a30f2092c531238e1aa481d86e10b921e24092842e844b436483383ea83b705c43f586bd007e061a0d5c47716f5043e41d8b7a813b05dc17487d880df04244e7400387e2000c31b8b20806717248114003821e00cc001826704e218dc12f8b011d2639ac74085d71fea1d140f68229042e365474b8e490bbe013c04e8e9508ae06ac403880f0ee61cfc0ed832b1cf60c44719814d004e01ba04ec04101da02fc419809d030d043e019800304ce09c41f8863704be2c847498e6b044a3fd207ec5df0bfe324c7f3406d840201b2019c00304ce09c41f8863704be2c845808e6b008200cc0f682270452085c6ca8e971c9201b415e8e1d0136038405f406d8bbe11542dd8ca9034d00ce31b83f116422c04020800304e2099c735825f086232cc74b8e9d00da38cc15d8e81061639ec07e803309ae16ec74f82fb0b72043c3d842fb88a21a0474a42bb9d3a135c36782fb088e11546ca80e905750bee0198a4885773a74367808f0122016402d8ab10ebe39240ff8b3480db09c41338e6b19663a7412f8041039e165c2188e97062e0c447408e7b00da111c22a8d9501d2046c048406d8d1e1b3c13882671cd601b46ca82bb0c0607fc31d8e4885771a3c2dd84150c4206a440385950bb63a6c3358e9e80db1b3c2dd82150d3a404c301400387e218dc12f8e3b0c02111c0368e5b0006395c5808e5904fa394c112869f062e38ba001c63707e238ec300844700da396c2dd82bb073e399412f8b011cb20104218827d039e397c72985970d9e1a7c71783111caa1a3c34e882310561dcc3c187b308e6391c3508425000600ac17d8d910652012a350c63707e238ec300844700da396c2dd82bb073e399412f8b010862397c3678e59008209f4729869f1c5e0c4472a868f0d3a20a4406847f1cba180c0768215017e364408d8a3c8d3f10c472f80330d3d0e7e12f85d5039e010458042bb80da396c300844707e238ec0f68e5904fa394c11382171b22391c015804f073e0fc471d8e5904fa394c1148e5f042e391c2ef806d1cb6089c6c881ed057639922dcc033203101b61f88e3b04be175c0368d910e8a2cc2036c6a11cae0fc471d825f1fea07b430084470b72399418e83131c5e396472a8027029a09f407e8e53042e391c027806c8d430fc471d825f1fea089459845b987e238ec12f8ff50b72391c10b8b308b7316e41f88e3b04be3fd40f68601088e013c3508e2f004e053403787410fda396413e8e530452397c36790208d4316e41f88e3b04be3fd40f68601088e0c4472c8e5504fa0cac72982291cbe1b3c2ef8b15202118061f88e3b0c02400472d460196620fc471d86a10452397c10b8e470bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x398c7108243018e448c45382e31ced0e5632983cf072a0f7c75343958ca60e142d480210b42006418481eb06ea0e547468e7d0656393a1cac931079e1bc4099892887033f4c43d801f079e1bc40998872867f3a7c73383891cfd06d60da8a28846704d44bd40018466000419f811b06fe0e1401085a906520c240c6815d063e0c8c20486dd08210cfe119837f070a00842d4800106520c2429f8ab10a2604d4373887707d61b7a119c233028a21ba000c233028a21bc119800110ce1b043928380800308cc433837f0b42006409c83070d823fa40f3834106220002119cfd3028a007c0cc82330a1a251a119c955082e471c4a88569046641ac19f907f11610cfe29f81a5220a2492119c955095e477c4a8415f846624a20a2cfd302be05144508395067e087c3b6439582be05141ca8fd311410e7e28d87e0867f057c45f81450e4622020afc39f083a105c1ea91c7117a3e9c3f8906b0026008400e80190e2e441419f815e883b05141cf888107ab0edc2de87ac873f051400f8417238e0e5444e86f1077216f489a87f120d6472c44643958ae60fb41c28307151d0e360a0897a8347130c1a2414587721bc40a2801f082e471c0d188bd1fa622fc7d387f120d6472c45441a3882e471c1dc86f1003e3f4c3b581a3109e1ff48e59105071a0bd449889650a7606921c6c417238e3f4c3b5801f064a12bc2bf43259fa624720d1c737003e105c8e383b90de2068c192838d12c23e9c3f8906b239624421c6c417238e007c7e9876b118a0ee437886c9082612bc2bf87f10fea41ac3dd871123961c3c7e1864b0ca2193435c838d10a61c5c0aa806b119621941b682ed0c2e2adc37f868482ab10dc2578154871b0ee43788417238e3f4c3b584af0afe1fc4835870f0d721c4432686511f8644143fa87bb086e1b2420988570e2e0e340aac15502ae116c2da835502150e3620b806b119e185c7588eba864b1ea47e9887b09ea240c1de891c846704bc84b910483471e3c39b87a9082e471c7e9876b07720e142d480210a76069418481a3126204bc1a589cf07f60ffc0ab85e302120e940fc86ab064a240c0e088de83470ee4378853b082e106438b85bd0c2a15fc23787f100ce41ac3878fc30d66055c1a3906e828b024c06d87f109ca05140d1876b04660bd62de857e84671aac1b2871714aa2adc48188df06aa2bd20d1c231034624b20a2c5370ade024c3b0884f031e051c3788233150605120eac41703a908ce35983b90e1d07568e3897c83473e9c498401f85ea15bc00f889b034622ec09681d512f240941c641d585ea15bc1c682f50e3214dc0d188bb0462425449541a385ea068c7e989788347007c44d81d5129a08cc495834b025e068c295817120e508ce17a81a30fa620bc00f889b03aa253420b801d00320504119897906b21ad429586d50d2e1da44ba81711ed2061c06b8109098225ac09f895e84671b0411941a385ea07544a6906b072a22ec0be893d0de20ee432d91050e1e25e449586b30a6e068a0bec6f702f90e5617a856f0c720e362e0893c8717107c6ea42f583aa253417a893d003e226c4bb838b12ea15a4550897920fe22ec37883b91f4e1fc4835910512563f0c3fa90570d560d941c6835511b61c5c55b438d82e2007c44d852520e10e2e0ea894d05ea24f44bb8417238e25e4550856b12d50bd60ea894d015b02b42e0401f871624ac00f88bb04620bd21c5c38b215625da00fc38b12ee14e42b7813501720e344958a851ed225ec19b801e871b0e2c4bb8539026a15bc1948aeb19d50e2e20b858f12ea15a486888bb20fe0bd6853893c843f02b4183417d8ae605f426641e98ade17020eac21f1136075449581e912f20d4c17a85c119a2325a10fc2f503d225e42d088170f2a0dcc45d89771fa224ac1ed86a70272087c7f842f583aa24ac49e82f512ee1c8400c904f0b0e1404199823111750cce3f584391ed10bd60ea892b127a07a44bc8fd1106a22ec2b48c8112e907561af81d4846715bc29b80b883d30dd40ead0b110e906ae58e8b20834b1b040d1c573028202e20ccc37f216106162ae85570a290556290845e820b11dc3f28530802305c408287290022066c09dc501209d004609d80110332041439481db21ba0e5209dc1050e52004482785011976076a082c10507ba00444ef4125825e0d4c8ce9099234504168688104821f1bc43f4906d23450416082801113ce1bc4833810900220f7c1d88c81021e298c5c88b8d0a4a1fa42b490c4821f262435d86f10a4a04bc02b89e9099215a41a987e91556455440c8847109212a42fa860520ae1f8426d844b083a278a082c72506ea0e7a028c4ab086e13242b6841f0f6a1f7427b87c10f6e1f2c0f4401180a242c41b884f50021040e1ba90b081e343cc85d405187be241c48282d2803f14e48548aec80230f741d880f105a6167400888551192242435d86f112262354640888b123210cc097834f0a3e007c2018375123e441440c8051109207d43c585e280a306b40d98ee1035a3bc41c491a6803f15b428f84c9069e04bc0d881ad0346007c194838d0d261f4c3ed810921121cdc197833302aa0bd40ea806b071607cc02884231dc503c61ee890b11aa223437886bb083605c41d889151902246c28f856d030e42c40848403218624748aa8757095a2444852891681cb) (q (ReplayFast.packedGroup 6 0x15ac422827b22d901a600081e9115d01460358870801701447e9800b00d22554028800b0e360004802894080d3002c00080ad1281002e028800b00d2021400f8001095a15ac23b8417018a470406187130762471c49f87c90182067a062c6531215021602881d1001601a400f81550d76042c04284ad0ad6087c292812f0af245543f8854b0fba10dc062421f810a05ac29084ad0ad615e43f887c70ff60304317888c82d72234286891082ab0214463890682170ec404284ad0ad646347ea888d018214942bc87f10f8e1fec062c1a312210216256856b0ca6030c04283b1231a030424c874a818712b42b584ed09e215e43fb900280d300040be893a80170744028801f0346169c1c68367003e000402881d10346169c1c6837f001601440e881a30b4e01a44ad89270ad61e32034c01f0346169c18091c30fe22cec483400b8346104c10f8525025a0e5400581ed0602194432683c5041215fc37c86d30fe21fcc3fa884d0eba1e143e087bb18c6031424984910a8e05ac35c891110a624540aa810b00d211642108562801704b429284130602194432683c5041215fc37c86d30fe21fcc3fa884d0eba1e143e087bb18c6031406184930922151c0b586b9073a236446b885102160554034800b084211621cec35502ae01ac488421f843e0e56180890c843f087c180888c87031fec063890a86ff068c1ca837f0602242a1bfc5210e4a0bbc1c0856b108a1fc43e387fb018e0e74208837f11190e7639291b706d20f6c46586cd120d0e361c6839d0c7a0e021cec1a3072b0c04488438d834622dc31e88b48707470c53987f083a307440284381860224521b3c65311510cfe20f89108217042c2da85b109050cce1dd909283a307444394301818e194c1ec838306f9074600f800110d612b420b91c70e2e0744009801d09ce171c34b91690b162aa217ac00110d50b8e3f9905a8327231c675405192e600044a181e9130201440c98968857b00c42e04193803e12b4000894302fa230443f801f003a006449080dd018e130c70f405180a21f344bf405192e6107c20b8c9f0b8100060c98001003e014417182bd11460bd44c0852516b2036c3f8884512e50af63ca8981057a0c044998367216221fa180c795130205bc20b83c902620c042c7897e85c7064c00082e311810bd6028819300021ca4861887e857b12bc43f850d12d1078635a85230de232c20c9c1e103260af4028871f03920ccc17a88a08667430c43942f5857a078400f86b516b21d844278a19123907860c982bd00a2007c291816f0dd61c7c65583850b4a00740f0825b1112399c121888c83c328b437684f31131064e0288b1b082e163c15e8193215621ec0f08056857b014400f82e3057a1e5445f82f5061312b445b42f5882e163c45e8795117e15a428e86f10d6a45541e788a8857b0b8c17a888111520b8c35a852b00a20e1400f85a5003a168400c8a190ca60f3c06e8659109a0af484d835f116e10444228729117d0bd602882ef10b90b8e028871f003a42e42d2838504ba00842d48309067d06963908fcf0b0e140419941938462219a045c34d07fd014600f81a500a2064c0458841154212b42b4879d12dd022e0c98051034a0b8c04588a105ea105c8bf88df06b2311c167891c85eb0b8c028808b10f50b8e02890510a1a21ea045c4c101150516297909c8117105c0098419003214d40a284bf0115064e00081a50326260400f805105ea25fc7d387f120d61bc41dc91cb1241064e0008051098221fa0afc127082e1ac42744051834a01440c985f70e3a057c8ea885a82bf00040af887f10e615d40e4885c82bf000400f838d209e161c28084a91ed2030443f8529086e0b8c24b854908ee057a0c9c0510bee21c2028c1a50002007c028896912ca148c32d884d213621144ad405180a20e0400f8521108a1fc43e387fb018241ac2b58477095e06940008395032644144994193832617fc460419382de064c49043958a42224c4224381803e01440d28001095e14844b98c4d20390dd609384e880a301444b8412b876a29da028c001003e069443d85a10b3604ac30e88df13020144171c7cb1096196a028c9810bf612ac23b8437092e03040e488bf1ed23aec759868100a104ae17684ab08ee260421b83850b4a00740e488bf00a23da4060849704ba24743e787a9077a240c05d8cc880a3260429385010256050449886b700a21ffc4be408b811611aa0d2c86f05c6000400f838106ea06921c0c4ad12950dd62b5894a834b256435a86f10a46069217ac52f0ffd0b8e2fb8954834b45541e7890c828b105c20c8535097e119a008c5190d3500060008fd3028a007c378801112aa2254437852505c622c40d289250d760f2c4aa894b0346169c1ba41a592aa1bc40a081a50a76251c21b84af14763da41d880c1073a2432171c001028a004444a8fd305ea2552008c2e3072a004445490b9120d0c9643390b910b90046171839507020c944328525003e0f2c35d86f1002222dc25683758ad64552008c72500220dd41f8432585c60c920eac56d03a90e561c082e31fa6247417ac3d102de149488e80db0fe20bd21c0c2e300022232171c3810b42169432c801d003e3f4c00c839501ba0b8a15ec5a5003a09742d0801903d60fac7158f19057a3cda171c653072a16941c2801d04ba) (ReplayFast.packedGroup 6 0x1fc07b41ef8a4a26ba07ec6b70b2103ee58d845b05de1c7c24180fb008244847ee81ce81f703ec07e82ef1c7903ee07d844b01fa38ea07dc71f01f6120c64e849303de03f41318e3e81fb03ec225871f193a120c24981ef01fa098457940fd81f60bbc225871f193a120c24981ef1d9e16dc24b86430c6e02ac10280fd03f600a415d84a9098a130c25e9023082210341a383b109121154103843889133d241348f2088732cb45958a4516522c3423b856b025e12243df90890bc50aee177844b0e3e327407d8483092607bc07e81fb00523b3c10285b7092e190c34582bb040e30f421c42bb888e115c22a90231ea9081e02785df231103f638f8c9d08960bbc7678205092e190c07580df0822103434582bb0872394c2db82691c4e126407e844708a2408c7a4420585de07d410684390bfa07ee6dc82691b6107be177806103f607bc7af81f5041a3c3424e8dbe83df0bbc103820503de376c24e8f1a83f70bbc7818edf042607ec6d58ec7093b03ac02d90790d15120e0c6871f0c2642c2211c6f7074509961328f510a66382220ec41b084509961328f3304f6380a07dc71f05de107407d822f0822120c07c40fb81f642c224ccf2d04c23d2a07dc2ef08961c7c09080fa84a7094c24c826904ea394a24cce3d04c638ea129ce3f1cb209847354121959604841298f50824345ac1318ede81f71c7c64e82ef06e2018409080fb0a1511e620c841b093e000220ec44b05de1c7c338847901d610442418493083a125e27f84970932098c13e8ed089333b741388ec8892f13fc8bd82831875124e17784918e3e3f72241c22d086111e6338871f0d21118604f88030c661c1a225c45b0e3e28cc230844a88e7027c12d4471893e23c489684a088cf45740e7446188b618fc398845f84b202940c4445b8e3e1a5222cc81f089716bc383443988723c241308f0a887309d41348f06884710642098000884305fc87143458d56454a132c26504c6384a19fc33f0842108c132834488471084798827b1c01108613e827f04ce37ea20ec50b00c104860908e78882712f425043f18a7e103c35186110dc90f360018e8a878f000c73043518de2090c1e7835122910ade0bb83a0817302e44244113893e128432580c102261c5212bc3bf22cd02e682b80b90212054a0c0c259225a095c0c0856683d30adc0f483cd078e0f4c56643cd879a2b221f5c3d5147e0d541a48a7887bf1da47f1852c87ab0f545218a3f14990f561ea8b0b06a62c9a1eac34b147e2c4a1dec3c3078a2b121dbcdad1e26083476143af8abe062201ec03d01b10e762af8186872b0acc3d5438d89f219dc8a543818abe062a1bfcc7b029a30721b4c4f9189d069623f81a485bb178416e836782b619521a2c2631c210cfe19f83451bf209c47024345850e09cc78e433f9c0e3c941378f4e8673132c2b343378032007406a43098eba1fc2180c7ef20ae20da15ec3ff104e1c420d2c1a508a61ebc3e884b282d700040b584bd10c905ae180891d057a0c2415e8337121a106c000841909420c0448e8915096221940b580cf105a22a215ec301123a0cdc48680010ae224542b583391242148c2bc87f120d6196c15e4339922a105c8e38717068a246c19f8f96866f1c7c75b8001083610642508865019e22a4180891d0ae22454258891102d60d140968921204a0af2184c921068a24442588914846f12e411b430180021c7425d886485eb11546eb42bd8b82242a14cc1c118e508ce3b28000843f0f143b141e9856e20fa044c0890d5d07561db87ac83a3148c44141538a56054a0d2c5bb1495064e39283688037007400d417d8f3a1caa008c56b002105562b581d480d3106c0344145852a0ce2062c29b0c51029e0538c5a817304bc5e2400d801a335200dc01b19c901a63118000803f049c653400b808606e48c984608003000400f800b00d2032c62c886e80d31c7c65785c080170004034800b0172097c009801d017e466a05cca3300f902b637b8aa2803f0fb415e8001803e1c7c000801f80d2002c03e82f480030bd400080ad1282007c05c893909860a6449d40b98016000405689410a4601a400f84af0afe1fc43e38381127502b687082f480d3000406280ad128201a428090e880d3000406280ad12821c740348171000202b40628941001602e44488145126a0d6446286ed14760ec43f488490fde14ac35a86d50d2e06240cd8013003a161c38580e322d105160348001015a03144a08019034903160be8068817301a42b9800b0d9204d405c80c50a72064a062c0690172205c09a80ad0ae6002c364801f12aa1ad44638ceb123a14f4042865312ca212c3e5883b12e102e603480ad000225042d0800b0d9204d42b98539017216a4363858302e204d42b985390172007400c819d03360cdc06b80e720f502b603480ad018a2c6c11980c58016000400f80c502fa24e485c89230d6e38d4485410b8d6e04bc3ee40c582fa002c00080c502161e7449f410b8a4621e41d740c5818a21e4000893f1f4e1fd482b800b1122148c0a990b91245031634b8417028902b6034817d000224d400f800b0a4603142bd87f120d602b2062c56b127502b635a890b010b194c1e1871280d3002c0348001115e007c45f8309010a1c7c15e4085917e148c2e085c71aba137c6bc86370cf222dc4538d2108ee))) (q (q (ReplayFast.packedGroup 6 0x57403880df170e072455d432786de14fc09c811b0e9e1aac193822f099908d61ee823520cd18f631e8b8703922dea31ec63d15222d8a31eca5f1202240c3758231170e1c0c5aa45f786e60dec0658b8721a217dc55d46318c0a0d7a1f7c525025e0d2c20685e3220a0ffc0ab83ad07de0e521bec6311f660df231cc639085e2e0a31cc6391572039402b46398c722d4c1eb8a5d0462429c5b046398c722e14078863c8c8b138c7df463d96c218ee201907e8c73015c31ac0fb00f902260448b468b9729ac2e58f0504e23b4a2e5c26905063d120dbc1b7084516ee1008de88b6316c414182811bcd16c66ee82871c850b6e16d8b468a93152413a82831ce9152671e827d1c8515161438f608a672c648d585ba8a3f44548cc44458a8a468a112c2250b6110a6048838a80f301e483042e58a3e097203dc07b125d0a4e4c289c7133a1bac4dd40b981721fa2112ca2d0e3e1bd417282250c8e0a4c38544038ad615a415d43db8a9226c20e2c599038a14ca03cc11d085201e47e243a195aa23345ee42938632172a112c29307420f6c20182250b8e0c5422243a185261bdc0bb90fe852705dc37b8fbf09ce100c1d08293233518ce3e680568c5f268c0e489f0880f1494096873d20b5047e8a08b568077047c01d815c86bf0bfc1ed835f1fe2423c2038238807700ec01c83268c0306cc0d682388bfb06cc87945b18e3e32da090c12108c23cba299c6450b950fce1f98f6289f713ec30045318a6614c2250c4a10f3d14361a985fc869f0d541a7404d842601321d3c5b1055903c61b280f0843308641d340df81d6037c25080b701621432314c06105d6032a0dbc1b1036d0a661bc8298840f080410343f18e2e0fc2078c4db01e10ff61e283fc8c47000c752412b8de22d640b787590f2604aa10fc3c5043d13668ce84d90f0118765508abc84af12c412b45ef877217ba2fbc49b13b10ff61fe821f8f42087c06d906b0a8e1514821419f9ed217dc0cf43518d6a0f3c1a88547021d186e7d380568c27139402b42c98a320b22249c25f092518460a486cb0fc1180627c81670b5e3f8217dc51b05f5026e05f8b6b0136141c7b4436b84320daa1a7c147102a0d3c5dc45ff91de284a2f7c3d10bdd0e7e264839e8bfb1adc6a14533878a14ca2fccb091b3917de0a083e285f715b417d45ef879e2b0a2f0cd931cde115473945df8272303a2eec2cd1311176e40a83d48b9f000c6ce41e583ca2e8a2e0ca1d00d6266a29cc539130516b62d685c088cf18ac14885d108cd17067bc8dc508aa3dc2250c419083612820c0c62b0302207a2dec3170f3109de65e8d0704ee310a0c0c6f70301058e28381628b2316442f9426b9dce3cac1358e0a8b772c646f14285850a384a1b5c36b0c750a262cb85990512079a1b5c03b00b60e9c1b5808e84b3097c12c405d9e5a46c4706405980b20172012c04f00490dfe1bf8d2e8b5b16b47b984571b8516b622884531b8d16a601f9066876f3cac773826d1ed907ce1db81f303ea08046d141f39dda371c0f98f128a1b08ac7b442418a1a09021d3c03b074d007e00f80488b4f27044ca806b142d16768ea858101210b7630f82dc8b371cb419e459189fa1b8226bcd591a92135c63d458b84f23dfa1b3c2791d310cf615991ea809b115402640358bc20d9c01a428b85164512026c02b0b6a01348c382ac82b70e540ad833c8b07174414b87448afb42840c445798b9e408a2b1cb0515b1153e3b990088a97253c7c145498392288a29cc8dd133514d63158635204e0972299c3b9134914c64d383d113f514b6512841f1439147e31a90148a2b097c7df87090c66125a289c0031d3112ee74c84bb1c7d143601b8ca28a171adc09783bb065d0d3635b834d0dad0c4e1898422857f0bfc15f44ff8002033c20e42cf93ce0b3c4e244f78d6e0d3463e44f387860ee44ef433d8bc20cf2278c47910250d1638b834487d70fb41f541a580560692275c52b0bb508d65b78234840705dc10141af835e1d0a222c6f711a10c160a38444821714ac08542dd891e0b1c16e4179860a05e226fc47709bd10e620c841b0871050e0a181dd068113a600084bd08f10ae615c875c89bf12ac2fc4499877e126226dc717132d11f632980c308f9133636083650dcd12862508000849f12e451541f78aca07da11cc239064106de127824d0b5a008c36281b68397047c0e5831e81e31c5c3558a5505fe448407844c1859a2a9a25fc4370956204225dc2851bc50a661708298855f185415744b386aa3ed2256c6150a760aba24ec3c30ca602142a791ca85730ae4539406380c60d02206c34b08190afe0e082bf0473392c18f40638a2a17bc031420b84163e9a0d7c1af035a08e20efc1df047512661e18abe86930b441a4449393d20b344ed43b5940e0ed44f444899ffe39e21fbce331d26135c74e434986920fda056c0ad085d0a6630b8298822705bc37883d10225120e1e7810e88b73cbc225c731024110e62538000881b0efc29283fb0872230a15dc40d17d20aec02b44398a8a2212206c0fb00ad0aee15d8ae912de25b416942bb881a2f0c4b7896d0e060aea206c40d180e25bc4b683d71fa22a7c3ba8c08881b3f4c15dcc090936015a139c27305763bb41438df285770a0c1428e0e84e7386477f82811efd08167098f8504e63cca0fdc41d05da) (ReplayFast.packedGroup 6 0x447437d90ee80a300040d8914e80430e9453a8348803b459401d40198dde056a009c12f06a61362000c15f01be00040478013097201a2009c0130466037c0288019118222c445e88af144222fa00cc013046600644a889350132255200cc08f01be006443d808f046607544354019895201a2009c08f0466037c0098021003a00641128733044a004c00e80bf0119023e07d823301be00042d2801d09d2254c0b5825d011e040c32e866b09821e4401d410387ce1a547338ea90076090c03040df89fe08cc0c78051000221fc02b886b01be4394426909b1f4e254c43d40df87720f2c192886e81970f0c3f4408f80a2256449a89550806120a046c0010836106406f4051800208dc065808f011a01440b5841d018213fc08189551162252c1ec815509623e84304410382060142065c08d00a2032c450819912a9032e047808d000201440b584ff097a15c420b80cb060e163c0cc83e9124a252c16284b11f160f4c45840cb80a2023407d8894811f023402881a301f6251a046c05109d2192c27f81a3082e02344b288b5036a16e444b858f12c1023604683ed00a205ac1e1808f022213a432584ff019504461f6808d000201440b583c3011e1484274864b09fe15c40aa84b1070615dc44086bb060e22b2065c417113222dc2c785b90575023e000805102d613a432584ff097a15c420b8021003a168400c88a1117e0c1c2c7808f1262032c0f583e912fa25c409887150992107c28d884d1e2e3e2c3ef81d3089a091c6e7408d80a205ac20e80c109d2192c27f85290786023445f86090ec2213c388808f8de208cc4a0408d80a205ac1e184e90c9613fc0da88b702aa15ec3f8906b0e221bc411988ae80a3139404780130032083c0468111082e21c44398057083e1c5c6ea805109b62182107c001082e12b20dac525078a1be4104884d0e22192c23c843909520304184857e823f0e9408cca5500750446047885a81fb11446e840e585063b7a06fc069066e129c32f866d01a9023e047874681ab0cfc150803a81971aec498408f8a7e00042b88307082e004c20d8419003a168400c837b02362bac06a8069055e1b6425380bf0cca0a648e9808f0ef1022615181b5007501860308ac1078a2e4a030c3d907862b3201ec5d3031900ee01d8c0d0c7100ee030803b118e00f406580df0112054c07289ca811300ec04480e5130d00ee01d80df007a032c0448a3502a62acc03090d92336042441e86970c890226853806181fa018401d803d0196037c2b4861d01ca03f4030808881fb00ec01e80cb01be2ad447588e901fa294c0a98b4907ba273207ec03b21a22ad2030c03b01be14642b4857b0fe241ac088910500c22bac1938ab280c3044401e80cb0772037c28c85690af61fc483586f10e22192c03084e910c5018606f85190ad215ec3f8906b220a1ff43d487f30c0a00f406584db00c203f408c8fb5068e0d54300898707ba294207ec0df0a3215a42bd87f120d6441401d80fd1565046606f85190ad215ec3f8906b007a032c1dc86f11f861fd482b8171149e0d54838411181be14642b4857b0fe241ac3e3803b007a032c55a81710222294c0a98b490282066c59c80c1093a2d7c06789cc822300ec5758ab4807700f406580df0a3215a42dc907f0c9615ec8a087f10eba030421c803b02222d244748702822300ec06f90d9021220f434b871709cd00ee06f85190ad215ec3f9860500761a5c39a810921b2037c2b4803d20fe2d9403e89cc8077037c28c8569007a032c2bd87f120d6450483f83c502222d245b2882d00fa1fa452986ed0e8e00c485b836309f200ec5b5411181be15a428c803d01964504088811914a220b408f41198c8a466a088c03d0196037c28c85690af61fc43ae80c10b72192c86c86f71f7e139c08c8111044219d4278803d0196037c28c85690af61fc43ae85b9041e126c16d41938fb2121c7df41538a3215a42bd87fd0f521fd482b87f120d642241df86bb07de1c4a07ec0df007a032c2b4907f0a3215ec3f8906b0cb62af445288a70e05022601e80cb01be14642b4857b0fe241ac32d89da807b037c28c856901fa00f40a98089085e2d6c1af85c90c0a0b8c52b4089807a31dc0a980df0ad2064c0449129220200f2044c35d02a6037c2c483d901110d762668152832700f4360853b06b9054e01e90b901f6267a01ec19301be14642b49141084a0dcc3fa9057032600f40bb913321b22af4084906302a628d2212c03d046b08cc11a43739f4e037a0c9c0fb139500f607d803c82271bc435d8112807b27340c9803c832f40fc098816f032e12343ef4113826205bc3e281128327082c06f403d81be2d247d386f101fa2d3426987f120d62cdc8a483cf23961ad43888b5116ae192c25a87250a7618541578683007a413207ec0fb01be14642b480fd0326267c82d83d720fe1fcc4e586311399064e1b9898681fb0dcc4c3819302e2420c1f689cb01fa17ec0308629092103f606f8353088e15a421280fc8327111c1b980fb0bee1c940c98091130e44346cf45f781f6276a266c0df0a3215a4530905b20fe1fcc08f863116c90dce07d844718ea0dcc3a384cd03fb0bac0fe44cd806e291a217d07f01bf10bc06f43dd979a3e940a083ab0d31037e06f89d91202240c169863d1575037e4ec89011206046c0c685f716f6)) (q (ReplayFast.packedGroup 6 0xb641ff82bd0f461e94034848f0f82415c0848335031628544fe80ab15f2171a16cc71d218616041e28aff054a024c16882d900d6367a16cca1d083227f2152c355025a1d6c06d90570f420cd41ff8a1d05a204620edc71d218602b4152871d218602b429b82d90e3a430c2c081db138204b41e2835505a20ffc3d29057066a285a16cc8b9029d0a9651589ad15fe27020edc71d218602b429b9095135a27cc20c8231140106763aa82a4827f1c74056d1a500ae414405690670fd600fc82785011ed211c40ed8a1502e206741d88517021204441ef870b0dda1a5c66d87e8815b076c83387eb007e413c2808f6908e2145c8ea813b029204fc4c98359022202b438589ff0d2e0b6209fd04f0a023da40609067021204fc3e987c720d6137c0ed90670fd600fc82785011ed211c48ac813b029202b432d8a0083b741448ac8fd3234a413c2808f690182015c8338109143a289425f8a2a82770894394813b03b505263f580ab1fa641445058a131412149c38e858512a646944c78a0d0292015a1ead0ed00ad0d3e2ed83eb069e0f52133cc8904ce098c1388d1684cf341c1338d52869f0d3c549449d80ca008a24bc497196a331c13e8cbc892f125c13a82831a2d125e6a982791a0d10c61f881670a0610c2248c0bd03860a92220c4411eb5048e0918115004510962488497084a368224bc27904fa368a248cdbd1b5209d46e4444185063b62212c2831b710be608a812300a10bde220860b1f39092e212829080131ddc3c182f705f200242c9824a872b013c2f8839482c713e40b142b185fe0ac2246c3bd01e90db620e80f483bf0db40ef43cf93f60f3c4f0448b943e12bc50a43918e2e180a089c6bb0262211c0898848856f1bdc15b427784ee0e447a982631e690e4613e839084ef3db479582671e8d05e627c84cf04ed04f60bc813d07c5121e33986770dc512162da8455040d120e82384b688f3049c35885cd16cd10d68c583ab07c5044e3f0843502250d7e35a85230a9900ee67b803a84bf097c1af424984be092205fc25f017d026e12f809a88e7097c8c041b7836e00ea0e2c1c500750896112803a88e3097c7fc412184be0482230c25f09f50a2612f828883c7097c0f1418184be0602111c25f0445117e12f845e83ef07dc01d430f861e00ea0e5c1cb00750afe15f803a82b3097c0ac445984be118221cc25f08b110c612f847087830f0401d442f84be1632212c25f1995107612f87f88837097c3a241db84be076a20cc9c300750e6612f839885ab0b5401d441784be16ba202c8e300750fc612f912c8407097c10143ef84be25221c9c39300750f7e551803a87bb097c40f43d384be2c0a1e6cc39007502ce059803a83e3097c0f8422f84be08ba1e3c25f08610ef612f88f08147097c05143a9a2fa00ea1c3c25f0edd0e0e12f8ff486f7097c402437384be3c3a121c24300750a6e14d803a852f0a5c01d41c3838600ea14ac295007502f605e803a85230a4401d425184a200ea05ac0b5007507060e0803a839f097c0e742f184be0bc212ac25f04a90b9e173803a85c30b8401d425b84be096a152c2a500750d26324803a839b073401d429d853a00ea0b3c25f02cd0b7e16f803a849b093401d4309861200ea1a1c6a9238e46d41ef41498d6a052217dc1b3035a046c1bd831e829312ac20f856d09920bec24287bf0f8643543eb8149027d034e069906685c7171435582990e090a3675083bf210904761798109013901c63a3837b00e1022e1b787e300e2466a03cc3bb011500f63af858f023a01e401e4277851a0b8c3734261991209dc1318261197909de68382691969092601f8b6a842b089401d82490502000c13d8cb501560852124c225007602ac0018277042b45dc3aa8249030107fe6f0827d1bcd000e1128003063a0d22001c225000617440e780450691012e2e089c680070dcc112870b0efa0e0c1d484310b2e16641de84051f7e089401d8473079a0f1c28980030c463ae45838387163e08540ff85cf1c9a012c1a1864e877b08941c183a90b3200ec7df847315590e461388f1e86bb0e441ae8f5c8723098c13e8f408707444c0c44373844a0d7e18b834886bb09c479140bf81d628f405f406389fa14442878062869306340c380c507521754889433f9ef63bac13c8f4a866f152474c8e3f04f239aa000c00107b90c9e0008a80864b00045464079800201e2184c0010a3d06de00081b681a30004068430780020fc2171c00120710b6e000910a80ff000403f4071800201c2169c0010ee90b1600082d2855f000483a41af800206ba151c00107210a860008bda81a7000406940b3800202ca14fc0010ea50a36000828c834300040d040c98002032214cc0012229053e000814e850b0004351425d8002414a123c0011f89090e0008640804700040114233818a2ab2115c22b1dda162c7a6422b845609d41418f5c84573bfc13e8eda841f09c479041d5844a06ac01d41d3800208ac51d41b5877a158a0d1c295042e0ea20ccc225033200ea0afc15f1de237dc1438f0482bf057c1428f8482bf0a0c0af41999d3e05ae72282691ccd057e1408e1a82b716c425d4155844a1632088c6470075040e8ba803a81f713d401d40df836206b42459177007502ee14f84970075023e61a803a811b02ec01d40698f4a415c3d0906b01b6) (ReplayFast.packedGroup 6 0x263c12f800d0166263c3f58385085e02fe0ea830d03fa000a059c00d01470ee41d280b300ae15a428c80a2816702cc272899a816700341d2835113110036059811913361ad4112898f13120f0c42c80691332148c26e817f0a82261408882e109220d840e083ab02060ea404f815700461a5c82a800c816708944c78989015204441e1898b0232266c29184dd02fe150403c8543130a0b2c34b8fbf0e121bd40e082a480f30f0c26e8078815301a44cc409b8ae61bdc04d830e814717744eb409784be171a009c3590a460eec0094065826a04dc0bd825d20cd011602280a30739011602282970cee356c03282ef05da119c1404065808a132c06282ed00ad01161ce8045052e02942828229042e06b426785030cc217cc16d4045808a0c441ce404581460e0404b8295008206b42af855d09a2140c28383a3008a1f5404f85990046106c03280e108e1025e04b80a3863a15743844097814632240a28097099600243a480b302c602fc6b88d3b18fe34b46bd8c2508aa0534054838914f902fe14a8271015102ce204832281470a5402081ad0faa027c16180a30b32106c08240a9828a025c26580090e9214142838d2f09ae35246938d4f0baa32cc20481a30d5a30741bf834119ae11541958a70812f157c18b8186808b157c2ae828b074500262658049017e02cc1ce8311063a0c5c22381ad0aba133c263870904860a4414d85d9191206a40228d2f1a0634dc6a08d23187e10542df868f0712025c01783ad0f361e5c3c387af0bca3fbc3bb800905fa109c34e86270c4a091407f810109aa1adc2aa82a9054e1cba022c55d073a0c44059831d0e1206b4267824303820c5c02285050a0e0d0411280a90c1a089a054c2250a0a13e43738226808b15741ce80b3063a1c24148829b035a133c12180450a0613e42f3846f08d202a408d8218844f046c1a740bf81660a541d740b3875e0e7402281ad0a0613e419780bf04ce0cb404f80b301c603ac082846f04360f1a05fc39d008a140c27c814508de11a4113811b017d0cbe1ce850309f2029419782290b0611ba197c50309f20cbc237846901d60cb4050432f873a186405240b3835a134428184f908d611a411780b285df132c02b40e7816a008a059c075016502a62af855b09a201d407380a900450a06644826f18ad09a61978ecd050209a212fc22504be18ac177845e84bf1c7c177818d04be0c742be425f85de097a197c26b04de09a61358dfd04d237c2186c37100050bde23681b9001610fc0d042ef8e3e066639881990bda0312175c01b02b1097e2998224849f19dc0ad4215831a306c60b41bb839e05be02280410319058677d82831f350416283850309a21272056c30d076d029e70b826f1e7d02962e88045039d01ae112872900d6102c20882ef209e161c33c80a503aa0af41cb8460814b1ca4035841105d6413c11285870cfe19e40528cb3103502968cd818d02be118418e83f306860a1c1378c2e80d71ca42c384a9025205843ca90e106e216744e4813b044a015c05380a50c6e19e4338806b1352334410a89fd02de0412035c8210bf6093c02b806b0b4e264c0568477086e15b40dd424f9b8e36ec13a825f1b4d029639480a50e15029e2ba89bf03922672052c729044a0c648708587014a029c33c80a0820b13244fe8a17142a1bc42b68104814f199c86e40a5a1d2254c394832f014e0bdc12786ff014a0da21a1ce03066b09c470d432f8e5208942b784390b8e0e340c0425587e2105c8138254849f18ac127430d861a09c41348ef2861b3b341418f34806f00dc01f815c860f3d442a28e08832f0f2435d910518be065c42642f7844a171c22c819c81230dbc04841318e0a04c43854013825e0ffc27b87a10f4a1e9c84487ef20ae426c19786d70b66004a171c3bf07fe1e843d3906b213645cc83442d98d2e0c3a048c53f0e2e0c1c20785990b46024215fccaf04910af60c38189007e0f4a0bcc5fd02f10aae35f859080c714240314021876600820e2c2e103890a968de80ba83bf183c0ef402b80561212069c0d30fd5093e12c8224846f45dc14e41db8af21e740dc418b8d561c5c38583450bfa0b8a0b4c361057d055e28a8404818f031c329837c829f195c17b41318de60b6a056c0571326107c4c8409185b60a6438340698e3a01a42c090c3015a15d404889a9142a072426d8a1c81231c74861809106b6015a048c14f0e3a01a40488581218605a4098841f0a5a0c34375869709ce27fa098c71d218601a4048814f099216042698ced02d204c41e280ad0ade15d47bb8f8f02ae0d64155862e82af35d41f689f906c23d9c1fa8f5905c20f9c1cc86f702ee0842098c12d0a521c741a58afd02621fbc82b843702ae1124227844d069a093c7cb41698e3a16042698ced029e01a404890c3015a0fb42ba89ab1366107c1ac8f6706c218bc1df83e91f1d053e26d806882631aec3f08afc8123160486180ad23aa15d429c8991130608dc29b8391068626544c58057086e1aec098839f15f901a638e90c3015a47542ba80690a7221640a740698e3a01a48ea85812186024405689ab13522674035912106b610ac1c5805680d3254c0ed871d23aa160486180910aea01a44df885f0392271c0a7c537029d01a609683c50e3a1604861835515fe0a943048093223a05a42a385510aa6)))) (q (q (ReplayFast.packedGroup 6 0x15ac54a8001154215ac32d884d207e1bc41dc809314de0e9407d808d0fd62b7a07dc001154215ac50a40cf802624dc16289fc8193004c54880c88027000436480cf002603ec868800281f7278c073c3c301cd033e00980cf135103c618e8336819f0324000800702ee1bdc8cd80cf0d2e337c7df40cfa1b204244168177107a418c3e68a988027001c00080c90026033c25e85710d6a05dc03e88b30dee2b7c2b590a71472468c3fa87ef0e1a1a5c1878fbf0c8618fc151847b08620842073c6b506b205fc26e83ff0e1a0b3416c40cf819e12f42ca8511179a104c25085610441004e00080c90116039c35a88c701e22e945dd90d101f60b340098a9481e311f448782c481cf0004003808b00fa2b7c23e8ac4819300044b3817701922b9c0738a1d02da300c7d385b90fe2192c3ae80c101e2022c3298ba881e312f441284a308860c6c0c340e795ce28741e28001153a082407383d717820d545978ba9018e022c1a386f9109a318c35982ff02860eac388864b0a4a259c15784bd17f20ddc2b58c6118061fc43f9875d0c0a030411c81c709e1039e000814d17f231843f882b9175103264b3801d858a2872000c00117aa03c400e8ae480770efc1a5812f0519007650d896305890006003896314360074572838500020f8c064401d800e286c5f2801d0936301200ec00717ca039c54d812b1436051c00e8a9b143604240788bd501261d84427865b180a1d6c82b812d078a258c578823109da2efc1b282e902a20d540338b2d03fa0e4c0e082df024600ec0ef8251026606ba0fec0f117aa04ae0958ba681cf01c450d40bd817a039a078cbf703922a44602408b942e022c5fe895d1fa62fd45ff81c9058a2b82045c95d01162b841628a168117022c0fe8bd28117001c5f0808b152e20b41eb8bff01e22ef2045ca1702ee0e3c201877122822ef431a808b17fd07f63468bf483f30d2c17141f58cde19c40bd41d59e9636e42298f488337370c2408d8c82f73ddc6e684531ef905567d280b1024505361e2814c826f04dc588907f0ad62c3a0a6c21f07fd04de0038069161503960588166812f067406a80f9045e04da02ec05d0d02035200ac52f0029001e003871f012d02fe22d80bf01ca0d9c77840e581ca333205fcf5101ca3d82053c19b0fb1001e12f8007017d0116022814d1b790116138827d1b61001e0aa8007044a1c7c0534007844a1c7c003817b02be011412a41a98ab2063a072c27d01c905ee0bd82048253139c0bb831280d70ec41cd81e8809706a4394872700d616043ca81290bda10b45128a1d00ae012c21441a980d2026a0d1c173004506861c380ba815f07e41ca4005856602bc16b80050b361dfa0cdc31d03361c047974095812a0984124419b8e020c742254199959e2f5c4168a7c822f1c5c0c586ab0b7903fe07f89be802b068408b801511e501c617d8070832f056c7df842f0355063e2af817704a905ee0bd8f45050e380a0bdc26f0669058e07482f082670d941428303064104161ee8104814f04cc183405d80ba029c14382711bfd055e4fa8d9881932f3406440fd81fa36647c584551f2103f607e8dcf08ae3e3207ec45301f905361318db6829305240a6827b04de394a0a6caf71cd505264f28de0828330cc646827b193104fe09f8e991cea09ec6f3413f827e0a1c0ff413f9cd609fc6f1413b8e620cda09bc48d0d0d04d61f38ca4826704cc13f827b1f0904ce70d827d1c2501367498e9b1b2a3a5c735804d1c39044e14e853503390416134826a820306b40d880ba81470cfc220827d04ea3bf204dc09b00ae139404d805710da00f405140d385b61c2204dc09b01a6040450885190ad2041409989fa820b0d8c018810114223e9c3f986050a3215a417f823902360bfc1b188ed184e05741b58cc282033f4c2ba810081a7028c30981050145031e1ec80c68147034c0b880a307a9034e0698a128147284c051809a820328440a485fe8147034c05188c70201034e00189a70d92028c50884ef0b11026e089810513da04d44d38171030e04243f5803f1426000c1a980a3142215a455586970136034a09ac003031e0f5c2ff4113820a284c28e89ed09a6132485389fb21a2269c2ff84030de20f2c35d9155095244140cb8113141904ce1c28a1120fe2bbc4d3810113d904167e98a110ad22a44069ca1113f621b483f89a701a60f8c080c43513f605c4508886d02820f3c4f0819b0de204040688a0d0266282a080c5a9186d03fe4de84b1138902ce2cc825a81531c1c385831d19663082051c13f0aea01a42ff406d9f0a3e0c7bb8f1500da3732050c20d03ea36ba007c00f039d01e67628eff040236a2012c455101e1cfc012400d80060d541a589b8800702844c780791306003438f8097131a0f44001830d024210044c484391e71000e38f809703fa000c21c91ad03320752050c0a9001a0284051898c814300340bb80b301fe43640848101020a1a5c7df8677057a0282082c83d0c65040686c919b0dee32b415f40ff80f214e2059c07913060fe44db87cd1332015c8cd85690a32138c8a0898a80f32624059898d00f20adc11a898f0ae600341e182cd04060fc42818d6d1a1619ac340849f1ace194c4ca40798166263411a898f015200341f0898b13120b3403c8a91133502ce0598999015204ec4c740b38166) (q (ReplayFast.packedGroup 6 0x3437b84030042004c08e812480430034463809b01ce277200ec8c700ae1ad436a882f10724224835909b205e3e9c4fb83bf141e273c42184f70a1a04340574013825e1adc1ac852b00ae100c2648fa70e9a04943f887f5004e422408587ef003a0cc402a834d034e08042f840118962004420f869703250036009805b09b60032009c00d0136008429180630026000c41689a502e2021402b879d08f2046c00089ff0dda27ac2b58256810b018c010809b001a004c0018359016a21a429186b502a63e9c4f587f10fea188483587ef09e6277c38780850daa1bb45008697029e034a009c869002502d60318869001a02d40098002816b026c010809900ae3e9c3fe87a900c60d642798aa513bd0266093879d0d620dd40c6857918e2065a031c02101361bc41dc90e5109a426c03183a514de000c878861a80c7044400681c101360ee4872884d213600847d388411542015c254856b024e1e744da8b67031a0b8408184fd0916158405a8ee5093d0086025809b140a1bc41dc8021000629bc1d28111001a012c502809b07721bc4010800314de0e940e086b518aa26c40b88a2f0596439442487ef0e1a1a5c0188709033a02ec2ae80b505c9008602590d107b50036010806300ae289c001800d00b6012c04d8099140a26ec3ce800108ba15ac4ff409986b214ac37883b921ca2064424809910821e74000830101fd02664e285fb0f3a0002031c00d00b60084025809b21a2000c03183b921ca28bc426909b1f4e0b3a031c09b00424344001804b140a26ec7d387fd0f5212cc4ef4021801a016c025809b02e600844d28a051376087c57f852306ae000c21090f50d2e0b440fb9062804305cc006805b00964394426909b0042015c7d383da804305cc006805b21ca213c3d486b5013643c4001829318aa12cc4d0400d809604dc00684e500ae008403189a522862812031c231041626c2010c04b134627ac04c89f6801b04dc025809b001a27dc50289c500420462006c1370136434400684e500ae2b1c7d387fd0f520ffc1658062827303ec754413786ca062a08dc36102f9041e264852508aa113c22b84830c22052a068c4531d29019618c831718421c2202dc04b00b60344503405b80b6000c08d817f02ee041c032813906c60ac417f81cb039a18840db4065830a01944d98a3113f2450428c863280b701944d98a310a4a016c4fc81852281016e0328a310a4a26cc0bf813701a2281c3e6818513d2015c10f905b09661fcc02d89c681a301944d9817f146204443b3863a80cb05fc518887d026e05c403281470a4a064450383b90de206141e0857b15de1fc43fe89f920d61ea41d586210e2227a43258653096628ac4e380d105c207140e08361029e13c457d83a9048219ec1844191946204dc032817f0f9a231c02b815313f101960018a25146221f409b8065145611f44f44185832a28c20bfc137092604dc0bf83b5146204dc0c880030a4a06144eb81958ad628920bfc19100060614518813707fa10340bf89b283230614518813707fa43444d94185826e0e945038185214e000a0c2ca31026e0e9450387cd00ae14640bb81f913f20bfc15e842282ff231c4fc41638d0e0ef406a4007800e058a035c00700d505ce00385308137001c04d413d800e04f20b6c0070bdd0186003806082d7001c0cf4169800e0792018c00700610576003895682ab001c1784151800e2b6a0a6c00717d9050e0038bea826f001c5094135800e2fba096c007173904ae0038a8a8243001c5e7411f800e2f22087c00714f503ee00383e681b7001c5cd40cf800e2e7a064c0071741031e0038a668143001c56e4093800e2b32048c0071585022e00383e88103001c5f9407da186012a03cc007042101de13981f300ee0a0c050407783e609cc03c82870b76362a02cc66f08b5010e17681010aae157402180770d0e0a6431685eb0bd2061414f82590dee016203bc1010c160a62038c46d0001016600381e907ca09da01bc54b0cea16b200ec3590a15004e04088d320c601dc1234001806e004c0348000802700dc2ba80130116259c00e808b0aea01f40388058811701c438b8e9f09b604648908439037605aa03ec0370aea004c038807d14fa2a7438b811f1d3d01f601b8575002601c4868807d078a022c5eb8967013200f4601408b800e1c5c17d8091113d01f686880370aea004c45982d315cd01c601b80690191018e38b811909b61dec09080c5022d016e302816880b3051c01b800100260664573907f0ad62fe201bc007006e001c504800715b206d40038b9900b60164000894500e213945448be3059204b42b4807d178e15ec8a082090fe21fcc5d880c701b60644302836505fe0eac04581950c9608e425e80c109e2128c25281c70ab6018a03ec00700b2000402d84e501322f8a02dc00700fa2f9a02ccfd3000e2f7c02c8ad908ea2a241828be680b3001c01bca09000e419c3f5894502a9004e00080930026126c86888b302da2b8c2b48aa1214e2b3a009c0cf012600040098037159e0ee4087856921e22b8a01bc0930026033c0008007078a05fc7e885230062046c3a390630abe05cc0ba80fb03b200dc0ae8b6922d2008c88980770d2e438c1ab805900b62c5c09a813681f70d8c4f740cfa1a2024e04986c90002033c0098198819f033c049c0011542) (ReplayFast.packedGroup 6 0x38402b8007001a06c440e828b0b320052006c0090cee0b9c176866b0cfa1a040708057000e0e0c0d54007800e02ac2368001006600bc147802b001900ce003846d000202ac01a828f001a280c1388032806b11b4000816100660a0c0ab403385ea3e52017c02f08ae11446d282831ba500be01782831df23c046d381a51c4900be6ec84531f3100ae22b84511ba609c46d94015816e05dc8118433002a061a004c01100121bdc0bb80790012171c17582e68013004417382ed01f610e40138009015202b2004c011004e0b9c07d82ed0ce619e4321802b020a001c1ad8c7903720022015c383044600a607e8070804f05b4030401180221faa012c3c307720ec424c911f158100762b484e080170704031400981fa0002002c009004e00940028145003a03b40058154804f009c0048025000a00bc00e80ed02aa00cc10e828b085e167c1e981e3007e07ac17f831e804f00240128005005e0074076802b00120094002801d01da05540f68029004e01b2019c0291c7e002474c826d1e661a0474c826d00120014799867d00390096019803b1bc6009458c4033804a056a014c00500520022012c00500120094014c6790ce60072012c005005e0074004866d0d023a640148d95016602bc7bb8f831c263c547c38025074d00be04c8008805300243ea8513001200140f886790039002e10b80a4800b000c005800905da0e0c00280571ab635742e5809f02cd001600482ed0706002c044815f0cfa00bc0148077000900be00482ed0706002c04483f1037e063c60d833880530dec1448432801700a40058cd28053002c023818c8017002401486790ce6002a014c579001210fc21e846508c619dc01481e705da000a004c02f0012076c0018009005e00dc00084c3006a016400e40098006016c017803300121a24343861900ad002601781a10066016c080802f0082002401a80490706175c21d852f0c3200c4343807b01620c9412381650086159a01ac01d22fe0f1a019c05b000200cc800803502f500ce000802f084a028c0268457006608aa02dc02f00b6125c0de80e50175016e2619001006a3a7a026c4251d32016c0ea4035800200bc02b8e99006a13144a9801d03aa198c13c804d01a23ba4027c01301ed01360f68e991b46086c009809a806b0004017805703da3a64026867b0cc6075413c8d9501a23dc47ba8ee90c3e086c78882b3006a12ac2578baa809b00bc00e80e30cd20132017c13f005e052201dc62b08bd00be01780030076013c2618001017e400401b404f81e60ef4345403b805e000c33a80b4805f000c20e867101e500ae34081e30cf219b42a58f151f0e172c00082c7013e12d406b8e28804f027400280030d02130c02b823d200200046ca8e9708aa3a4a002c09d0cea3a643348681033a034c00184c320020004013803b005636e46c68dc3033600bc002402b809e03547a6802b1e910356159854f0679034e04e86750d0204fa05ac0f3083a058a04ec09d000603e402b823f047a007c00e409d813a000a014c02900023e0c6e684571ef902ce7c18dcd04023c52014c447003a000c17382ed07063e0c7788dcd00523c52052c0a5000502be22390010a95029604c82e705da029434080ed0cf2130c0af80010706152a052c2ed05ce026400e8383013a3e0c6e68f151efa3bc422b80298b6e00a4103409d85da0b9c00e838300ae093a04dcdad1b96371416e8d8e813319f474f408581ea000a03ac0f90005018e0c681890aca018c03a831d02221c2203ac18900c615942ac855f2336044a037c0ef0005018e0bb8175031a11cc0b780a5039e02cc06a405780c60234042809500de06c409d80eb1d2a023405880b7018a073c1c18e990baa3a4c02b837508fe000415d807502460fda04ac23304a50216031808d010a094c0628512810b018c0378095051e021204ac1b10cea007417b8578810b0cdc046406f811a0f1c337833680c702c40468c9b193219dc0b3851280b7028c13c84531dd1015e74a8e9308a23a5a01bc1f5006d01560d48186809709f42fc403b9b963dd422a8f80804f36b478884551e2500867a4820f1ead004e00880b1011a037402f80130042060c01d82b5085e009a01dc373004f09dc1888317067601aa010d0d9085e2ab200ec46d0b5a0002009c01101f63efc18e90d8802302c405b8fa50026074c0088326802705c40d881ad03660234211801304a500662618000802703840b5401182e2048c09e400d801a05541c18de501da03a423680010022004c2298eac802700340aa8de501da3aca008c00d02aa37940748d9a801b0a546f2400380960044006830f0d56016c00687cd00ae05dc8318697030e0424001883d07b500460068177057a00440068177030e0c542114011801a05dc0c3919b007e1bdc2738fbf0cee0f4c04a83110845000e001801301361ad400688c7000200444fb83bf025e1f3402b84c906b214ac00e869721c6210c27b882f211241ac86a85e320d20064507401d801a231c4fb8fbf00420c3a008c00d0f9a015c26483590a5615a47d387f10fe61fd43e087ef20ae1b5c275810703de042400889f08027000c009869701360d64223852b001a1e7400e40138006026c295800d1f7e044404c88c7002627dc010c00d0dee279c166833300761e94179905700de0272009c09b088e))) (q (q (ReplayFast.packedGroup 5 0x9e2e1802c8013075c01c8008802709340094025847a018a010c02f00e9007638e807c8003000403a4017a336004e01d801300620de400286ab132e00dc17081c1046e067431580170dfa05e40894013804200fc00e81210026004404980270b11008600e81210aea0044021401d803a01a401f401d802600140088037004220b40128013000a004401b8021105a0d6429284dd06be01040e883fb0d2e16cc1d680290f36061c7e5880b02122b4c00e8fa70ad22b4420f87f103de41ac10982ad141d00860098ad7043e2e5c2598b1f05c2070401040438126072408f4013802629fc022803f001a2a1c2918cb9001a2a1c00d810f0fe21fd483587ef00861a5c38486ed01962992021c10f008a010c53683ab001a2a1c35a803f0a46006c002888f21c61b441a383570bea29040e082e1047606740ee80bc808b01a40874043802601140068042808b00fc0088329146e0014003800d003600dc0108ad71712019416084450171010e01f805307ae2a1a015c1c103be0eac1bc86170476077405e8237033a18ac015824280831ad463e83ff0d2e1e8483587e90dda006c384403f802200341d0403b800a00dc00380628033001401b40038032000a000c001000500de0468002806b12f40014033898a000a017c073000500460088002805716ac099401d8a320072014c00503ed008600283a8803f0014047401b800a044200bc005069100060438000802b020c0014013800a0b54001400981e6000a002c003000e001455680550012001404f83730e12001c0784005800a001c1758252800b006c0ac8009035a0a8400b8011000a04a40094009800e04fc0038031029205040c04007800e000a002c0b100220024002807f00ad004e0138138801b1aac38b870b0222003400983ef002a04c422d860702aa1984243821d0555004e00687170e16044400984db02a9004e38b870b0222045c05f400d8e2e1c2c3218111000e02fc00a826509b6004c006401589b60312009c0a709cd003e29e8000801b092c00782908013001c0048013003e025c00a828f001a015200fc73106d9005600383368027001c33a83370cf619d42618007027e400400080eb0bc2400402580008013001c00484a9098619d433d805d000202ec1ae80eb2002011422a802104c609f479e4009800e094c0048007012a06b4004801300e60a82009c00701ee004c11683610616007c035808b0051004e0d682a1000e017c066823f0cde004a006c1ad0162001c18b8115024601fc0fd805f019a08fc337804e80130524003c009001a001c33b8214801b0b9c003824f0011001e00486810cfa19ac33b82e705da) (ReplayFast.packedGroup 3 0x1401b800700150006003801b002200040488005006e018c0c68109001a031c001803312a606240108009048d000e06d8007019215ac63084070fe2019c3e3807500de00d400180c109be04b2006c0db007a11d400a85df019e03243ab800e800300140008007003600dc031801d028600ac008815107b205342c48747025500060068007000600640008062801b0074008800d0d92006400f856b0962078400b401f8062028200dc005006e037a006c00d003a02042b5801b006a000c09a81690186125200dc15d000e001400d801f006e018c0108189033a070c0d1403182860724040402d870a2e22014c38501f5)) (q (ReplayFast.packedGroup 2 0x18c00d8011000207041e681150012067411b80230cea004c0148488800700dc0c6800700c607041e681150012014411b40018002001c008801b000a00dc0c68003033a08dc1e68cd301b2002409182f90026021401688310cea3bd47c78e15004e38b2004c007033a018c010802f0ce2009402f806e8007) (ReplayFast.packedGroup 0 0x38005006e000400180848003001401b818d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25284 : (runProg 6 (evenMask 217) (s25284,get4 s25284 0) p25284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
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
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h63 h64 h78 h80 h87 h90 h94 h102 h120 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s25284 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z999,(R Z4852 u8 8),Z999,Z999⟩,⟨Z1656,Z5802,Z1656,Z1656⟩,⟨Z2652,Z6967,Z2652,Z2652⟩⟩,⟨⟨Z181,Z4056,Z181,Z181⟩,⟨Z1112,Z5005,Z1112,Z1112⟩,⟨Z1962,Z6220,Z1962,Z1962⟩,⟨(R u120 Z2886 120),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u1 Z423 1),Z4350,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1283 90),(R Z5328 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2230 107),Z6452,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3195 126),Z7480,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4700,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1459,Z5491,Z1459,Z1459⟩,⟨(R Z2482 u110 110),(R Z6688 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3548,(R Z7788 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,(R (R Z4877 u8 8) u102 102),Z1022,Z1022⟩,⟨Z1743,Z6000,Z1743,Z1743⟩,⟨(R u49 Z2688 49),(R (R Z7065 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u94 94),(R Z5031 u102 102),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2044,(R (R Z6272 u16 16) u80 80),Z2044,Z2044⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7370 u16 16) u80 80),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z500,(R Z4412 u87 87),Z500,Z500⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5374 u102 102),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2247 43),(R Z6492 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3306 126),Z7571,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4770 u8 8) u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1516 u94 94),(R Z5546 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2513 113),Z6781,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,Z4941,Z1041,Z1041⟩,⟨(R u107 Z1827 107),Z6064,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u126 Z2769 126),(R (R Z7301 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z300,Z4244,Z300,Z300⟩,⟨Z1163,(R Z5224 u87 87),Z1163,Z1163⟩,⟨Z2093,Z6320,Z2093,Z2093⟩,⟨(R u107 Z3035 107),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4536,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1410,(R Z5424 u87 87),Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z6562,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,Z7623,Z3359,Z3359⟩⟩,⟨⟨(R u90 Z920 90),(R Z4792 u8 8),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1580,Z5677,Z1580,Z1580⟩,⟨(R u49 Z2531 49),Z6841,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3988 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1096,Z4963,Z1096,Z1096⟩,⟨Z1863,Z6120,Z1863,Z1863⟩,⟨(R u120 Z2870 120),(R (R Z7328 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z382,(R Z4314 u87 87),Z382,Z382⟩,⟨(R u120 Z1240 120),Z5278,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2202 u110 110),Z6384,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3099,(R Z7443 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R Z614 u80 80),Z4600,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1441 90),Z5458,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2325 109),Z6608,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3467,(R Z7684 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z982,(R (R Z4816 u8 8) u87 87),Z982,Z982⟩,⟨Z1610,Z5754,Z1610,Z1610⟩,⟨(R u49 Z2588 49),(R (R Z6920 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1003,(R Z4859 u8 8),Z1003,Z1003⟩,⟨(R Z1673 u94 94),(R Z5825 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u120 Z2660 120),(R Z6981 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z187,Z4064,Z187,Z187⟩,⟨Z1122,Z5012,Z1122,Z1122⟩,⟨Z1967,(R (R Z6242 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u120 Z2890 120),(R (R Z7357 u16 16) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z459,(R Z4378 u87 87),Z459,Z459⟩,⟨Z1306,Z5352,Z1306,Z1306⟩,⟨(R u107 Z2235 107),(R Z6460 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7492 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R Z4737 u8 8) u87 87),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨Z1471,(R Z5521 u87 87),Z1471,Z1471⟩,⟨(R Z2486 u80 80),(R Z6708 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3572,(R (R Z7796 u64 64) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,(R Z4884 u8 8),Z1028,Z1028⟩,⟨Z1772,Z6020,Z1772,Z1772⟩,⟨(R u113 Z2708 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,(R Z4200 u87 87),Z244,Z244⟩,⟨Z1150,(R Z5194 u87 87),Z1150,Z1150⟩,⟨Z2049,(R (R Z6288 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u126 Z2984 126),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4484 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1360,(R Z5382 u102 102),Z1360,Z1360⟩,⟨(R u43 Z2251 43),Z6504,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u120 Z3310 120),Z7593,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4775 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5556 u87 87),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u113 Z2518 113),Z6789,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1065,Z4946,Z1065,Z1065⟩,⟨Z1841,Z6072,Z1841,Z1841⟩,⟨(R u126 Z2778 126),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z328,(R Z4258 u87 87),Z328,Z328⟩,⟨Z1168,Z5248,Z1168,Z1168⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6336,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3052,Z7411,Z3052,Z3052⟩⟩,⟨⟨Z567,(R Z4558 u102 102),Z567,Z567⟩,⟨Z1418,Z5443,Z1418,Z1418⟩,⟨(R u45 Z2306 45),(R Z6574 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3418,(R Z7653 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z4799 u8 8) u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1584,(R Z5709 u102 102),Z1584,Z1584⟩,⟨(R u113 Z2551 113),(R Z6852 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3683⟩⟩,⟨⟨⟨Z156,(R Z4006 u8 8),Z156,Z156⟩,⟨Z1100,(R Z4970 u87 87),Z1100,Z1100⟩,⟨Z1884,(R Z6136 u94 94),Z1884,Z1884⟩,⟨(R u120 Z2874 120),(R (R Z7333 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z391,Z4326,Z391,Z391⟩,⟨Z1244,(R Z5286 u102 102),Z1244,Z1244⟩,⟨(R Z2206 u110 110),(R Z6400 u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3103,(R Z7454 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z618,Z4612,Z618,Z618⟩,⟨Z1446,(R Z5465 u102 102),Z1446,Z1446⟩,⟨(R u45 Z2330 45),Z6620,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3493,(R Z7762 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z986,(R (R Z4823 u8 8) u87 87),Z986,Z986⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5762 u102 102),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2612 113),Z6932,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1007,(R Z4863 u8 8),Z1007,Z1007⟩,⟨(R (R Z1677 u80 80) u94 94),Z5972,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u120 Z2665 120),(R Z7005 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z192,Z4080,Z192,Z192⟩,⟨Z1128,Z5016,Z1128,Z1128⟩,⟨Z2012,(R (R Z6250 u16 16) u80 80),Z2012,Z2012⟩,⟨(R u49 Z2911 49),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4388 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1341 90),Z5358,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2239 107),Z6468,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7532 u94 94),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4742 u8 8),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1490,(R Z5529 u87 87),Z1490,Z1490⟩,⟨(R u49 Z2496 49),(R (R Z6766 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3585,Z7803,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R Z4895 u8 8),Z1032,Z1032⟩,⟨Z1781,Z6036,Z1781,Z1781⟩,⟨(R u113 Z2720 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4216,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1154,(R Z5208 u87 87),Z1154,Z1154⟩,⟨Z2060,Z6296,Z2060,Z2060⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4496,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1384,(R Z5391 u102 102),Z1384,Z1384⟩,⟨(R u107 Z2271 107),(R Z6536 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3326,(R Z7601 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4779 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,Z5663,Z1572,Z1572⟩,⟨(R u49 Z2523 49),Z6806,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3910,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1078,Z4954,Z1078,Z1078⟩,⟨Z1849,Z6088,Z1849,Z1849⟩,⟨(R u63 Z2804 63),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z341,Z4270,Z341,Z341⟩,⟨Z1212,(R Z5260 u102 102),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6356,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3073 u64 64),Z7419,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4568,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1422,Z5447,Z1422,Z1422⟩,⟨(R u45 Z2310 45),(R Z6584 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3436,(R (R Z7659 u64 64) u94 94),Z3436,Z3436⟩⟩,⟨⟨Z936,(R Z4804 u8 8),Z936,Z936⟩,⟨(R u63 Z1588 63),(R Z5717 u102 102),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2555 113),Z6858,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3691⟩⟩,⟨⟨⟨Z172,(R Z4016 u8 8),Z172,Z172⟩,⟨Z1104,Z4993,Z1104,Z1104⟩,⟨Z1888,Z6160,Z1888,Z1888⟩,⟨(R u120 Z2878 120),(R (R Z7337 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4331,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1248 u87 87),Z5316,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2222 43),Z6420,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7460 u64 64) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4632 u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1450 90),Z5470,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6638,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3500,(R Z7776 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z991,(R (R Z4841 u8 8) u102 102),Z991,Z991⟩,⟨Z1627,Z5774,Z1627,Z1627⟩,⟨(R u113 Z2617 113),Z6938,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R Z4870 u8 8),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5988,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 Z2673 120),Z7027,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4092 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1137,Z5023,Z1137,Z1137⟩,⟨(R Z2020 u47 47),(R (R (R Z6258 u16 16) u80 80) u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2949,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u78 Z496 78),(R Z4398 u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1348 90),(R Z5365 u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2243 43),Z6480,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3302 126),Z7543,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z767,(R Z4746 u8 8),Z767,Z767⟩,⟨Z1507,(R Z5542 u87 87),Z1507,Z1507⟩,⟨(R u113 Z2507 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3599,Z7823,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1036,Z4928,Z1036,Z1036⟩,⟨Z1807,Z6048,Z1807,Z1807⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7257 u94 94),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z285,Z4226,Z285,Z285⟩,⟨Z1158,Z5216,Z1158,Z1158⟩,⟨(R u120 Z2083 120),Z6308,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7388 u16 16) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u107 Z548 107),Z4520,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1397,(R Z5420 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2275 107),Z6552,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3351,(R Z7611 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z905 u26 26),(R Z4787 u8 8),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u63 Z1576 63),Z5669,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2527 49),(R Z6820 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3974 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1091 u87 87),(R Z4958 u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,(R Z6100 u64 64),Z1858,Z1858⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R (R Z7323 u16 16) u80 80) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4284 u102 102),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5268,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2176,(R Z6368 u94 94),Z2176,Z2176⟩,⟨(R Z3078 u64 64),Z7428,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4580,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1432,Z5454,Z1432,Z1432⟩,⟨(R u109 Z2321 109),(R Z6594 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R Z7672 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z959,(R Z4808 u8 8),Z959,Z959⟩,⟨(R u63 Z1592 63),(R Z5727 u102 102),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨Z2575,Z6874,Z2575,Z2575⟩,Z3712⟩⟩,⟨⟨⟨Z176,(R Z4028 u8 8),Z176,Z176⟩,⟨Z1108,Z4999,Z1108,Z1108⟩,⟨(R u45 Z1898 45),Z6188,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2882 120),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4338 u102 102),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1276 u26 26),Z5320,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2226 107),Z6436,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),Z7469,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4664,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u90 Z1454 90),(R Z5482 u102 102),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6672 u64 64),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3519,(R Z7782 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z995,(R Z4846 u8 8),Z995,Z995⟩,⟨(R Z1647 u64 64),(R Z5793 u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2642,Z6959,Z2642,Z2642⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1000,(R Z4853 u8 8),Z1000,Z1000⟩,⟨Z1658,Z5804,Z1658,Z1658⟩,⟨(R Z2653 u56 56),(R Z6970 u64 64),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z184,Z4058,Z184,Z184⟩,⟨Z1113,Z5006,Z1113,Z1113⟩,⟨Z1964,(R Z6230 u64 64),Z1964,Z1964⟩,⟨(R u120 Z2887 120),(R (R Z7354 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4352,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1284 90),(R Z5329 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2232 107),Z6454,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7482 u64 64),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4734 u8 8),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1464,Z5494,Z1464,Z1464⟩,⟨(R (R Z2483 u80 80) u110 110),Z6692,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3553,(R (R Z7790 u64 64) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R (R Z4878 u8 8) u102 102),Z1025,Z1025⟩,⟨Z1748,Z6012,Z1748,Z1748⟩,⟨(R u49 Z2694 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4112,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1146 u94 94),Z5037,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2046,(R (R Z6276 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u126 Z2973 126),(R (R Z7372 u16 16) u80 80),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4472,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5376,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2248 43),Z6494,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u120 Z3307 120),Z7573,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z830,(R Z4772 u8 8),Z830,Z830⟩,⟨(R Z1517 u94 94),(R Z5548 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2515 113),(R Z6784 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z4942,Z1044,Z1044⟩,⟨(R u107 Z1828 107),(R Z6066 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z7303 u16 16) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z315,Z4253,Z315,Z315⟩,⟨Z1164,(R Z5225 u87 87),Z1164,Z1164⟩,⟨(R u120 Z2094 120),Z6328,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u107 Z3041 107),(R Z7402 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4544,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1411,(R Z5425 u87 87),Z1411,Z1411⟩,⟨(R u45 Z2299 45),(R Z6566 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,Z7628,Z3373,Z3373⟩⟩,⟨⟨Z921,(R Z4793 u8 8),Z921,Z921⟩,⟨(R u63 Z1581 63),(R Z5681 u102 102),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u49 Z2532 49),(R Z6849 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3992 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1097,(R Z4967 u87 87),Z1097,Z1097⟩,⟨Z1864,Z6124,Z1864,Z1864⟩,⟨(R u120 Z2871 120),(R (R Z7329 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z383,(R Z4316 u87 87),Z383,Z383⟩,⟨Z1241,Z5279,Z1241,Z1241⟩,⟨(R Z2203 u110 110),Z6388,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3100,Z7446,Z3100,Z3100⟩⟩,⟨⟨Z615,Z4602,Z615,Z615⟩,⟨(R u90 Z1442 90),Z5459,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2326 109),Z6612,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3488,(R (R Z7740 u64 64) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4817 u8 8) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5755,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2602 113),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R Z4860 u8 8) u102 102),Z1004,Z1004⟩,⟨(R (R Z1674 u80 80) u94 94),Z5956,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u120 Z2661 120),(R Z7001 u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z188,(R Z4066 u87 87),Z188,Z188⟩,⟨Z1124,(R Z5013 u102 102),Z1124,Z1124⟩,⟨Z1969,(R (R Z6244 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2891 120),(R (R Z7358 u16 16) u80 80),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z463,(R Z4380 u87 87),Z463,Z463⟩,⟨(R u90 Z1335 90),Z5353,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2236 107),Z6462,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7503 u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4739 u8 8),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1472,(R Z5522 u87 87),Z1472,Z1472⟩,⟨(R u49 Z2490 49),Z6716,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3575,Z7797,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R Z4886 u8 8),Z1029,Z1029⟩,⟨(R Z1778 u102 102),(R Z6026 u64 64),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2714 113),Z7149,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨Z1151,Z5196,Z1151,Z1151⟩,⟨Z2050,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2050,Z2050⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (R Z7377 u16 16) u80 80),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z512,Z4488,Z512,Z512⟩,⟨Z1362,Z5383,Z1362,Z1362⟩,⟨(R u43 Z2252 43),Z6516,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3319,(R Z7597 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4776 u8 8) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R Z5561 u87 87) u102 102),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2519 113),(R Z6792 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨Z1067,Z4947,Z1067,Z1067⟩,⟨Z1843,Z6076,Z1843,Z1843⟩,⟨Z2787,(R (R Z7314 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z331,(R Z4260 u87 87),Z331,Z331⟩,⟨Z1201,Z5253,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6340,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3054,(R Z7414 u94 94),Z3054,Z3054⟩⟩,⟨⟨Z573,(R Z4560 u102 102),Z573,Z573⟩,⟨Z1419,Z5444,Z1419,Z1419⟩,⟨(R u45 Z2307 45),(R Z6576 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3432,(R Z7654 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u90 Z926 90),(R Z4801 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u63 Z1585 63),Z5711,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2552 113),(R Z6853 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3684⟩⟩,⟨⟨⟨Z161,(R Z4008 u8 8),Z161,Z161⟩,⟨Z1101,(R Z4974 u87 87),Z1101,Z1101⟩,⟨Z1885,Z6140,Z1885,Z1885⟩,⟨(R u120 Z2875 120),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z392,Z4328,Z392,Z392⟩,⟨(R u120 Z1245 120),Z5292,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u43 Z2212 43),Z6404,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3104,(R Z7455 u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u45 Z631 45),(R Z4624 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1447,Z5466,Z1447,Z1447⟩,⟨(R u45 Z2331 45),Z6624,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3495,(R Z7769 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R Z988 u87 87),(R Z4838 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5763 u102 102),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2613 113),Z6933,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R Z4865 u8 8),Z1008,Z1008⟩,⟨Z1678,Z5976,Z1678,Z1678⟩,⟨Z2669,(R (R Z7008 u64 64) u94 94),Z2669,Z2669⟩⟩,⟨⟨Z193,Z4082,Z193,Z193⟩,⟨Z1131,Z5018,Z1131,Z1131⟩,⟨Z2015,(R (R Z6252 u16 16) u80 80),Z2015,Z2015⟩,⟨(R u113 Z2928 113),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4390 u87 87) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1342 90),Z5360,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2240 107),Z6472,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7534 u94 94),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4743 u8 8) u102 102),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1492,(R Z5532 u87 87),Z1492,Z1492⟩,⟨(R u49 Z2499 49),(R (R Z6767 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3591,(R Z7811 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1033,Z4921,Z1033,Z1033⟩,⟨(R Z1782 u102 102),(R (R Z6038 u16 16) u80 80),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2725 113),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z276,Z4218,Z276,Z276⟩,⟨Z1155,Z5210,Z1155,Z1155⟩,⟨(R (R Z2072 u8 8) u56 56),Z6300,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨Z2999,(R (R Z7383 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),Z4504,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1385,Z5403,Z1385,Z1385⟩,⟨(R u107 Z2272 107),Z6538,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,(R (R Z7604 u64 64) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4781 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,(R Z5664 u102 102),Z1573,Z1573⟩,⟨(R u49 Z2524 49),Z6811,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3918 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1088,Z4955,Z1088,Z1088⟩,⟨Z1850,Z6092,Z1850,Z1850⟩,⟨(R u63 Z2807 63),(R (R Z7320 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z344,Z4272,Z344,Z344⟩,⟨(R Z1222 u8 8),Z5262,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2155,Z6360,Z2155,Z2155⟩,⟨(R Z3074 u64 64),(R Z7422 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4570,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1423,Z5448,Z1423,Z1423⟩,⟨(R u45 Z2311 45),(R Z6586 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3437,Z7663,Z3437,Z3437⟩⟩,⟨⟨Z941,(R (R Z4805 u8 8) u102 102),Z941,Z941⟩,⟨Z1589,Z5718,Z1589,Z1589⟩,⟨(R u113 Z2556 113),Z6865,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3707⟩⟩,⟨⟨⟨Z173,(R (R Z4020 u8 8) u102 102),Z173,Z173⟩,⟨Z1105,(R Z4994 u102 102),Z1105,Z1105⟩,⟨Z1889,(R Z6168 u64 64),Z1889,Z1889⟩,⟨(R u120 Z2879 120),(R (R Z7338 u16 16) u80 80),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z402,Z4332,Z402,Z402⟩,⟨Z1254,Z5317,Z1254,Z1254⟩,⟨(R u43 Z2223 43),Z6424,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7464,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4640 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1451 90),(R Z5473 u102 102),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6640,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3501,(R Z7777 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z992,(R Z4842 u8 8),Z992,Z992⟩,⟨Z1630,Z5780,Z1630,Z1630⟩,⟨Z2626,Z6941,Z2626,Z2626⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3817,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1019,(R Z4871 u8 8),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5992,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2674,(R Z7033 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z221 65),Z4096,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,Z5024,Z1140,Z1140⟩,⟨(R Z2021 u47 47),(R (R (R Z6260 u16 16) u80 80) u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2960,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4400 u87 87),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1349 90),Z5367,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2244 43),Z6484,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3303 126),(R Z7560 u64 64),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4748 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1513 u94 94),(R (R Z5543 u87 87) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3601,Z7833,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1037,Z4937,Z1037,Z1037⟩,⟨(R u107 Z1815 107),Z6052,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2757 u56 56),(R (R Z7294 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 Z287 78),Z4228,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1159,Z5217,Z1159,Z1159⟩,⟨Z2084,Z6312,Z2084,Z2084⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4524 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1407,(R Z5421 u87 87),Z1407,Z1407⟩,⟨(R u107 Z2276 107),Z6554,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3352,Z7612,Z3352,Z3352⟩⟩,⟨⟨Z906,(R Z4788 u8 8),Z906,Z906⟩,⟨Z1577,(R Z5672 u102 102),Z1577,Z1577⟩,⟨(R u49 Z2528 49),Z6824,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1093,Z4959,Z1093,Z1093⟩,⟨Z1859,(R (R Z6108 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u120 Z2867 120),(R (R Z7325 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z351 u87 87),Z4288,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5269 u102 102),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2177,Z6372,Z2177,Z2177⟩,⟨Z3087,Z7429,Z3087,Z3087⟩⟩,⟨⟨Z599,(R Z4592 u102 102),Z599,Z599⟩,⟨Z1433,Z5455,Z1433,Z1433⟩,⟨(R u109 Z2322 109),(R (R Z6598 u64 64) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,Z7674,Z3463,Z3463⟩⟩,⟨⟨Z960,(R Z4810 u8 8),Z960,Z960⟩,⟨Z1599,Z5738,Z1599,Z1599⟩,⟨(R u49 Z2576 49),(R Z6877 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3715⟩⟩,⟨⟨⟨Z177,(R Z4032 u8 8),Z177,Z177⟩,⟨Z1109,Z5002,Z1109,Z1109⟩,⟨(R u109 Z1931 109),(R Z6198 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2883 120),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z406,(R Z4340 u102 102),Z406,Z406⟩,⟨(R Z1278 u26 26),Z5321,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2227 107),Z6440,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3151 109),Z7474,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4674,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u90 Z1455 90),(R Z5483 u102 102),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6674,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3545,(R Z7783 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z996,(R Z4849 u8 8),Z996,Z996⟩,⟨(R (R Z1648 u16 16) u64 64),Z5796,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2648,(R Z6962 u94 94),Z2648,Z2648⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1001,(R Z4854 u8 8),Z1001,Z1001⟩,⟨Z1660,Z5808,Z1660,Z1660⟩,⟨(R Z2654 u56 56),(R Z6973 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z185,Z4060,Z185,Z185⟩,⟨Z1114,Z5007,Z1114,Z1114⟩,⟨Z1965,(R (R Z6236 u16 16) u80 80),Z1965,Z1965⟩,⟨(R u120 Z2888 120),(R (R Z7355 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4374 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1286 90),(R Z5331 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2233 107),Z6456,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7485 u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z4735 u8 8),(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1466,Z5496,Z1466,Z1466⟩,⟨(R (R Z2484 u80 80) u110 110),Z6696,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3555,(R (R Z7793 u64 64) u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1026,(R (R Z4880 u8 8) u102 102),Z1026,Z1026⟩,⟨Z1754,Z6014,Z1754,Z1754⟩,⟨(R u49 Z2699 49),Z7077,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4194,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1147 u94 94),Z5042,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2047,(R (R Z6280 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z7373 u16 16) u80 80),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u78 Z503 78),Z4476,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5377,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2249 43),Z6496,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u120 Z3308 120),Z7574,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4773 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1521,(R (R Z5551 u87 87) u102 102),Z1521,Z1521⟩,⟨(R u113 Z2516 113),Z6786,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1063,Z4943,Z1063,Z1063⟩,⟨Z1833,(R Z6068 u94 94),Z1833,Z1833⟩,⟨(R u120 Z2773 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z318,Z4254,Z318,Z318⟩,⟨Z1166,(R Z5226 u87 87),Z1166,Z1166⟩,⟨(R u120 Z2095 120),Z6332,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u107 Z3045 107),Z7407,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z559,Z4554,Z559,Z559⟩,⟨Z1412,(R Z5426 u87 87),Z1412,Z1412⟩,⟨(R u45 Z2300 45),(R Z6568 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3378,(R Z7629 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z922,(R Z4794 u8 8),Z922,Z922⟩,⟨(R u63 Z1582 63),Z5693,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2549 113),(R Z6850 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩⟩,⟨⟨⟨Z139,(R (R Z3996 u8 8) u87 87),Z139,Z139⟩,⟨Z1098,(R Z4968 u87 87),Z1098,Z1098⟩,⟨Z1866,Z6128,Z1866,Z1866⟩,⟨(R u120 Z2872 120),(R (R Z7330 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z385,Z4322,Z385,Z385⟩,⟨(R u120 Z1242 120),Z5280,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2204 u110 110),Z6392,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3101,(R Z7452 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R Z616 u80 80),Z4604,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u90 Z1443 90),Z5461,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2327 109),Z6616,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3489,(R Z7747 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4820 u8 8) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1621 u127 127),Z5756,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2604 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z4861 u8 8),Z1005,Z1005⟩,⟨(R (R Z1675 u80 80) u94 94),Z5960,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2662,(R Z7003 u94 94),Z2662,Z2662⟩⟩,⟨⟨Z189,(R Z4068 u87 87),Z189,Z189⟩,⟨Z1125,Z5014,Z1125,Z1125⟩,⟨Z2003,(R (R Z6246 u16 16) u80 80),Z2003,Z2003⟩,⟨Z2893,(R (R Z7359 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z474,(R Z4384 u87 87),Z474,Z474⟩,⟨(R u90 Z1336 90),Z5354,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2237 107),Z6464,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7511 u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R Z4740 u8 8),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨Z1483,(R Z5526 u87 87),Z1483,Z1483⟩,⟨(R u49 Z2491 49),(R Z6722 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3578,Z7798,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,(R Z4889 u8 8),Z1030,Z1030⟩,⟨(R Z1779 u102 102),(R Z6028 u64 64),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2718 113),(R Z7151 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4208,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1152,Z5197,Z1152,Z1152⟩,⟨Z2051,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2051,Z2051⟩,⟨(R u90 Z2987 90),(R (R Z7378 u16 16) u80 80),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u43 Z519 43),Z4492,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1365,Z5385,Z1365,Z1365⟩,⟨(R u107 Z2269 107),Z6518,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3322,(R Z7599 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4777 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5653,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2521 113),(R Z6797 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1076,Z4949,Z1076,Z1076⟩,⟨Z1844,Z6080,Z1844,Z1844⟩,⟨(R u63 Z2801 63),(R (R Z7316 u16 16) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z333,Z4266,Z333,Z333⟩,⟨Z1203,Z5258,Z1203,Z1203⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6348 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3056,Z7415,Z3056,Z3056⟩⟩,⟨⟨Z579,Z4564,Z579,Z579⟩,⟨Z1420,Z5445,Z1420,Z1420⟩,⟨(R u45 Z2308 45),(R Z6580 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3433,(R Z7655 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u90 Z927 90),(R Z4802 u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1586,Z5712,Z1586,Z1586⟩,⟨(R u113 Z2553 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3686⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4010 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1102,Z4991,Z1102,Z1102⟩,⟨Z1886,Z6152,Z1886,Z1886⟩,⟨(R u120 Z2876 120),(R (R Z7335 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z395,Z4329,Z395,Z395⟩,⟨(R u120 Z1246 120),(R Z5313 u87 87),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u43 Z2213 43),Z6412,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3105,(R Z7456 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z633 45),(R Z4626 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1448,Z5467,Z1448,Z1448⟩,⟨(R u45 Z2334 45),(R Z6626 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3496,(R Z7772 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z989,(R Z4839 u8 8),Z989,Z989⟩,⟨Z1625,(R Z5765 u102 102),Z1625,Z1625⟩,⟨(R u113 Z2614 113),Z6934,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R (R Z4868 u8 8) u102 102),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5980,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2671 120),(R Z7015 u64 64),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4084,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,(R Z5021 u102 102),Z1133,Z1133⟩,⟨(R Z2017 u47 47),(R (R Z6254 u16 16) u80 80),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2942,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4392 u87 87) u102 102),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1343 90),Z5363,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2241 107),Z6476,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R Z7538 u64 64) u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4744 u8 8),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1503,(R Z5537 u87 87),Z1503,Z1503⟩,⟨(R u49 Z2505 49),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3595,Z7819,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1034,Z4922,Z1034,Z1034⟩,⟨Z1784,(R (R Z6040 u16 16) u80 80),Z1784,Z1784⟩,⟨(R u113 Z2726 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4220,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1156,Z5211,Z1156,Z1156⟩,⟨(R u120 Z2081 120),Z6302,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z7386 u16 16) u80 80),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u107 Z545 107),Z4516,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1391,Z5405,Z1391,Z1391⟩,⟨(R u107 Z2273 107),Z6540,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3337,Z7608,Z3337,Z3337⟩⟩,⟨⟨Z883,(R Z4784 u8 8),Z883,Z883⟩,⟨Z1574,Z5666,Z1574,Z1574⟩,⟨(R u49 Z2525 49),Z6812,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3919 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1089 u87 87),Z4956,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1853,Z6096,Z1853,Z1853⟩,⟨(R Z2810 u56 56),(R (R Z7321 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z347 u87 87),Z4278,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1223 u56 56),Z5263,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2172,Z6364,Z2172,Z2172⟩,⟨(R Z3075 u64 64),(R Z7425 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z589,Z4572,Z589,Z589⟩,⟨Z1430,Z5449,Z1430,Z1430⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6588 u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3439,Z7667,Z3439,Z3439⟩⟩,⟨⟨Z945,(R Z4806 u8 8),Z945,Z945⟩,⟨(R u63 Z1590 63),Z5720,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2557 113),(R Z6868 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3708⟩⟩,⟨⟨⟨Z174,(R Z4024 u8 8),Z174,Z174⟩,⟨Z1106,Z4996,Z1106,Z1106⟩,⟨Z1890,Z6180,Z1890,Z1890⟩,⟨(R u120 Z2880 120),(R (R Z7339 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4334,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1267,Z5318,Z1267,Z1267⟩,⟨(R u43 Z2224 43),Z6428,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7467 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4652,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1452 90),Z5476,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2435,(R Z6650 u64 64),Z2435,Z2435⟩,⟨Z3506,(R Z7779 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z993,(R Z4843 u8 8),Z993,Z993⟩,⟨Z1636,(R Z5789 u102 102),Z1636,Z1636⟩,⟨Z2628,Z6942,Z2628,Z2628⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1020,(R Z4873 u8 8),Z1020,Z1020⟩,⟨Z1731,(R Z5994 u94 94),Z1731,Z1731⟩,⟨Z2678,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z225 65),Z4100,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1142 u94 94),Z5026,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2022 u47 47),(R (R Z6264 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R (R Z7368 u16 16) u80 80) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4404 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1353 90),Z5368,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2245 43),Z6488,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7569 u94 94),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4768 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1514 u94 94),(R Z5544 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,(R Z4938 u87 87),Z1038,Z1038⟩,⟨(R u107 Z1818 107),Z6056,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7295 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4232,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1160,Z5219,Z1160,Z1160⟩,⟨(R u120 Z2085 120),(R Z6314 u94 94),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u107 Z3028 107),(R (R Z7393 u16 16) u80 80),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4528,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1408,(R Z5422 u87 87),Z1408,Z1408⟩,⟨(R u107 Z2277 107),Z6556,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3353,Z7614,Z3353,Z3353⟩⟩,⟨⟨(R Z907 u26 26),(R Z4790 u8 8),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1578,Z5673,Z1578,Z1578⟩,⟨(R u49 Z2529 49),Z6825,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3984 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1094 u87 87),Z4960,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1861,Z6112,Z1861,Z1861⟩,⟨(R u120 Z2868 120),(R (R Z7326 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z352 u87 87),Z4294,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1238,Z5272,Z1238,Z1238⟩,⟨Z2178,Z6376,Z2178,Z2178⟩,⟨Z3089,Z7430,Z3089,Z3089⟩⟩,⟨⟨(R Z612 u80 80),Z4594,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1434 u26 26),(R Z5456 u102 102),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2323 109),(R (R Z6600 u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,Z7678,Z3464,Z3464⟩⟩,⟨⟨Z970,(R (R Z4814 u8 8) u87 87),Z970,Z970⟩,⟨Z1601,Z5744,Z1601,Z1601⟩,⟨(R u49 Z2578 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3716⟩⟩,⟨⟨⟨Z178,(R Z4038 u8 8),Z178,Z178⟩,⟨Z1110,Z5003,Z1110,Z1110⟩,⟨(R Z1939 u102 102),Z6204,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2884 120),(R (R Z7350 u16 16) u80 80),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4342,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1279 u26 26),Z5322,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2228 107),Z6444,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3186 126),Z7475,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4676,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1457,(R Z5485 u102 102),Z1457,Z1457⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6676,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3546,(R (R Z7786 u64 64) u94 94),Z3546,Z3546⟩⟩,⟨⟨Z997,(R Z4850 u8 8),Z997,Z997⟩,⟨(R (R Z1649 u16 16) u64 64),Z5797,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2650 u56 56),Z6963,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1002,(R Z4856 u8 8),Z1002,Z1002⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5823 u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u120 Z2659 120),Z6978,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z186,Z4062,Z186,Z186⟩,⟨Z1115,Z5009,Z1115,Z1115⟩,⟨Z1966,(R (R Z6240 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u120 Z2889 120),(R (R Z7356 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z455,(R Z4376 u87 87),Z455,Z455⟩,⟨(R u90 Z1287 90),(R Z5335 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2234 107),(R Z6458 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7489,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4736 u8 8),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1468,Z5500,Z1468,Z1468⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6700 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3557,(R (R Z7795 u64 64) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3845,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R Z4883 u8 8),Z1027,Z1027⟩,⟨Z1755,Z6016,Z1755,Z1755⟩,⟨(R u49 Z2700 49),(R Z7109 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4196,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1149,Z5193,Z1149,Z1149⟩,⟨Z2048,(R (R Z6284 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u126 Z2983 126),(R (R Z7374 u16 16) u80 80),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4480,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5379,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2250 43),(R Z6498 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3309,(R Z7577 u64 64),Z3309,Z3309⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4774 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5554 u87 87),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u113 Z2517 113),Z6788,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,Z4945,Z1064,Z1064⟩,⟨Z1837,Z6070,Z1837,Z1837⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z7307 u16 16) u80 80),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z320,Z4256,Z320,Z320⟩,⟨Z1167,Z5247,Z1167,Z1167⟩,⟨Z2102,Z6334,Z2102,Z2102⟩,⟨(R Z3047 u127 127),(R Z7410 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z565,Z4556,Z565,Z565⟩,⟨Z1413,(R Z5428 u87 87),Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R Z6572 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3417,(R Z7652 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z923 90),(R Z4796 u8 8),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1583,Z5708,Z1583,Z1583⟩,⟨(R u113 Z2550 113),(R Z6851 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩⟩,⟨⟨⟨Z141,(R Z4004 u8 8),Z141,Z141⟩,⟨Z1099,(R Z4969 u87 87),Z1099,Z1099⟩,⟨Z1879,Z6132,Z1879,Z1879⟩,⟨(R u120 Z2873 120),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z386,Z4324,Z386,Z386⟩,⟨(R u120 Z1243 120),Z5282,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2205,Z6396,Z2205,Z2205⟩,⟨Z3102,(R Z7453 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R Z617 u80 80),Z4610,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1445,Z5464,Z1445,Z1445⟩,⟨(R (R u109 Z2328 109) u110 110),Z6618,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3491,(R Z7753 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4821 u8 8) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5758,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2605 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R Z4862 u8 8),Z1006,Z1006⟩,⟨(R Z1676 u80 80),(R (R Z5968 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2663,(R Z7004 u94 94),Z2663,Z2663⟩⟩,⟨⟨Z190,Z4078,Z190,Z190⟩,⟨Z1127,Z5015,Z1127,Z1127⟩,⟨Z2006,(R (R Z6248 u16 16) u80 80),Z2006,Z2006⟩,⟨(R u49 Z2902 49),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4386 u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1337 90),(R Z5355 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2238 107),Z6466,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7530 u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z724,(R Z4741 u8 8),Z724,Z724⟩,⟨Z1489,(R Z5527 u87 87),Z1489,Z1489⟩,⟨(R u49 Z2495 49),(R Z6739 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3579,(R Z7802 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R Z4891 u8 8),Z1031,Z1031⟩,⟨(R Z1780 u102 102),Z6032,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4212,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1153,Z5199,Z1153,Z1153⟩,⟨Z2054,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2054,Z2054⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7379 u16 16) u80 80),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4494,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1383,Z5387,Z1383,Z1383⟩,⟨(R u107 Z2270 107),(R Z6534 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3325,(R Z7600 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4778 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5654,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨Z2522,Z6802,Z2522,Z2522⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1077,(R Z4952 u87 87),Z1077,Z1077⟩,⟨Z1847,Z6084,Z1847,Z1847⟩,⟨(R u63 Z2802 63),(R (R Z7317 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z335,Z4268,Z335,Z335⟩,⟨Z1206,Z5259,Z1206,Z1206⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6352,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3067,Z7418,Z3067,Z3067⟩⟩,⟨⟨(R Z586 u16 16),Z4566,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,(R Z5446 u102 102),Z1421,Z1421⟩,⟨(R u45 Z2309 45),(R Z6582 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3434,(R Z7656 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z932,(R Z4803 u8 8),Z932,Z932⟩,⟨(R u63 Z1587 63),Z5714,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2554 113),Z6856,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3688⟩⟩,⟨⟨⟨Z165,(R Z4012 u8 8),Z165,Z165⟩,⟨Z1103,Z4992,Z1103,Z1103⟩,⟨Z1887,Z6156,Z1887,Z1887⟩,⟨(R u120 Z2877 120),(R (R Z7336 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4330,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u120 Z1247 120),Z5315,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u43 Z2214 43),(R Z6416 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7457 u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4628 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1449,Z5468,Z1449,Z1449⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6628 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3498,(R Z7774 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z990,(R Z4840 u8 8),Z990,Z990⟩,⟨Z1626,Z5771,Z1626,Z1626⟩,⟨(R u113 Z2616 113),(R Z6937 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R Z4869 u8 8),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5984,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2672 120),Z7023,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4088,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1134,Z5022,Z1134,Z1134⟩,⟨(R Z2018 u47 47),(R (R Z6256 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2946,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z492 78),(R Z4396 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1347 90),Z5364,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7539,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4745 u8 8),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1506,(R Z5539 u87 87),Z1506,Z1506⟩,⟨(R u113 Z2506 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3598,(R Z7822 u64 64),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z4926,Z1035,Z1035⟩,⟨(R u43 Z1789 43),Z6044,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2734,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z284 78),(R Z4224 u102 102),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1157,Z5212,Z1157,Z1157⟩,⟨Z2082,Z6304,Z2082,Z2082⟩,⟨(R u43 Z3009 43),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4518,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1393,(R Z5419 u87 87),Z1393,Z1393⟩,⟨(R u107 Z2274 107),Z6542,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3339,Z7609,Z3339,Z3339⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4785 u8 8) u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1575,Z5667,Z1575,Z1575⟩,⟨(R u49 Z2526 49),Z6814,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3926,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1090 u87 87),Z4957,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1856,(R Z6098 u64 64),Z1856,Z1856⟩,⟨(R u120 Z2819 120),(R (R Z7322 u16 16) u80 80),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4280,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5265,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2175,(R Z6366 u94 94),Z2175,Z2175⟩,⟨(R Z3077 u64 64),Z7427,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4578,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1431,Z5451,Z1431,Z1431⟩,⟨(R u109 Z2320 109),(R Z6592 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,Z7669,Z3460,Z3460⟩⟩,⟨⟨Z958,(R Z4807 u8 8),Z958,Z958⟩,⟨(R u63 Z1591 63),Z5722,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2558 113),Z6870,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩⟩,⟨⟨⟨Z175,(R Z4026 u8 8),Z175,Z175⟩,⟨Z1107,Z4997,Z1107,Z1107⟩,⟨(R u45 Z1892 45),Z6184,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2881 120),(R (R Z7340 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4336,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1275 u26 26),(R Z5319 u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6432,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7468,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4656,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1453 90),(R Z5481 u102 102),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6660,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3517,(R (R Z7781 u64 64) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z994,(R Z4844 u8 8),Z994,Z994⟩,⟨(R Z1646 u16 16),(R Z5791 u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2637,(R Z6945 u64 64),Z2637,Z2637⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1021,(R (R Z4876 u8 8) u102 102),Z1021,Z1021⟩,⟨Z1742,(R Z5996 u94 94),Z1742,Z1742⟩,⟨(R u49 Z2682 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4102,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u94 94),(R Z5030 u102 102),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2043,(R (R Z6268 u16 16) u80 80),Z2043,Z2043⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4410 u87 87),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5370,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2246 43),(R Z6490 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7570,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4769 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1515 u94 94),(R Z5545 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2511 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1040,Z4940,Z1040,Z1040⟩,⟨(R u107 Z1819 107),Z6062,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4236,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1162,(R Z5223 u87 87),Z1162,Z1162⟩,⟨(R u120 Z2092 120),(R Z6316 u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u107 Z3033 107),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4532,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1409,(R (R Z5423 u87 87) u102 102),Z1409,Z1409⟩,⟨(R u107 Z2278 107),Z6560,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3357,Z7619,Z3357,Z3357⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4791 u8 8) u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u63 Z1579 63),Z5675,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2530 49),(R Z6828 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3986 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z4961,Z1095,Z1095⟩,⟨Z1862,Z6116,Z1862,Z1862⟩,⟨(R u120 Z2869 120),(R (R Z7327 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z380,Z4296,Z380,Z380⟩,⟨Z1239,(R Z5277 u102 102),Z1239,Z1239⟩,⟨Z2201,Z6380,Z2201,Z2201⟩,⟨Z3091,(R Z7433 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R Z613 u80 80),Z4596,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1440 90),Z5457,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2324 109),Z6604,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R Z7681 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z971,(R (R Z4815 u8 8) u87 87),Z971,Z971⟩,⟨Z1604,(R Z5753 u102 102),Z1604,Z1604⟩,⟨(R u49 Z2579 49),(R (R Z6919 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3718⟩⟩,⟨⟨⟨Z179,(R Z4040 u8 8),Z179,Z179⟩,⟨Z1111,(R Z5004 u102 102),Z1111,Z1111⟩,⟨Z1955,Z6218,Z1955,Z1955⟩,⟨(R u120 Z2885 120),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4344,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1281 90),Z5324,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2229 107),(R Z6448 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3189 126),Z7479,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4684,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1458,Z5489,Z1458,Z1458⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6680,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3547,(R Z7787 u94 94),Z3547,Z3547⟩⟩,⟨⟨Z998,(R (R Z4851 u8 8) u102 102),Z998,Z998⟩,⟨(R (R Z1650 u16 16) u64 64),Z5799,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2651 u56 56),Z6965,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25284 ok25284)
