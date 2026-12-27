import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s37408 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107212987154460) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 927840484519739420) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412365) (lf 113263388508236) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 9003074038853966594068) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 1135007172595253302) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 98966650126366) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810587) (lf 9372063014101892137072) (lf 1810587) (lf 1810587)) (node (lf 8523833459) (lf 15973220462) (lf 8523833459) (lf 8523833459))) (node (node (lf 83417800140907063963435012) (lf 774702701744455704) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565801316524) (lf 7600923341861002149928) (lf 105565801316524) (lf 105565801316524)) (node (lf 7315693637) (lf 1071944681372106760) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1098981674580869162) (lf 3391773) (lf 3391773))) (node (node (lf 8191075032088930599054) (lf 136349643374616) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5436383241) (lf 9297978767246163886132) (lf 5436383241) (lf 5436383241)) (node (lf 110016382146554406048989228) (lf 127552744914956) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440987) (lf 129755123646526) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 139648916504604) (lf 1597587) (lf 1597587)) (node (lf 12684992683) (lf 15033171996) (lf 12684992683) (lf 12684992683)) (node (lf 15101206733) (lf 138554572243056) (lf 15101206733) (lf 15101206733)) (node (lf 136905641320629) (lf 855775199403425830) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13758734477) (lf 16107044931) (lf 13758734477) (lf 13758734477)) (node (lf 103915996881045) (lf 113260301500446) (lf 103915996881045) (lf 103915996881045)) (node (lf 1024093) (lf 1004407179904008204) (lf 1024093) (lf 1024093)) (node (lf 139104664527037) (lf 11006312484) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893331) (lf 86871619387416) (lf 10268893331) (lf 10268893331)) (node (lf 106115691372703) (lf 9150666016837537234984) (lf 106115691372703) (lf 106115691372703)) (node (lf 6912794663) (lf 8560145008904202862600) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 8781505960878864318514) (lf 3424553) (lf 3424553))) (node (node (lf 303139) (lf 8855364980474223640600) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 9371810779537410097204) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007368016167084) (lf 1044913185855307790) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309933) (lf 130855843250256) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221601413) (lf 1116985077504344104) (lf 13221601413) (lf 13221601413)) (node (lf 7449436199) (lf 1135019264605519900) (lf 7449436199) (lf 7449436199)) (node (lf 974871) (lf 8855446067257749012544) (lf 974871) (lf 974871)) (node (lf 8523800679) (lf 104464342564920) (lf 8523800679) (lf 8523800679))) (node (node (lf 9597722761) (lf 1080969471201902627) (lf 9597722761) (lf 9597722761)) (node (lf 105015642841255) (lf 9371864810638310735902) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843297) (lf 116011094655026) (lf 1843297) (lf 1843297)) (node (lf 140204578824383) (lf 134151425392676) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10330428896601853558792) (lf 9150341748868272947224) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 21475369016) (lf 7600878308063751618604) (lf 21475369016) (lf 21475369016)) (node (lf 108807751488355205487820840) (lf 1044923083876270092) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522881) (lf 1099008059235991608) (lf 3522881) (lf 3522881))) (node (node (lf 6641602578041397330052) (lf 819741997224149020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713566560397) (lf 9372062981116543303732) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 10738630676) (lf 132507192090831) (lf 132507192090831)) (lf 3539321))) (node (node (node (lf 22541666164743) (lf 1008905283517022260) (lf 22541666164743) (lf 22541666164743)) (node (lf 131954281644200) (lf 6715371534432717832222) (lf 131954281644200) (lf 131954281644200)) (node (lf 9076798002143725928598) (lf 9298239989218691383372) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693419988264583272) (lf 1062953976402378814) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1712265) (lf 1008919577168183374) (lf 1712265) (lf 1712265)) (node (lf 66524279136281) (lf 9371756729744811786280) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1062977069569114216) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 130853024677926) (lf 3178761) (lf 3178761))) (node (node (lf 2080595979) (lf 8855247886883911794712) (lf 2080595979) (lf 2080595979)) (node (lf 1026932878448541828) (lf 9371864818334892130348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8255299691) (lf 103363488710668) (lf 8255299691) (lf 8255299691)) (node (lf 3490127) (lf 1062977068025610344) (lf 3490127) (lf 3490127))) (node (node (lf 22542605918217) (lf 1080956277062172700) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 9371810780636921724982) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577312605488510992464) (lf 882786895388934164) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1597475)))) (node (node (node (node (lf 1138821) (lf 1335324) (lf 1138821) (lf 1138821)) (node (lf 129204227498123) (lf 1144013269854748700) (lf 129204227498123) (lf 129204227498123)) (node (lf 62128917192783) (lf 138552156323916) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 747687708834709540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 12885450816) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 8264952079822667284510) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056403) (lf 1004379691844468744) (lf 2056403) (lf 2056403)) (node (lf 16980599019) (lf 91270471270436) (lf 16980599019) (lf 16980599019))) (node (node (lf 83572884127876) (lf 864774695634042904) (lf 83572884127876) (lf 83572884127876)) (node (lf 1135012671898681516) (lf 9371810772940340330536) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6778560549) (lf 8781388844198808289288) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 114360618450986) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140077751713934) (lf 7600923333064909127704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1477224662940811272) (lf 113261777895476) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 139104127639757) (lf 130851279847436) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408225) (lf 8781587035567761784900) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 10603487262) (lf 2483101701) (lf 2483101701)) (node (lf 12684992677) (lf 17046683676) (lf 12684992677) (lf 12684992677)) (node (lf 1990867) (lf 139654889193596) (lf 1990867) (lf 1990867)) (node (lf 136905641205941) (lf 103365502828586) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 2080497675) (lf 16912769148) (lf 2080497675) (lf 2080497675)) (node (lf 846776247694688404) (lf 138549069316126) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369885) (lf 950350790772703252) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703804) (lf 1044938478649671716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10671546515) (lf 8264852997332330070040) (lf 10671546515) (lf 10671546515)) (node (lf 105565935550622) (lf 9372062974519473537064) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 134152364916786) (lf 3277107) (lf 3277107))) (node (node (lf 1351843) (lf 8855446045267516456984) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 9371864822732938641460) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007367613317292) (lf 127552879132686) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408241) (lf 134155988795496) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1105927) (lf 11544059948) (lf 1105927) (lf 1105927)) (node (lf 7449403407) (lf 1135020364117164060) (lf 7449403407) (lf 7449403407)) (node (lf 1777863) (lf 9298239982621621616704) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 130852622024760) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171593) (lf 1116999922857476160) (lf 1171593) (lf 1171593)) (node (lf 1107986125593821334) (lf 9298239963929923944478) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556818512) (lf 116011630624824) (lf 193520556818512) (lf 193520556818512)) (node (lf 1148553160883421374) (lf 103365233541158) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119307280490633) (lf 94568200896536) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559201) (lf 105564659515436) (lf 12953559201) (lf 12953559201)) (node (lf 136905372803301) (lf 6567779557548658819084) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424585) (lf 1044939579771912254) (lf 3424585) (lf 3424585))) (node (node (lf 8412526040113556504708) (lf 927828389891653660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323533) (lf 113261912113206) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485263) (lf 9002749779680795328532) (lf 140203773485263) (lf 140203773485263)) (lf 3391869))) (node (node (node (lf 10268778631) (lf 1135006073083625524) (lf 10268778631) (lf 10268778631)) (node (lf 92487031301390908245950482) (lf 8855193846986918133790) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778333) (lf 9372081008709192351820) (lf 778333) (lf 778333)) (node (lf 1693419988130267192) (lf 1062957274937262148) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10403094675) (lf 1135030264486920288) (lf 10403094675) (lf 10403094675)) (node (lf 31339638497305) (lf 8855256902879259574312) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990887) (lf 846753704886501384) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 9002812842170206535722) (lf 3195149) (lf 3195149))) (node (node (lf 1279038238836817932) (lf 100065759117336) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 647239) (lf 8855446056262632734764) (lf 647239) (lf 647239)) (node (lf 16846282987) (lf 936852085981970444) (lf 16846282987) (lf 16846282987)) (node (lf 3424597) (lf 1071986466303623276) (lf 3424597) (lf 3424597))) (node (node (lf 57727112241161) (lf 810742494416699420) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 9298086854736732602422) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657386792662138960) (lf 9932570644) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 10200834072)))) (node (node (node (node (lf 1138823) (lf 112161125400604) (lf 1138823) (lf 1138823)) (node (lf 1053936882281627786) (lf 927841584031383580) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7584096337) (lf 136353267253326) (lf 7584096337) (lf 7584096337)) (node (lf 8389599349) (lf 103365100175396) (lf 8389599349) (lf 8389599349))) (node (node (lf 42334217805837) (lf 13825761358) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716797751741530132) (lf 9371756724247253647390) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2056347) (lf 116011094310920) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347548) (lf 93469494558756) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 1080947480969052184) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 9298077839840896450600) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638241445) (lf 846770197561163784) (lf 15638241445) (lf 15638241445)) (node (lf 3473695) (lf 1062947375842525234) (lf 3473695) (lf 3473695))) (node (node (lf 12953329823) (lf 9298023787849274884120) (lf 12953329823) (lf 12953329823)) (node (lf 1663051) (lf 138550545711156) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 846767998940528654) (lf 139104396091597) (lf 139104396091597)) (node (lf 3514795) (lf 8781713136357328388164) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 878307491057238046) (lf 4630618117) (lf 4630618117)) (node (lf 15906349229) (lf 1080969471201902620) (lf 15906349229) (lf 15906349229)) (node (lf 186923151294484) (lf 9150503900445091135552) (lf 186923151294484) (lf 186923151294484)) (node (lf 1117027414004498612) (lf 1098971778305130538) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10671480971) (lf 17046683715) (lf 10671480971) (lf 10671480971)) (node (lf 1098981675319459988) (lf 8265006123018195828766) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 794719) (lf 14161182740) (lf 794719) (lf 794719)) (node (lf 1139544861982818492) (lf 12617809956) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12282159239) (lf 6641584554839210524696) (lf 12282159239) (lf 12282159239)) (node (lf 1144019871287656606) (lf 7527082324569524437036) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16577781927) (lf 666609714423037964) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 130854501072952) (lf 3424567) (lf 3424567))) (node (node (lf 29140078370853) (lf 9298239960631389061144) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551661581) (lf 9371873829932193398836) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574799) (lf 801728704534691860) (lf 69826572574799) (lf 69826572574799)) (lf 3506545))) (node (node (node (lf 9597689991) (lf 1080971124496269356) (lf 9597689991) (lf 9597689991)) (node (lf 1417385) (lf 1144037459110920220) (lf 1417385) (lf 1417385)) (node (lf 2023635) (lf 9372081002112122585152) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 107764757299268) (lf 17114783975) (lf 17114783975))) (node (node (lf 1712271) (lf 1144021520621748288) (lf 1712271) (lf 1712271)) (node (lf 31339772813353) (lf 9372080983420424912926) (lf 31339772813353) (lf 31339772813353)) (node (lf 1013431976714764448) (lf 129756533588076) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227907) (lf 1062952877293404198) (lf 3227907) (lf 3227907))) (node (node (lf 972861642219094152) (lf 9150359763266782461976) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 131952938975276) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 846767998806310924) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391821) (lf 936856487249707076) (lf 3391821) (lf 3391821))) (node (node (lf 100616656707719) (lf 1144001175226662940) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854109071898132676) (lf 138550679928886) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913796814) (lf 846770198366470164) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3539325))) (node (node (node (lf 11342520453) (lf 12214255651) (lf 11342520453) (lf 11342520453)) (node (lf 819754100241744018) (lf 6715389548831227346974) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1007691) (lf 9372026966613175435342) (lf 1007691) (lf 1007691)) (node (lf 136905708437720) (lf 1071971071261786192) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1220629) (lf 1117024659922944112) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 112161460944936) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925315) (lf 738678308946083848) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 1098971775351849002) (lf 3178773) (lf 3178773))) (node (node (lf 10478164980977407000588) (lf 9150404799263056248856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503843527) (lf 9372026947921477763116) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 12617613324) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 16376103028) (lf 3359063) (lf 3359063))) (node (node (lf 57728185999369) (lf 927836086473162780) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 9372080996614564446262) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194349) (lf 1044938477575929876) (lf 16175194349) (lf 16175194349)) (lf 864780748853870616)))) (node (node (node (node (lf 1204363) (lf 131954482479132) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 1144014369366392860) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353743) (lf 136354475212896) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389566565) (lf 1098968479770247204) (lf 8389566565) (lf 8389566565))) (node (node (lf 81000834017453136196747268) (lf 15033172035) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702859460787) (lf 9150404802561591132190) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510321741) (lf 950357387305697292) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 9002812838871671652388) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3691192343) (lf 6198817661073102192664) (lf 3691192343) (lf 3691192343)) (node (lf 4228309023) (lf 8855446054063609479208) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 1044938476770623496) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 1062952878098710578) (lf 3227941) (lf 3227941))) (node (node (lf 15100813465) (lf 8855355973274968883224) (lf 15100813465) (lf 15100813465)) (node (lf 13893214411) (lf 8265006135112823734324) (lf 13893214411) (lf 13893214411)) (node (lf 139104127590573) (lf 846774596010393614) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260771) (lf 127557308317776) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 927853678659469340) (lf 130303739076749) (lf 130303739076749)) (node (lf 778311) (lf 8855365002464456196160) (lf 778311) (lf 778311)) (node (lf 8523817079) (lf 936846589766008882) (lf 8523817079) (lf 8523817079))) (node (node (lf 13892837519) (lf 927847081589604387) (lf 13892837519) (lf 13892837519)) (node (lf 34638307680295) (lf 9371810767442782191646) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843423) (lf 1004407181514620964) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 8781695104366632828964) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31337759301641) (lf 7527028270378879615000) (lf 31337759301641) (lf 31337759301641)) (node (lf 175926223028280) (lf 9297969755648862617644) (lf 175926223028280) (lf 175926223028280)) (node (lf 8121098345) (lf 801728703997820940) (lf 8121098345) (lf 8121098345)) (node (lf 3408193) (lf 1071961172301299768) (lf 3408193) (lf 3408193))) (node (node (lf 99517413531813) (lf 9372080980121890029592) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947084) (lf 9150666023434607001652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291535) (lf 1044923084413141012) (lf 69826438291535) (lf 69826438291535)) (lf 3408249))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (node (lf 1581225) (lf 1135043453861691420) (lf 1581225) (lf 1581225)) (node (lf 1826967) (lf 9298086866831360507980) (lf 1826967) (lf 1826967)) (node (lf 2039929) (lf 130854501482606) (lf 2039929) (lf 2039929))) (node (node (lf 14027071629) (lf 1080976073842098252) (lf 14027071629) (lf 14027071629)) (node (lf 35737953558553) (lf 8264952085320225423400) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 1062972120357503038) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 104464745218086) (lf 3293443) (lf 3293443))) (node (node (lf 2080612379) (lf 7084360455804573614104) (lf 2080612379) (lf 2080612379)) (node (lf 827461) (lf 7600977387255553949740) (lf 827461) (lf 827461)) (node (lf 1117024664621465768) (lf 93467883945996) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359055) (lf 1044949475376562256) (lf 3359055) (lf 3359055))) (node (node (lf 1035920284480454790) (lf 864783491727163420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854107422429315212) (lf 8265006136212335362102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 8707664924895688933396) (lf 62129856946281) (lf 62129856946281)) (lf 3441023))) (node (node (node (lf 1138699) (lf 878307492667850806) (lf 1138699) (lf 1138699)) (node (lf 1089971177395601554) (lf 8855211861385427648542) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827037) (lf 9298240000213807661152) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 1099005863165591656) (lf 2056315) (lf 2056315))) (node (node (lf 1946361877) (lf 1144052854756982908) (lf 1946361877) (lf 1946361877)) (node (lf 106115557138605) (lf 136350717116456) (lf 106115557138605) (lf 106115557138605)) (node (lf 8929278100447367282850) (lf 87970057486344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 936852087995236394) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613777399830) (lf 112160387203096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4765294601) (lf 7527091336166825705524) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930637) (lf 107761535320076) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490135) (lf 107764890763326) (lf 3490135) (lf 3490135))) (node (node (lf 15637749927) (lf 819754091852234780) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125265038) (lf 131954281152576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177961) (lf 9002866873271107174420) (lf 16175177961) (lf 16175177961)) (lf 927831143637172248))))) (node (node (node (node (node (lf 155659) (lf 92369915805724) (lf 155659) (lf 155659)) (node (lf 15637749897) (lf 1080962874132037660) (lf 15637749897) (lf 15637749897)) (node (lf 62127843434573) (lf 123158993305676) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662515) (lf 129752305074196) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 1135014320695902262) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 7084360459103108497438) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056415) (lf 9372081028500401651824) (lf 2056415) (lf 2056415)) (node (lf 8523833451) (lf 16375873652) (lf 8523833451) (lf 8523833451))) (node (node (lf 99516071190675) (lf 810731499300290584) (lf 99516071190675) (lf 99516071190675)) (node (lf 138551351550132) (lf 8265006128515753967656) (lf 138551351550132) (lf 138551351550132)) (node (lf 7315693605) (lf 1098966279136378888) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 12617859114) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 138548666662936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7046995977) (lf 9371765743541136310324) (lf 7046995977) (lf 7046995977)) (node (lf 110016824868412175078228012) (lf 8781713105571002810380) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3539291) (lf 134153170223166) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 139651063988252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234445) (lf 16107044892) (lf 11611234445) (lf 11611234445)) (node (lf 16174948557) (lf 139654083887216) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576181) (lf 936839992696242214) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552835717) (lf 16107724912) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460773) (lf 123155906297886) (lf 134702859460773) (lf 134702859460773)) (node (lf 761885) (lf 950367282910494732) (lf 761885) (lf 761885)) (node (lf 139104664395965) (lf 855787294299766820) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671562903) (lf 7084261376612771282968) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117047) (lf 9298239969427482083368) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040927463) (lf 7674728314962298044424) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 104465550524466) (lf 3162411) (lf 3162411))) (node (node (lf 319523) (lf 9150512885654113337368) (lf 319523) (lf 319523)) (node (lf 8634004080183119200394) (lf 8855355988668131672116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855504637150434525356) (lf 855787292823371790) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342701) (lf 134154378182736) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11074183301) (lf 1134999476013858856) (lf 11074183301) (lf 11074183301)) (node (lf 4228210703) (lf 1144026463994478620) (lf 4228210703) (lf 4228210703)) (node (lf 1540295950055555094) (lf 9298167925027583557696) (lf 1540295950055555094) (lf 1540295950055555094)) (node (lf 8523800631) (lf 114359947362360) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805698701) (lf 1080969474624847936) (lf 10805698701) (lf 10805698701)) (node (lf 855784546461073558) (lf 9298086841542593069086) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457348688) (lf 950367285460631602) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443678942) (lf 846770199574429734) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1261038683667218440) (lf 9297915701458217795608) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953575613) (lf 9150404810258172526636) (lf 12953575613) (lf 12953575613)) (node (lf 136905372803303) (lf 1062937482385784844) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 15838576696) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855906) (lf 10603446300) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130305886871693) (lf 9372080995515052818484) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735783) (lf 6567779561946705330196) (lf 140203907735783) (lf 140203907735783)) (lf 3187075))) (node (node (node (lf 1677795335) (lf 1008913530995081268) (lf 1677795335) (lf 1677795335)) (node (lf 1466419) (lf 92369580261406) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 9372026965513663807564) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583224) (lf 1071961175657136190) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1712289) (lf 1135020366734786638) (lf 1712289) (lf 1712289)) (node (lf 35737953542185) (lf 100066832859176) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876163) (lf 15839420524) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 801734195918815274) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 9150395792063801491480) (lf 10671579283) (lf 10671579283)) (node (lf 125357547602052) (lf 8265069181109560524844) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040960235) (lf 9395699724) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 1071984267280367720) (lf 3539279) (lf 3539279))) (node (node (lf 57727112241189) (lf 1116985074618007580) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465414) (lf 9150503894947532996662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657386792662171752) (lf 1044916484390191124) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 107212584484888)))) (node (node (node (node (lf 1204357) (lf 1597468) (lf 1204357) (lf 1204357)) (node (lf 94569476931722) (lf 12214255644) (lf 94569476931722) (lf 94569476931722)) (node (lf 6510223437) (lf 139651667968076) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 765702107344224292) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 13087801408) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 8855247890182446678046) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728667) (lf 950340894362599432) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 6567806592340562624548) (lf 17114816755) (lf 17114816755))) (node (node (lf 98966248267922) (lf 918817891967795224) (lf 98966248267922) (lf 98966248267922)) (node (lf 1564735) (lf 8265060171711282511912) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 90169080578056) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 127554758180906) (lf 3359007) (lf 3359007))) (node (node (lf 10805829785) (lf 8265006119719660945432) (lf 10805829785) (lf 10805829785)) (node (lf 1477237857080344584) (lf 123157382692916) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 139104127639725) (lf 134149814779916) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440993) (lf 9002947964452679057476) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 10940039198) (lf 4630585349) (lf 4630585349)) (node (lf 11611185293) (lf 918839882200645660) (lf 11611185293) (lf 11611185293)) (node (lf 1728659) (lf 7600977398250670227520) (lf 1728659) (lf 1728659)) (node (lf 139104664461493) (lf 882798996190953514) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 43432789794827) (lf 16913031292) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098981675319574692) (lf 139648580960286) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101305037) (lf 116011094409236) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054572732) (lf 1062952877159186468) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12282159251) (lf 8855148807692109463576) (lf 12282159251) (lf 12282159251)) (node (lf 139650863194294) (lf 9372080988917983051816) (lf 139650863194294) (lf 139650863194294)) (node (lf 16577847527) (lf 130851011411976) (lf 16577847527) (lf 16577847527)) (node (lf 3506485) (lf 104466221613112) (lf 3506485) (lf 3506485))) (node (node (lf 1368227) (lf 9298167903037351002136) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 8265069185507607035956) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 129751902421006) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 130857722298476) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1006706695) (lf 13087637548) (lf 1006706695) (lf 1006706695)) (node (lf 7449600015) (lf 1144027563506122780) (lf 7449600015) (lf 7449600015)) (node (lf 2023641) (lf 9372026958916594040896) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 134151156957240) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026924169) (lf 1135012670153392192) (lf 14026924169) (lf 14026924169)) (node (lf 1107989974220062870) (lf 9372026940224896368670) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622460577) (lf 127557509644344) (lf 123709622460577) (lf 123709622460577)) (node (lf 9408965512754617893054) (lf 1044926379994841126) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 720660063086346376) (lf 7527046284777389129752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115624304800) (lf 112161729380396) (lf 106115624304800) (lf 106115624304800)) (node (lf 132506789388457) (lf 846766899294666764) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457353) (lf 1062953978281427006) (lf 3457353) (lf 3457353))) (node (node (lf 1368103) (lf 1080950779503951900) (lf 1368103) (lf 1368103)) (node (lf 130306960629957) (lf 123157516910646) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452495) (lf 90169885884436) (lf 140203773452495) (lf 140203773452495)) (lf 3416479))) (node (node (node (lf 11342520455) (lf 1135014320561684532) (lf 11342520455) (lf 11342520455)) (node (lf 11289920812058490978322) (lf 9297915704756752678942) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 761931) (lf 8855446074954330406990) (lf 761931) (lf 761931)) (node (lf 136905641238745) (lf 13154648132) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013707411) (lf 1144037459110920227) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 9150404808059149271080) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892547) (lf 76974940848136) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 97867943788586) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 7084369463003828371480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 843847) (lf 9150593961442522431532) (lf 843847) (lf 843847)) (node (lf 16040943819) (lf 1044938477039058956) (lf 16040943819) (lf 16040943819)) (node (lf 3473749) (lf 1099008064067895404) (lf 3473749) (lf 3473749))) (node (node (lf 31338833158153) (lf 819749693805658140) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644899552838074382) (lf 9298167919530025418806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792527921232) (lf 855787293226024980) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 112163272884252) (lf 1204359) (lf 1204359)) (node (lf 128654337392778) (lf 1080963973643681820) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085573325) (lf 138552290541646) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727597867061) (lf 855774099891798052) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887652997285959254020) (lf 13826023502) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716797751741415444) (lf 100066161770526) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9224371956932425629850) (lf 950367282642059272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1711436586065756268) (lf 801730897383931940) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677910035) (lf 1116976278524887064) (lf 1677910035) (lf 1677910035)) (node (lf 4362592287) (lf 9371864816135868874792) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 9127264264) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 1098976173398360114) (lf 3490079) (lf 3490079))) (node (node (lf 15100813471) (lf 9371810764144247308312) (lf 15100813471) (lf 15100813471)) (node (lf 5302231115) (lf 139650057355316) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091565) (lf 7010510423617259749390) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539297) (lf 129755526299716) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 918823944785068062) (lf 4630683653) (lf 4630683653)) (node (lf 15906218125) (lf 1116998268757737500) (lf 15906218125) (lf 15906218125)) (node (lf 186924762103828) (lf 9298077853035035983936) (lf 186924762103828) (lf 186924762103828)) (node (lf 1135041812513980596) (lf 11409817642) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892706443) (lf 17047249022) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 8855301933377975222302) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 14161510560) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 8707718976887310499876) (lf 2089087) (lf 2089087))) (node (node (lf 6715326495144419672198) (lf 6715371531134182948888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 139650796011678) (lf 8264952087519248678956) (lf 139650796011678) (lf 139650796011678)) (node (lf 15503777959) (lf 9002677717688710758412) (lf 15503777959) (lf 15503777959)) (node (lf 3178809) (lf 134153036005432) (lf 3178809) (lf 3178809))) (node (node (lf 88253503491431971867082756) (lf 9372026936926361485336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827939109294114947140) (lf 8855446060660679245876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 87970862792724) (lf 8523751535) (lf 8523751535)) (lf 3178869))) (node (node (node (lf 11208302727) (lf 1116987276527599660) (lf 11208302727) (lf 11208302727)) (node (lf 16174653609) (lf 1117024657037197340) (lf 16174653609) (lf 16174653609)) (node (lf 1728663) (lf 8265069198701746569292) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 114361827065936) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805682313) (lf 1008918473160097827) (lf 10805682313) (lf 10805682313)) (node (lf 31339772813337) (lf 94569274638376) (lf 31339772813337) (lf 31339772813337)) (node (lf 1013431976714698912) (lf 134154580099188) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3252619) (lf 1071960076548161574) (lf 3252619) (lf 3252619))) (node (node (lf 972865490711134344) (lf 9371720692151699734552) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1663171) (lf 136350985551916) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063144) (lf 6567806579146423091212) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440973) (lf 1044942878306795588) (lf 3440973) (lf 3440973))) (node (node (lf 127005875314855) (lf 810740295393411100) (lf 127005875314855) (lf 127005875314855)) (node (lf 8117504253868195217548) (lf 139650191573046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374734) (lf 9002776801278559600660) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 12215148598) (lf 92919001325701) (lf 92919001325701)) (node (lf 1089971177462849698) (lf 94568603549726) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 614427) (lf 9298276019115222040654) (lf 614427) (lf 614427)) (node (lf 1121531563521933528) (lf 1098992669026058320) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15944596496403) (lf 1135039060579942512) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023577) (lf 113260972589096) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925283) (lf 747685508200841224) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 11408965674) (lf 3277077) (lf 3277077))) (node (node (lf 1279072873654419468) (lf 9297978751853001097240) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13893165191) (lf 9372062976718496792620) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 7231979437793722482700) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408215) (lf 7674728344649111994430) (lf 3408215) (lf 3408215))) (node (node (lf 10920940896786378440712) (lf 1080958476085461020) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8781650092566125297862) (lf 112163071557696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 1062952876085444628) (lf 132507192074449) (lf 132507192074449)) (lf 878307490654584856)))) (node (node (node (node (lf 1335435) (lf 136352529055772) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 12885426204) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206735) (lf 138553498501216) (lf 15101206735) (lf 15101206735)) (node (lf 8389566517) (lf 11007164452) (lf 8389566517) (lf 8389566517))) (node (node (lf 9887797121271134789636) (lf 15033983072) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 99517816152213) (lf 9297978755151535980574) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389402717) (lf 116007872430092) (lf 8389402717) (lf 8389402717)) (node (lf 1711436585663037532) (lf 97867541135396) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2080563219) (lf 6346391613663047041048) (lf 2080563219) (lf 2080563219)) (node (lf 8523341879) (lf 9150593959243499175976) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 1062952875280138248) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 1071960077353467954) (lf 3309861) (lf 3309861))) (node (node (lf 123708011454617) (lf 9150503878454858579992) (lf 123708011454617) (lf 123708011454617)) (node (lf 15772262603) (lf 8855301945472603127860) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 7010564466812788293646) (lf 130307497500845) (lf 130307497500845)) (node (lf 3309923) (lf 8781713142954398154832) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221568645) (lf 918841537642201128) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1008918473160097820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 778263) (lf 9150512907644345892928) (lf 778263) (lf 778263)) (node (lf 8121147495) (lf 1044932980823097394) (lf 8121147495) (lf 8121147495))) (node (node (lf 113810124955787) (lf 927847081589628992) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855638) (lf 8855355976573503766558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 116011094556710) (lf 1827023) (lf 1827023)) (node (lf 14093884494345342271550) (lf 127554355527716) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31337759285257) (lf 7600815246673852039192) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223028280) (lf 9371756731943835041836) (lf 175926223028280) (lf 175926223028280)) (node (lf 66528037642281) (lf 87970325921804) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 12751192120) (lf 3440961) (lf 3440961))) (node (node (lf 99517145063557) (lf 756691601501437980) (lf 99517145063557) (lf 99517145063557)) (node (lf 100344827939107644646129676) (lf 9298239976024551850036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 1062937482922655764) (lf 8523735143) (lf 8523735143)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 12080144436) (lf 13356032135) (lf 13356032135)) (node (lf 16174817449) (lf 1144050653250650140) (lf 16174817449) (lf 16174817449)) (node (lf 2023623) (lf 8855446073854818779212) (lf 2023623) (lf 2023623)) (node (lf 66528440393833) (lf 134153036365940) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1712269) (lf 1135019267223158860) (lf 1712269) (lf 1712269)) (node (lf 66524816023607) (lf 8855247895680004816936) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 14966833214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8781695105466144456742) (lf 3350935) (lf 3350935))) (node (node (lf 1946378259) (lf 7527082313574408159256) (lf 1946378259) (lf 1946378259)) (node (lf 565253) (lf 8265060173910305767468) (lf 565253) (lf 565253)) (node (lf 1117024664621449384) (lf 846774595876175884) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408207) (lf 1062963873886077008) (lf 3408207) (lf 3408207))) (node (node (lf 1035927981061849222) (lf 918826688060915740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898083468) (lf 8855301946572114755638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946257) (lf 9002812830075578630164) (lf 62129856946257) (lf 62129856946257)) (lf 3473791))) (node (node (node (lf 1006739467) (lf 918841538581725238) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 9150359766565317345310) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 9372026976508780085344) (lf 1810643) (lf 1810643)) (node (lf 8523849851) (lf 15570567272) (lf 8523849851) (lf 8523849851))) (node (node (lf 3556974613) (lf 1144052856904466556) (lf 3556974613) (lf 3556974613)) (node (lf 139101174472885) (lf 138549740404776) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315726437) (lf 103364831543304) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 1044938479052324906) (lf 3490073) (lf 3490073))) (node (node (lf 10551960982613777399822) (lf 113259898847256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7047094343) (lf 7600878312461798129716) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930605) (lf 8707800028486463782924) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539287) (lf 8560226103384309628990) (lf 3539287) (lf 3539287))) (node (node (lf 128104447402121) (lf 12080021532) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092016033906830) (lf 136352327729216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177937) (lf 7674728321559367811092) (lf 16175177937) (lf 16175177937)) (lf 1008913529116033048))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107213658325020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 1116991671687872540) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223439) (lf 131955086458956) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 130851816718356) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403045515) (lf 12885426211) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 7527082316872943042590) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826971) (lf 9372081032898448162936) (lf 1826971) (lf 1826971)) (node (lf 17114833147) (lf 846768000416923684) (lf 17114833147) (lf 17114833147))) (node (node (lf 99516071190661) (lf 819738698689249304) (lf 99516071190661) (lf 99516071190661)) (node (lf 138551351550124) (lf 8855301938875533361192) (lf 138551351550124) (lf 138551351550124)) (node (lf 7852564549) (lf 10738532360) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 8707718980185845383210) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627843104910) (lf 139648178307096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7047094281) (lf 105565196386356) (lf 7047094281) (lf 7047094281)) (node (lf 139104396091627) (lf 9003074034455920082956) (lf 139104396091627) (lf 139104396091627)) (node (lf 3318163) (lf 8560226106682844512324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 756694358199435294) (lf 872488965) (lf 872488965)) (node (lf 15906218155) (lf 16643981340) (lf 15906218155) (lf 15906218155)) (node (lf 16175079633) (lf 138555109113976) (lf 16175079633) (lf 16175079633)) (node (lf 139104933028069) (lf 1044926383753330726) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918828891447050372) (lf 16644333688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460757) (lf 131951999451166) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369933) (lf 1098994316951322636) (lf 8389369933) (lf 8389369933)) (node (lf 139104127525053) (lf 882808892064038948) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893319) (lf 7526983234382605828120) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117023) (lf 9372026945722454507560) (lf 140200686117023) (lf 140200686117023)) (node (lf 16577798375) (lf 114358336749576) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 9003074055346641010738) (lf 3359023) (lf 3359023))) (node (node (lf 352291) (lf 9298086838244058185752) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 9150503893848021368884) (lf 1679437) (lf 1679437)) (node (lf 9298240007368015970476) (lf 1071960074937548814) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3285391) (lf 129757942218856) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 1135014319756378152) (lf 13221666949) (lf 13221666949)) (node (lf 7449600043) (lf 1080977167783411740) (lf 7449600043) (lf 7449600043)) (node (lf 1777875) (lf 9371954901322555981888) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 127554087092280) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171597) (lf 1080969471201927232) (lf 1171597) (lf 1171597)) (node (lf 1107989974220161190) (lf 9371954882630858309662) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348688) (lf 1044951123972915250) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1148555360443547838) (lf 93469628776486) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1261038683667202056) (lf 6641602569237720039448) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 106115691421857) (lf 9297978762848117375020) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789404841) (lf 1098966279404814348) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375433) (lf 16375513144) (lf 3375433) (lf 3375433))) (node (node (lf 8412490009117514285188) (lf 864777994168942620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323589) (lf 105565330604086) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192058063) (lf 738671706507608084) (lf 132507192058063) (lf 132507192058063)) (lf 3219847))) (node (node (node (lf 2751668233) (lf 1080971125033140276) (lf 2751668233) (lf 2751668233)) (node (lf 11289650596080848748562) (lf 7084306415907579953182) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 15101272217) (lf 9298276018015710412876) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164280) (lf 12751994942) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 936836692953890952) (lf 1080987068958376032) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 35737953542169) (lf 7084369471799921393704) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876131) (lf 16376291444) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 846774597889441834) (lf 3293449) (lf 3293449))) (node (node (lf 10671579275) (lf 9297969744653746339864) (lf 10671579275) (lf 10671579275)) (node (lf 1026932878448541828) (lf 8855364991469339918380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846266603) (lf 855787292689154060) (lf 16846266603) (lf 16846266603)) (node (lf 3375445) (lf 1099005865044639848) (lf 3375445) (lf 3375445))) (node (node (lf 31338833174537) (lf 1134999473395925020) (lf 31338833174537) (lf 31338833174537)) (node (lf 100948774286038799349235726) (lf 9298077847537477845046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312605488510992464) (lf 1062930883168108564) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 819738698689306648)))) (node (node (node (node (lf 1335429) (lf 105564055535644) (lf 1335429) (lf 1335429)) (node (lf 128654404575394) (lf 864791188308672540) (lf 128654404575394) (lf 128654404575394)) (node (lf 7583965261) (lf 123159127523406) (lf 7583965261) (lf 7583965261)) (node (lf 8121131123) (lf 801730904363253796) (lf 8121131123) (lf 8121131123))) (node (node (lf 7453250302387237781643) (lf 13691543628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 9150395795362336374814) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056395) (lf 950357387037261832) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 846770199440212004) (lf 17114816747) (lf 17114816747))) (node (node (lf 98966046916740) (lf 927825091356753944) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592311) (lf 8855355982071061905448) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 8781397851398063046664) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 129753781469226) (lf 3408159) (lf 3408159))) (node (node (lf 106113677910169) (lf 8855301930079440338968) (lf 106113677910169) (lf 106113677910169)) (node (lf 1477237857751449608) (lf 131953475846196) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 130307900154029) (lf 846766899428884494) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473761) (lf 114362363281476) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409392645) (lf 10603749406) (lf 1409392645) (lf 1409392645)) (node (lf 15906218149) (lf 927847081589604380) (lf 15906218149) (lf 15906218149)) (node (lf 7852302357) (lf 8265060184905422045248) (lf 7852302357) (lf 7852302357)) (node (lf 1135043461982863588) (lf 1044928582776586282) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2080497671) (lf 17046683683) (lf 2080497671) (lf 2080497671)) (node (lf 1098981675319574676) (lf 7527136360068471586846) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16980386013) (lf 950367283447365652) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 1071960076413943844) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10671546503) (lf 9297870665461944008728) (lf 10671546503) (lf 10671546503)) (node (lf 1144019871287656606) (lf 6715425585324827770924) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16040911047) (lf 720657313635139596) (lf 16040911047) (lf 16040911047)) (node (lf 3522869) (lf 127555966140472) (lf 3522869) (lf 3522869))) (node (node (lf 1400995) (lf 9371954879332323426328) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 9150512901047276126260) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929871) (lf 738678309751390228) (lf 62129856929871) (lf 62129856929871)) (node (lf 3457393) (lf 134156257230956) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2617319431) (lf 1008900885470511148) (lf 2617319431) (lf 2617319431)) (node (lf 1360147564766478350) (lf 1080987063388209180) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1777815) (lf 9298276011418640646208) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 1310776) (lf 17114783987) (lf 17114783987))) (node (node (lf 1319055) (lf 1135014321366990912) (lf 1319055) (lf 1319055)) (node (lf 9076653868811560468630) (lf 9298275992726942973982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013431976714764496) (lf 116011631607876) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162371) (lf 11140530214) (lf 3162371) (lf 3162371))) (node (node (lf 7969714099905612644488) (lf 7600833261072361553944) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 565315) (lf 113261241024556) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 7010501415318493364236) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539273) (lf 1071961177536184382) (lf 3539273) (lf 3539273))) (node (node (lf 3691323431) (lf 1116979577059786780) (lf 3691323431) (lf 3691323431)) (node (lf 130305886822541) (lf 131953610063926) (lf 130305886822541) (lf 130305886822541)) (node (lf 9372026984762366017742) (lf 6567806583544469602324) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3441021))) (node (node (node (lf 92919001325703) (lf 1144013272338382900) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617462112403) (lf 9371702681051725103134) (lf 100617462112403) (lf 100617462112403)) (node (lf 1007709) (lf 9150666037728258162766) (lf 1007709) (lf 1007709)) (node (lf 1121531563521933528) (lf 1044949473497514064) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013723795) (lf 1144037459110920259) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 9297978760649094119464) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892515) (lf 720657313366704136) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 103365501976618) (lf 3293453) (lf 3293453))) (node (node (lf 1279072873654468628) (lf 7527091320773662916632) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 6912860231) (lf 9371954890327439704108) (lf 6912860231) (lf 6912860231)) (node (lf 16040943787) (lf 1062952875548573708) (lf 16040943787) (lf 16040943787)) (node (lf 3490133) (lf 15839232108) (lf 3490133) (lf 3490133))) (node (node (lf 57728185999397) (lf 11543085084) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967751) (lf 9371954895824997842998) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107241) (lf 882808890990297108) (lf 132507192107241) (lf 132507192107241)) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 123158389325852) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1116992771199516700) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 139651802185806) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131109) (lf 1044925284241702948) (lf 8121131109) (lf 8121131109))) (node (node (lf 9887797121270128132100) (lf 15033172003) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915996995749) (lf 7084369466302363254814) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810525) (lf 1062965519663857672) (lf 1810525) (lf 1810525)) (node (lf 1711436586065756252) (lf 846774597486788644) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2080579607) (lf 1134990677302804504) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 8265069178910537269288) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 882808890184990728) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 11945836594) (lf 3522847) (lf 3522847))) (node (node (lf 123708011454623) (lf 7600977376260437671960) (lf 123708011454623) (lf 123708011454623)) (node (lf 7181295691) (lf 7527136372163099492404) (lf 7181295691) (lf 7181295691)) (node (lf 132507057627309) (lf 846770197963816974) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162467) (lf 130855037943876) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9463472261) (lf 927831144039825438) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 1135012667535654940) (lf 103915460010125) (lf 103915460010125)) (node (lf 186924761907220) (lf 9371864829330008408128) (lf 186924761907220) (lf 186924761907220)) (node (lf 1135043461982748852) (lf 103366039699506) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10671480967) (lf 918839888039215168) (lf 10671480967) (lf 10671480967)) (node (lf 34638441930803) (lf 9150449838557864919070) (lf 34638441930803) (lf 34638441930803)) (node (lf 1040479) (lf 950357388916310052) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 104464611000356) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 8855247897879028072492) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 81373255860236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211577) (lf 1540152) (lf 3211577) (lf 3211577))) (node (node (lf 88255274378863047984037892) (lf 9298275989428408090648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344237589254090412032012) (lf 9298167918430513791028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211023) (lf 103364831641620) (lf 7584211023) (lf 7584211023)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 1116999921515298860) (lf 11208351879) (lf 11208351879)) (node (lf 1581229) (lf 1135039055815114780) (lf 1581229) (lf 1581229)) (node (lf 1827015) (lf 8855365009061525962828) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 127555966599272) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155209) (lf 1008918473160097859) (lf 1155209) (lf 1155209)) (node (lf 66524279136309) (lf 9150359772062875484200) (lf 66524279136309) (lf 66524279136309)) (node (lf 1013431976446263456) (lf 1728700) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260675) (lf 12617826342) (lf 3260675) (lf 3260675))) (node (node (lf 972865490711117960) (lf 6715425574329711493144) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1613893) (lf 138550008840236) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 846770197829599244) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457357) (lf 1062957276816310340) (lf 3457357) (lf 3457357))) (node (node (lf 819747502366670982) (lf 819747494782369820) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8707800064226900869260) (lf 7527136373262611120182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144046262788341966) (lf 801722101290909716) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3383707))) (node (node (node (lf 11342651529) (lf 12214362166) (lf 11342651529) (lf 11342651529)) (node (lf 8929043885775664726162) (lf 7527046288075924013086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007643) (lf 9372081009808703979598) (lf 1007643) (lf 1007643)) (node (lf 136905708339416) (lf 13959954512) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1946329107) (lf 1144046259834699888) (lf 1946329107) (lf 1946329107)) (node (lf 66524279021593) (lf 123156577386536) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990851) (lf 765699906710355976) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 855787294702420010) (lf 3375385) (lf 3375385))) (node (node (lf 1302559) (lf 9371765728147973521432) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 100067638165556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 8707718963693170966540) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 8560172060188781084734) (lf 3424599) (lf 3424599))) (node (node (lf 11342766245) (lf 1116987273641295900) (lf 11342766245) (lf 11342766245)) (node (lf 8191291231262545068174) (lf 113262583201856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194345) (lf 1098981673104474132) (lf 16175194345) (lf 16175194345)) (lf 918823944382414872)))) (node (node (node (node (lf 1597579) (lf 138549404860444) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 13690830876) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948559) (lf 139653010145376) (lf 16174948559) (lf 16174948559)) (node (lf 112434676557187077582389300) (lf 91270202982438) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13758472331) (lf 16107044899) (lf 13758472331) (lf 13758472331)) (node (lf 134702322573477) (lf 105563719991326) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321693) (lf 116011094343692) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245805) (lf 103365099323428) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2080563207) (lf 6641539518842936737816) (lf 2080563207) (lf 2080563207)) (node (lf 69823216672799) (lf 9298167911833444024360) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369543845) (lf 12617580552) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 1098981675117740082) (lf 3326245) (lf 3326245))) (node (node (lf 15101075617) (lf 9298077831044803428376) (lf 15101075617) (lf 15101075617)) (node (lf 13758980235) (lf 9150449850652492824628) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 103363622928398) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178857) (lf 9003074071839315427408) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000375941) (lf 1008898686447255592) (lf 10000375941) (lf 10000375941)) (node (lf 4228210727) (lf 1080976068271767580) (lf 4228210727) (lf 4228210727)) (node (lf 974919) (lf 9298086860234290741312) (lf 974919) (lf 974919)) (node (lf 8121147447) (lf 11946688562) (lf 8121147447) (lf 8121147447))) (node (node (lf 113810124955783) (lf 1008911880586788928) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104703966975552176150) (lf 9150503881753393463326) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2089183) (lf 950367284655325222) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 129753378816036) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1261021641035644936) (lf 8264898033328603856920) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 21475369022) (lf 100067101294636) (lf 21475369022) (lf 21475369022)) (node (lf 7584161833) (lf 103364831576076) (lf 7584161833) (lf 7584161833)) (node (lf 3473729) (lf 13153894456) (lf 3473729) (lf 3473729))) (node (node (lf 125906229469349) (lf 774706000279355420) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827939109294114897932) (lf 9372026952319524274228) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735119) (lf 1071944682177413140) (lf 8523735119) (lf 8523735119)) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 13087703092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1974441) (lf 1144052852273938460) (lf 1974441) (lf 1974441)) (node (lf 1630359) (lf 9298167931624653324364) (lf 1630359) (lf 1630359)) (node (lf 66528440393785) (lf 1540256) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319049) (lf 1135019269370642508) (lf 1319049) (lf 1319049)) (node (lf 31339772715033) (lf 9150395800859894513704) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 1062965523690389572) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 127554489745446) (lf 3514795) (lf 3514795))) (node (node (lf 1946378251) (lf 7600869289869380583448) (lf 1946378251) (lf 1946378251)) (node (lf 125358017388738) (lf 8855355984270085161004) (lf 125358017388738) (lf 125358017388738)) (node (lf 7449976939) (lf 8707664920497642422284) (lf 7449976939) (lf 7449976939)) (node (lf 3440975) (lf 1071971073140834384) (lf 3440975) (lf 3440975))) (node (node (lf 1384489) (lf 927833887449874460) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 97866467393556) (lf 62129856913489) (lf 62129856913489)) (lf 3506559))) (node (node (node (lf 2885787659) (lf 1008906383028650038) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579237) (lf 9371720695450234617886) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810635) (lf 9372081019704308629600) (lf 1810635) (lf 1810635)) (node (lf 8389615731) (lf 1071986464424575084) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946329093) (lf 711652306021744664) (lf 1946329093) (lf 1946329093)) (node (lf 139101174472877) (lf 139649252048936) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852597349) (lf 936836692550746120) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 1062952877561839658) (lf 3522841) (lf 3522841))) (node (node (lf 10551960982613777367054) (lf 123155503644696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7047012361) (lf 8264961099116549947444) (lf 7047012361) (lf 7047012361)) (node (lf 62129722466349) (lf 114358605185036) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359067) (lf 114361960628286) (lf 3359067) (lf 3359067))) (node (node (lf 11342749833) (lf 864790088797028380) (lf 11342749833) (lf 11342749833)) (node (lf 1712209) (lf 138551351017536) (lf 1712209) (lf 1712209)) (node (lf 16175145169) (lf 107762072190996) (lf 16175145169) (lf 16175145169)) (lf 1080971123154092056))))) (node (node (node (node (node (lf 1106053) (lf 107214597963804) (lf 1106053) (lf 1106053)) (node (lf 10994736873683535806474) (lf 1135006070465789980) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7583965263) (lf 136353133035596) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 134150351650836) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 12886237248) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 7600869293167915466782) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728715) (lf 950336496316022792) (lf 1728715) (lf 1728715)) (node (lf 16980599027) (lf 8781397866791225835556) (lf 16980599027) (lf 16980599027))) (node (node (lf 810731505810817156) (lf 10200776728) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138551150149804) (lf 9150449844055423057960) (lf 138551150149804) (lf 138551150149804)) (node (lf 7852564517) (lf 846766899026231304) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 104465013653546) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627843072142) (lf 7527136356769936703512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1477237857751449668) (lf 112162266251316) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 132507057873101) (lf 129751768203276) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375457) (lf 8707800059272789360708) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 774708756708950046) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 16912449564) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728707) (lf 139654620758136) (lf 1728707) (lf 1728707)) (node (lf 139104933028021) (lf 11141382182) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 136350046027806) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241755165) (lf 950349691261059092) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054703836) (lf 936852087592583204) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282175639) (lf 7600770210677578252312) (lf 12282175639) (lf 12282175639)) (node (lf 140200551833759) (lf 9298275998224501112872) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638257863) (lf 8781695088973470040072) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 129754318340146) (lf 3162419) (lf 3162419))) (node (node (lf 417827) (lf 9371873814539030609944) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 9298077846437966217268) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298226494919463764140) (lf 12617629710) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375473) (lf 130857453863016) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221798021) (lf 878301994438541356) (lf 13221798021) (lf 13221798021)) (node (lf 7449436175) (lf 1117005965339246620) (lf 7449436175) (lf 7449436175)) (node (lf 1827033) (lf 9150666030031676768320) (lf 1827033) (lf 1827033)) (node (lf 17114800375) (lf 129753110380600) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805698697) (lf 1080971125838446656) (lf 10805698697) (lf 10805698697)) (node (lf 1107989974220161174) (lf 9150666011339979096094) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 193520556818524) (lf 14161510456) (lf 193520556818524) (lf 193520556818524)) (node (lf 1148555359906676926) (lf 846774597621006374) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88520954912905) (lf 6715389545532692463640) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575585) (lf 9371765739143089799212) (lf 12953575585) (lf 12953575585)) (node (lf 136904835915945) (lf 10738565132) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408201) (lf 936853188714823742) (lf 3408201) (lf 3408201))) (node (node (lf 8412526037914533249156) (lf 918821190502694940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724033677) (lf 112162400469046) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735759) (lf 846766899831537684) (lf 140203907735759) (lf 140203907735759)) (lf 3375485))) (node (node (node (lf 9740061028098481635332) (lf 1116999922052169780) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11289920813158069854242) (lf 8264898036627138740254) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 16711884953) (lf 9372062994310682837068) (lf 16711884953) (lf 16711884953)) (node (lf 1693419988264484920) (lf 936856485370658884) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3422724115) (lf 1117015865977405536) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 8264961092519480180776) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925351) (lf 720652915320127496) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 8707664936990316838954) (lf 3178765) (lf 3178765))) (node (node (lf 86871821664394) (lf 9371756720948718764056) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630279) (lf 9150512896649229615148) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 882808890453426188) (lf 15906726059) (lf 15906726059)) (node (lf 3391829) (lf 15570796648) (lf 3391829) (lf 3391829))) (node (node (lf 57728185999399) (lf 1144006672784883740) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 8265069186607118663734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657386792662171728) (lf 1098959680723943444) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 819738699561877528)))) (node (node (node (node (lf 1597573) (lf 107215269134364) (lf 1597573) (lf 1597573)) (node (lf 1053936882281627786) (lf 918834384642424860) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192781) (lf 131955220676686) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566579) (lf 90170691354660) (lf 8389566579) (lf 8389566579))) (node (node (lf 1155085) (lf 13691805772) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 9297969747952281223198) (lf 64324987297813) (lf 64324987297813)) (node (lf 1663131) (lf 116007603994632) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 7010528450110397169700) (lf 2072701) (lf 2072701))) (node (node (lf 98966248267908) (lf 1008889885857382424) (lf 98966248267908) (lf 98966248267908)) (node (lf 35738356211743) (lf 9150503887250951602216) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 130853293113386) (lf 3440927) (lf 3440927))) (node (node (lf 123705863954585) (lf 9150449835259330035736) (lf 123705863954585) (lf 123705863954585)) (node (lf 1477237857751433224) (lf 136351522422836) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 139104396091621) (lf 90169483231246) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490145) (lf 127556503011396) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 13087522846) (lf 2483134469) (lf 2483134469)) (node (lf 12684992653) (lf 1008911876090232860) (lf 12684992653) (lf 12684992653)) (node (lf 186924762103876) (lf 8855355995265201438784) (lf 186924762103876) (lf 186924762103876)) (node (lf 1135043461982863540) (lf 1062942981286101034) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5301854223) (lf 17046986878) (lf 5301854223) (lf 5301854223)) (node (lf 1098977826827436180) (lf 7600923336363444011038) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353229) (lf 1044951121959649300) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 1098981674178215972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282224791) (lf 9371657641756916432920) (lf 12282224791) (lf 12282224791)) (node (lf 139650863194270) (lf 98967589650476) (lf 139650863194270) (lf 139650863194270)) (node (lf 16040911015) (lf 6567707499954620760076) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 129754989428792) (lf 3359031) (lf 3359031))) (node (node (lf 1466531) (lf 9150666008041444212760) (lf 1466531) (lf 1466531)) (node (lf 59928820162573) (lf 9298086853637220974644) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856897103) (lf 765699907515662356) (lf 62129856897103) (lf 62129856897103)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 1008913530458210348) (lf 4764852231) (lf 4764852231)) (node (lf 12953428137) (lf 1135030259721961500) (lf 12953428137) (lf 12953428137)) (node (lf 1728711) (lf 9372062987713613070400) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 104466222415934) (lf 16577880247) (lf 16577880247))) (node (node (lf 14027071631) (lf 1144019869408149568) (lf 14027071631) (lf 14027071631)) (node (lf 35737953558581) (lf 9372062969021915398174) (lf 35737953558581) (lf 35737953558581)) (node (lf 8302034753247350751392) (lf 127557510332520) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195139) (lf 855787294433984550) (lf 3195139) (lf 3195139))) (node (node (lf 972865490711134356) (lf 8855211858086892765208) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 136905372803241) (lf 90169349013516) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375437) (lf 12752224318) (lf 3375437) (lf 3375437))) (node (node (lf 88859811120682653817520134) (lf 1134993975837704220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629901) (lf 136351656640566) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144046262788374758) (lf 765693304271880212) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3506557))) (node (node (node (lf 10268778629) (lf 1144021519816441908) (lf 10268778629) (lf 10268778629)) (node (lf 133602945179827) (lf 6641602572536254922782) (lf 133602945179827) (lf 133602945179827)) (node (lf 761883) (lf 9298239990318203011150) (lf 761883) (lf 761883)) (node (lf 136905708437736) (lf 1062963872007028816) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 7748434236364146507923) (lf 1144037463741677664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990891) (lf 81372987424776) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1044928579018096682) (lf 3326221) (lf 3326221))) (node (node (lf 1279072873654468620) (lf 8264961083723387158552) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302181895) (lf 9150666019036560490540) (lf 5302181895) (lf 5302181895)) (node (lf 16846250155) (lf 1098981672567603212) (lf 16846250155) (lf 16846250155)) (node (lf 3539285) (lf 15973449838) (lf 3539285) (lf 3539285))) (node (node (lf 57727112224777) (lf 918828887084204060) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 9298276005921082507318) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107217) (lf 936852086518841364) (lf 132507192107217) (lf 132507192107217)) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 131952334995484) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 1135007169977434140) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 131956428636256) (lf 14027448525) (lf 14027448525)) (node (lf 8121131061) (lf 1062939682751217700) (lf 8121131061) (lf 8121131061))) (node (node (lf 9887797121271134789642) (lf 15033720928) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 103915996995733) (lf 7527091324072197799966) (lf 103915996995733) (lf 103915996995733)) (node (lf 794717) (lf 950340894631034892) (lf 794717) (lf 794717)) (node (lf 1711436586065690716) (lf 8707664933691781955620) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1677910023) (lf 1143997876691763224) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956063) (lf 8855364989270316662824) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906676901) (lf 936852085713534984) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 855787295239290930) (lf 3195173) (lf 3195173))) (node (node (lf 12953329817) (lf 8265060162915189489688) (lf 12953329817) (lf 12953329817)) (node (lf 5302214667) (lf 7600923348458071916596) (lf 5302214667) (lf 5302214667)) (node (lf 139104127590605) (lf 93468018163726) (lf 139104127590605) (lf 139104127590605)) (node (lf 3228003) (lf 8707908152260916215888) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10000343173) (lf 11275624488) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884133) (lf 1144019866924613660) (lf 130304812884133) (lf 130304812884133)) (node (lf 1531287651154952212) (lf 8265069192104676802624) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 2023543) (lf 855781796473192498) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 918841539252813888) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 9298023791147809767454) (lf 31339772796967) (lf 31339772796967)) (node (lf 778271) (lf 116009483042852) (lf 778271) (lf 778271)) (node (lf 14093884496544902398014) (lf 114360215797796) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31337759301653) (lf 7084306412609045069848) (lf 31337759301653) (lf 31337759301653)) (node (lf 175926223028280) (lf 9150395803058917769260) (lf 175926223028280) (lf 175926223028280)) (node (lf 1908841) (lf 747685508469276684) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 882809985133166648) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414891845003001860) (lf 9372062965723380514840) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827885064449117683724) (lf 9371954894725486215220) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438324303) (lf 936836693356052500) (lf 69826438324303) (lf 69826438324303)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 12080021539) (lf 13355835527) (lf 13355835527)) (node (lf 1974445) (lf 1144046255204073500) (lf 1974445) (lf 1974445)) (node (lf 2023647) (lf 9150512914241415659596) (lf 2023647) (lf 2023647)) (node (lf 9372063017957968363702) (lf 129754989854828) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1319053) (lf 1008918479804039244) (lf 1319053) (lf 1319053)) (node (lf 35737953558569) (lf 98967321215016) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 1827004) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 8781505954281794551846) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 630853) (lf 139649520484396) (lf 630853) (lf 630853)) (node (lf 1117020816129425576) (lf 7010528436916257636364) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490125) (lf 13154877508) (lf 3490125) (lf 3490125))) (node (node (lf 1035927981128999074) (lf 11274616860) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8707854109071898132620) (lf 7600923349557583544374) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 846774596413046804) (lf 1974385) (lf 1974385)) (lf 3408255))) (node (node (node (lf 756688309476966532) (lf 13087719478) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1089970077883973778) (lf 7600833264370896437278) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12765696389844770045978) (lf 9150666047623862812768) (lf 12765696389844770045978) (lf 12765696389844770045978)) (node (lf 136905574121688) (lf 1071984265401319528) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 29139004497941) (lf 1135043458626453624) (lf 29139004497941) (lf 29139004497941)) (node (lf 94300641405253634983526424) (lf 131952670539816) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1990819) (lf 801728703729385480) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 882808892466692138) (lf 3408153) (lf 3408153))) (node (node (lf 10551960965571011592206) (lf 105563317338136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7047012421) (lf 7084369478396991160372) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930667) (lf 8707745985290935238668) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473751) (lf 8707746012778725933118) (lf 3473751) (lf 3473751))) (node (node (lf 11342766217) (lf 1144008871808172060) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092566125297806) (lf 123158187999296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 12617678868) (lf 16175194321) (lf 16175194321)) (lf 918841536568459288)))) (node (node (node (node (lf 1335443) (lf 138551552344092) (lf 1335443) (lf 1335443)) (node (lf 11611234469) (lf 13825064988) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353741) (lf 136355548954736) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104933028083) (lf 103365234393126) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758472325) (lf 16107462768) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573461) (lf 112160789856286) (lf 134702322573461) (lf 134702322573461)) (node (lf 761933) (lf 950363984375562252) (lf 761933) (lf 761933)) (node (lf 139105067245757) (lf 1098968476816965668) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691241495) (lf 6715326495137909162008) (lf 3691241495) (lf 3691241495)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 7047274535) (lf 7231979435594699227144) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 12617924658) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880453079192) (lf 9371864807339775852568) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15772278987) (lf 9298023803242437673012) (lf 15772278987) (lf 15772278987)) (node (lf 9298240007368016167116) (lf 855761998687174670) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3244397) (lf 129756331606096) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11074117765) (lf 1080956280485314600) (lf 11074117765) (lf 11074117765)) (node (lf 2886000655) (lf 1117004865827602460) (lf 2886000655) (lf 2886000655)) (node (lf 581655) (lf 9371873836529263165504) (lf 581655) (lf 581655)) (node (lf 8523800691) (lf 12617777208) (lf 8523800691) (lf 8523800691))) (node (node (lf 927828394254614662) (lf 1008913531800387648) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407757334) (lf 9298077834343338311710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826975) (lf 14161362986) (lf 1826975) (lf 1826975)) (node (lf 140204578889967) (lf 130852890460196) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1261038683667218452) (lf 8855193843688383250456) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 175926223028280) (lf 7527091331768779194412) (lf 175926223028280) (lf 175926223028280)) (node (lf 8121032745) (lf 936836692819181580) (lf 8121032745) (lf 8121032745)) (node (lf 3506497) (lf 15570108472) (lf 3506497) (lf 3506497))) (node (node (lf 125906229502117) (lf 810734797835190300) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871749) (lf 9298276004821570879540) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 1098966279941685268) (lf 140203907735787) (lf 140203907735787)) (lf 3506553))) (node (node (node (lf 1122313) (lf 878307492533633076) (lf 1122313) (lf 1122313)) (node (lf 1974465) (lf 6641584558137745408030) (lf 1974465) (lf 1974465)) (node (lf 2023575) (lf 9150666036628746534988) (lf 2023575) (lf 2023575)) (node (lf 66528306077753) (lf 1044939577892864062) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14027071625) (lf 1144026468625399884) (lf 14027071625) (lf 14027071625)) (node (lf 66524279136297) (lf 9297969753449839362088) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 14161576004) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 129753513033766) (lf 3547567) (lf 3547567))) (node (node (lf 2080595987) (lf 8264952076524132401176) (lf 2080595987) (lf 2080595987)) (node (lf 112163408068740) (lf 9150503889449974857772) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315742763) (lf 97865930522636) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 13960183888) (lf 3457359) (lf 3457359))) (node (node (lf 31338833174565) (lf 1008898681950502940) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028331806735) (lf 9298023804341949300790) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722695761) (lf 103364025581588) (lf 62129722695761) (lf 62129722695761)) (lf 3539327))) (node (node (node (lf 2885804043) (lf 1008913531129298998) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579221) (lf 6715425577628246376478) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056413) (lf 9298276037806919712880) (lf 2056413) (lf 2056413)) (node (lf 8389615723) (lf 15839002732) (lf 8389615723) (lf 8389615723))) (node (node (lf 3557007381) (lf 756688302966538264) (lf 3557007381) (lf 3557007381)) (node (lf 139100905971885) (lf 7527136365566029725736) (lf 139100905971885) (lf 139100905971885)) (node (lf 7047258149) (lf 1044923083607834632) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 1071960076816597034) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572064459407374) (lf 131951596797976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7047094341) (lf 9150404814656219037748) (lf 7047094341) (lf 7047094341)) (node (lf 68726792233005) (lf 8707908114877520871436) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391835) (lf 127556100358206) (lf 3391835) (lf 3391835))) (node (node (lf 15637749925) (lf 918833285130780700) (lf 15637749925) (lf 15637749925)) (node (lf 5436465229) (lf 139650862661696) (lf 5436465229) (lf 5436465229)) (node (lf 1085498367919587536) (lf 8707800032884510294036) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1135014318682636312))))))
set_option maxRecDepth 524288 in
private def p37408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc3af51318b22108c1eb512f8d0a1b12896c30d067544ae07c813ea1d312dc18e90e8a2530c647d851278c26198a892c5b10bc1448e35b90a1098d448621284d2a23f14e4333511d896a0c7c84644c38822130a88dc5290aa9446620e83f8a22f19ec84a51158956107c266510f8a92443c27c511381ee05b2888c43f027943de25a864321ed443e2c286890d4d443628881c2a21712fc190910900a2061a884c4bf064242cc81b8163004543a633d90e91f61441e24e84c6a20b1cfc3c8878f098d440e18b84b50b660cf439b87d50e161f4c0bc84410d7544062d985e8a1ff040c01150fd898e04543c981790e2b1d0c38a50fb9c7e396c1458e10a1f312ac21084cea1ef0c6c35b50f589221aaa879c7bd0e6143c624e84c721df04fc876c78b21d71ef437c50e982aa4252873d04702f143963e587c90d2d438e33d90dea1c31cdc39f87d50f221c2c3c7817908de131a86fc3112122426a821d0430fa5437625e83250306124436250b5a16a1c2a86dc68d0d1613e2852c01901491c4e38990a50679436620b839907a5435e39b833ca1ab1e443c750d3895e089e2b185ed044d43460758270a19f0c0472e50cd82da432e38086f6a193056408a903902f13f3e7e7813ea18f0c1472e50c5895a1aaa82dc54920b519de291850b0ced430e2d585e8a1833c7c758827d1e6942fe310862909f142ee32384bd0c3e189434290baa17b03e483250bb8d8642e62df85c309f142de233814ea0d312d483450b58faa1e1a859c4bf064242c60978182a15f18dc33a5069898e1e1c3ea870b0fa641a2856c46720b1417625a905ca0d712a483550ab82ca02c40c050a385ca428a854cfb5214f0cec3c790a58f221cfa851c11501f604fc37a86f70faa1f2c385876702f211bc2195099892e4262838d0710ecd42863c3909f8faa1f4a84ec4af0b221ab284dc4b50c860c4435b509981f641da84bc7871f69425625a8643063a1ada835c31720d5424e35b90918fa61f54847c737067542362d986b8a0bb126c82e903ca117190c1889074a11312e483350879faa1a52842c7cb0f91420e3e68769086542063c48fb4a0ff1db43c887cf0d2941f61c7907b8ece1d1e3e58746a0c7119c83147698f7a1da283cc4a320ef10cc7ef8fb4a0eb12d433d903d0d6e41ce3e490718f961f5a837c433027e41b63b387cb0ded41ae25a867b207a1f243e5870d0fae41a60bc84410d6d419e2319050a0cb10cc3b487bd0e0605b2831c18d0246053a830c5230d85417e34a905d898e3f567ea87c8a0b7191c25e854309f21a342df86c2a0b3049c0a750578c3e189427c50558f221c4a829c64b0ce11c063e58700a0a312b4268504f88be19c2826c66320971e3c3c887bea0930c3c7df90478676411638590438faa1cda820c1270ca60b1a81fc4bd0c8e1b1281ec67b0d2940ee0ac8fbf207305b438587d50dfd40de0b281828a670bcc0a145318a6614c423050358ada173a819c6530d8940c627984e700a60762817c50b0aa5089e28585a28423159c0418227042140b6044849287b714bc2b683db03b540ae2b3820ca04f06bc81350298a5207e480444cb8892112c265502781d60a7c3cb43cf810e083a1e1c3c3079e124a2c1c55f0b05409603e8098a04701ec04950218a1a155233bc5ed0aa919be337844b0ced407e2b185a08dd31f14374501d895e1aaa80dc3230b9d406627785ce8d9b1b3400246cf8d9e00121b2c34f079a0d9280bc1a900860a840e4501587960efc24947278f861c9a809c1430dbf1b7c37e5011891a0f5a354c6a908fe1ac2807c34f06c9403602d8460a017148c2aa4235835200fc11a81c0a01301540ec47a383aa075c00884e704251b6e36d87a28e3f1f0c38f43f18352011c28e81c680af0d4402b83f10a5a0dd2803c131059540060fa81a9200e071426e84df2001401e003800903b2139c10750058ace083a394c0e704c91b5e36b87288e671c9c3e187328dcf1c8c3734361869e011c28e8360a0070d3c023851d06c51c8e3e18722a00307641edc011041d0f561ed847d07a93ffe1ce83d69ffb1e84376c7850dd93fee0d480470a3a071238cc79f0ae31ed438c408b8ae2022c10847978c0609da369c6d30f2e136a2d4c56d041d16962d284df0b513fe63ea870a9fef143c2a84ff588861c3c3de87749fe7180c14e863092670bc416d82f312653fc616f82f512d53fbe20685391f2d2b5629e8ad49fdb2c8c3088b209fd7021c2b382129fd318e4333874b867e1eec3de873a899712e426586c3091a0fca2adc7af0e9515662ad84dd0ab13f9e25c846309a1328625c841307320fd264fcc9f194211827f2c56f041d3f8e7e381891fc305940114fdf8f123f763e587669fb7128c218816b1fb31da43de87029faf1c047eac7cb0f111d861c983b48dbb1b743b0443b888210ec35b4fd387320f427e8c60704ed17562b682128ba7175427385d29f9f1c2c3ea86f49f9b194c1974fcb88ce054a7e4c6b702ab1c4c3c887dc82970554226814a9f8f04a40b181889f8b14342a84fc38b123f062cb84f89f7f12dc0ac8fb89f7b162c2cc84f89f770b843314fb9861e3ec27dbc5dd0bb63d82234c46908653ed62588497098d3ece7da8fb317ba0b4c5ce4fb5931e25c416789629f670b9416c8b7e9f63047c0bc4faf81d609d20dac1a10369) (ReplayFast.packedGroup 6 0x43a23a4c7ab0e91484e3e787578f221d5a905c4a9241548463b687cea41f182c3375115897244523a3c7470ea148360938150a4171a5407f9082a37f073476a478f8c8e19c433a862120b51be683d8386898f12c4263878f0f161e443de87bf0df246fa883c4b1220d48268a18664816302c405a8022a2bf12a48af51bf85ea019429f91be8e171f543859128a40f12a48d852058962131a901c159225147b616f863d0cc5479e18f8fc8a38f063c0a751a78c7219ec254861316c71f2434a484d8f72198237dd1ed0df621342318b4e909b213434286fb207e0c2c8d38b4915a62d8c4a480f9066e1cec3de86f923cd1bee8d386fb1692471c5695201896e04540bc51c7a38e2d4c5a889490a760d0439d91ff8f7a1eec37c8667088244aa3d6c4bd0e761cf43de87af0f761eb433385e90c6e16ac36151eda34e21343428b4915a647b481f830b12920bbc8b851fb81f2253a8f8c4052375469e5a491a708ce11948f88b4ea3eb10442f4510d835244328d3c84d23ea2d2456986850c8e40fc18584a3234e2d3c8cc91df14e6182c313815923622cba8d3cfb50f1e1e4439f91a723c22cba8fcc53b238147d65a4884d23e212f48fc8b4ea3e32b4c8f6d1ed05e22d4a8f6c4b1231a441a426cb49109a2b4c4a482ef06821cec3de86f901f2479e0328144909b21348f38465169d479e4268b4f097247e28bfc0f1029d440629f8666909b2d24569884d08ce479a426cb490df62b4c42682f105ae0b8c5a98b57167a440459746898d121a1c27c510196a23ed43c787910f62189c32586730a6e1044880484d96922d5c8bf8fb48dfb120424886ae8df72b4c5a486fd0df6119c231884d169d47a63de8748a0cf43b40a246fd8dfa1bec3428647097a1b0c2e185bf1092212c82b86709a1b163c8fd4b6b8df21ef439d833a8dfb2d2437e8ad3109a47c25b1c2d705de34348f18946909b12c44a482ef00ca441c3c587bd0df203e40a246fd8df62d2456986fd169e1d3625c819920cd1bf624e84b116ae131c3c787910e7e45f416b82e3167a478c59746fb95a62d248f686fb0d0a112c22386c323d221348e385c7109225244258b4d00ca47d407c8369169605141ff83570dfa0e243a1874c909b1a1422584470d86171c2d5846516d621344278b630a7e12cc1b491f516b60ffc1c9835707c61d141c351f58d0a12bc8fa47098e861c2237dd1ff238e2d4c5ab89490c72019429f86670f7e03e43c886fb028947fe23291e7169d47f62569120a37f46fc0a151fb8b0a13e28fcc19920a147de152814ea3eb164484e86a7060247ce311862b217147b65698b4923da47c65a791c9897212b48e447d38faa12d43e986b6a3df12e482851eda3ce47a634291e8a3d70b5c89651e9897a12c45a982f1220e14fc3c3878f0faa1e4438587bf0cce475c31b8441167a1b14819830b14e605640bc51e789622d4c5ab82f1220e14fc31c91e5a096199a8f1c64b23c3189c33851df88ce19c2846c4b5211947763258674a3b7189c33751218972064c89051d9897a171c36186c70ca60ca28ebc2df23ab18f43335033897e0c9c81951d3897e171c05c86c308b644623a2c7590e89474604f8022a39f03dc25191cd8c2e41ba8e5c4b92393109426651c785e20bbc4a851c58946470e07c906ea38312dc19f87370e761f543de870b0f7605e48dfc4410ccd46f638087388e631c3c3de873122e53e3e1ab8f8ea3770da41c651b98f761eae3de87aaa1a7434c3545065894641928dbc2d7067d46d60d482aaa36719d42938460a36303fc83251af8c8e19c28d6c357070d46ae07f816ca33f0aac8cf82ac8db300143c286d8a35312740ac90fd896e43f28d3c2e3067516a60d685a8a34b045409f4fb1896e0c747d851a383e2342a8d0c0f10865467e02181c4a25312dc894476d8f221db28cec5591cf5343617782e3128934266938d0903c634323acc7d50eb1465e25a8639232d40160d69004a3370c6c8b95199895a452625c818f2291465e2d985e90d76465684f87a6a32711d4236816ca32343ac39d518f81fe185c2518432a31b1e4c8c5c741068146262f491878f5e1eb2827c44d209d461625785910d4d460e08c90f0a30312bc3535171896245c28bfc78f0f221cfc8bec315067d45ee078917982ae05b28bbc123097e062c0c08153029e02c40819140a2eb0bc419f5173839a0afa8b8d0a7220d45be08c82bd03d2050a8b6c4af0d5d45ae07c816ca2d3045418990e7896e439a3e4c663058b0b143e45167a10a1ce28b2c4a901ee444c865813e9f9312d47e45163886645868a18662a12712d4849515f81f2453a8aec61320bd456e1cc8492a2b30e642c883d6a09b3ed430b904ca2af0b9c19d51238962126c33d91228ecf12843b3515581fe128c30b9064858b1f2c3dc42c38586117c16251538e0e1e443e747678cf618e430887669f933f240bc51518ca644be25e912ea29f1844219514d8952184485e514b8972452623284d0a28f410c19e50b1890211e48585145897244823b3c4330ece1db43e587910f721f5c3e786610d6a176434851439fba1ee28a0c06f00d2008a89fc6170cc541d631c9074a0bf12c424d905ea27b0d5c217472f8faa1cba89dc7b90cc544e684f87b68ee31f543b88442a26f193432884f8a26b11d484a47418e861d02899c7db0ebf)) (q (ReplayFast.packedGroup 6 0x1aea83ec357093e41f421853078c1610ca982c041201d4c0e9088690a60312d408c86430ee61f7435a52ff88be060a97ec54f0cdd495692a8432a2230e3c1c6842d22214bee305842ea5f3128407d861b08654bde0978653064e0b1a97ac48d07b14bce04783d8a5e3194c19386caa5df0ee43aa8704a5bf19ec31c92dea5db1f6408c8774a5d7182c33852e98ebe1c42973c0fb20dd4b963448492a343182c8d052e385da04fc970c4410cc54b7e2d886b4a5bb12341eb92db87a201041b152d9895a133296bc47307694b568368144a5a7463c30b91608c13193c1378608a5a30f8c967c4710d6944d67fc909f226a3ec21cfc39f0b820fca966c4730775469e17691a6a59719ec964c6390d694b1e00c8106a58b14347e292c389d218b2960d07b085d49fe095927ea57f021c2d452bd885a198295dc6390d6d4ae62de86baa3ab0b848ea52b786ae4a8a95ac63922454ace1b483e4a56300ec1af52af8a261682040c0810149438609890e0a55b41540be52ab88c61332954c31f23514a9e08a815902ed4a9633d8690a547125c3088fb525433f7c217529f893a48140ac87871ff205da94ec6b5088204f2899d13307c54a6e1ab843107664a663aa876aa52f125c30b926ca52b0f9c89986b8a52710c47ee92918f12131237cc49f06ae1be4218528f87c6178436ec6dd0f611d1e1c3874707654a360748180a51704a401152898c724a1e33d86b6a50b464c34a4e6986ae39a2941c7cd0d294a063ba8379086149fe13680eea4fb450c217527b87320fca93cc5ab014e49de1b483e6a4eb12b426946358b6a0f9a317c63509c218ba89dc611094210cc8378fdd088244ea939c46309a949c61c983e4a4df125c308926d898a3f7c219526b825203ba934c7710ec9499e1858188a4cb1a143635263894e03e4895835722dd498636c877ea4bf480482a87dd24bb16cc35d47798cba1de292dc6530d8949661be8770a4af17641f15255a0da04f2929c0c700e21eba803c1d1200d492e9258660a3cf18e433d91e6a4a314e41c7524f808e14740e4524da09609aa925c43d070d492629c8668a48f171c922c6850d85490e1c983e2a483127426251d988e21a5a8e9d109012946c61cc83f4a33716cc18d86baa2df41b4218511989561332889c5b107c5443e33d911ca217143c1ae51098da21baa882c71b0dda026a878c64b0ce51b3e36786e2a1c304ac01150c9880615e485ec3b307c61d643a750a385ba45ba83bc543221d40ae233878e9fe3474c8ec4fe3894646c23eac12f22111f2e097910a8f8b12c487847c3896243823dec4b721911eee25190bc8f6b12c488247af897e3f8a3d2c64323351e8e24b90768f3712dc85147998952444a3cac4bb22311e46254903c8f0b06ac8154743835a1e8a394c1ad20550f6e0d683da8d7b0bc47f844c9834e1ca2106c1ab041905ee25b817a84d712c42644269834e09a2133c1a704cd09960d3826a840f069c13241a5834a081a1f2c4b307c91ade25a86b682ff12dc0bf4177896e05da0bec4b702f91ae625a86b88d6b12d435a43eb896a1af21f4c4b307d50f9e25983e887c712cc1f141b789660f9a0d0c1a1036d06ce0d081b28e5b1d0c39647738f221dca383c7910e0d1b463da86d08d9f1f1436747178f8a1c5a3aac7af0ea91dd63de87748e431ef439047838f7a1eea3bbc7cb0eed1d463e587508ef71f543bd47258faa1c92372c7850dc91bce3d286f28f031f0c3c046cd8f861b3226dc79909b51e063ca84da8eff1e6c26d44778f0611da3bec78108ed1dee3be84768eef1dfc23b44438eee110a3bcc77b08851dd63ba84428ee71de422146d58ee6110a002c6d500091b463688004839f068c0e744c38962130a91fc11f02f312dc0bc44c58962131291ec01904ed48ee09181828d7712d435d4fbb8c7a3eea7dcc4b71f71418625e9060a1f312e487c51dd88ce477281bc4bf206d48e60ce9144a1a306bc8685051897a41421e7c1ad079d40260d590089fd706b47f54ff38a363fca3cbc1af0f2d3f960d68fe49fa306bc7e845d5835a17520e4c1a90391071e0d481c686bb0d3c1ae4363869e0d8a304c4290c1103be21580ee838706a40e141c5835207120e0c1a90381076e0d581da841706b410544d38972134a268c4b909a1133e25c84ce899b12e426641d9835607620ebc1ab03ad07560d581d487470d4c1d1435f869e0d7a1fac4bb07e9135625c84d486eb0d441ba4213835a084a91bc1ad0419083e0d6820e87ef12ec1fb43f389760fca1fcc4bb07f10fee25d83fa8d9712f436546c3897a1b0a363c4bd0d8d09de0d7827684f306bc13c4275835e09d2138c1af04e109ce0d782729f5f06bc7d75235824e3f2a0c3c4bf030d060625f8180830712fc0c14185897e0612362c4bd0d891b2625e86c8a4671a1481f523186464542108c1ad042140a60d59028811706b40455001843e40027e3c4bf1f8d48be29b866ea45b1a3434585c320b642fc3374189897e0622915c5791cfd48a61cc83d6a44f404c3c95225a156008a911d1390cc5488619390b0a43f046415f50618ca2418290ec6852065473607d91cc8b0b161489b46b18b1e18ac358521b8636448a90cc28d051e3a72855c4bf2155485e16e811920dd48561aa857507a9482e30d920aa30712c416e9182a40f186c90347ab82b2) (q (ReplayFast.packedGroup 6 0x14bc9a0416982d211bc0b95485836e11ac262548389321312a40c325016151fe24c840f098951f627584f10ba14f9e2a893a989be1742926c11f0c7a0c749f38b39a752481215ec6c5061646a20d3c411249a447a0d1c1a3034e0af2598cb390af615e45984b39974e15f459c547b89361312a3cc47107c51d5e1c985b107721d5c35a460784e6181c30286c4a273198c89c86b4a8ef0e84011547587f20fdc22e848f031151ce2738550a26716f41b4839322660faa058d4610161110e3af8442816302c47f0d461030e06140968fe0a80f00fca0350eda1da44aaa38c15927823ed23b0c357092e1d843a89290a8df12341e8546d810e1752a35cff9240551a61e8848d23094e669cc923ea8cf3eec8259106a8cb0dcc05b83f4a8c713bc31851238c86448aa30c1630252060aa2fc61b0f4549ae0b1926a858b198c162869aa8bb0c647e74fc18ac63f02a2dc4af0b3a1ab2a2cc1630925515e08c87c4a8ab0e4c0db54538106084aa28c5930d59513e07f8df4a0df03ec837544d891a1b1a1bbc377085d512e2d886baa893046408a8a7ea71f44bc342864d0d564e3c356528b825a4a2a889c40d07260da48895257881a0e4c92b929aa85712aca15544797de186c5bf4fcf81f205647e754458836134aa21c62f1c0d510631e8639143150fe97f84d1287b112c22690dc8ee71dcc33352ff890211fc19292ff28770c9436254398b561b0aa1bc61122c14f8e25593e2a86b1844741543388361742904d209086550c607c8dc0a85f14e473d51c3894604648e1542d82b24802a15c42109a550a61ab8e6aa2c34584217526986d249a29dac0fb2769509e27785a2a76f02bc9db817ea84b16c49805299893e0d5c94c506f894241ba7e7c11f1f9e48fa83fd07f0865508e31e93e48e571a34365429188661cac14854218ae21baaa0fc57f0d2d507622684d0a83713a431854198086505e28d81c8a82b10d49cec31f1525199629c9196886b0c6418d8aaa828310d43b2876f1fba1dc436f87b902820df43324469822a3f3c900443588d210d4a0a81410dea1b7c3b887c1273950561bc83830ee21edc332541388da4812a08c643281f1aec850d0a10989149e293852508c1503624b8432a817103483e53c78a1a4f1aa04cf711e3e0a1475853dda7ba1312a03c51704720722a02c0b90301500e24b9162a803046409f53ff8c724f929fec617093e458a9fdc35708614fe6908903c9eef15fc1ab8f76a44719ec91186b6a7ef198c9fad04b09894fce3c190eb0cce110409f53f18012083a9f7c7cd0d314fb62bf8f6aa76b12849da53eb86ae4dc29f4c41909a54f9e237846d1f914f9630884a122c51cae3b6872aa7c7107c26953e18f860cea9d5c0f727554b76256841f0b224b7484e4fd38b223f4a9efd0eb22554f763e98786a7b7150c3374fdf9fbe463a840c7012101043e257859107a1042e087800b02154f6607c87c4a7af4c841f353d58c22198a9e9c25f16a14ed608c861b276948b632386c5245a1b229e8c63924bf0c7c92f53bf969206749df53cf88c6414a9e6cfb120aa1f7418e864324b94f2e07f861705aa458a9e4c0f705da1f12702c5b31c094f1e28586a8a78b14dc2f553bb92923f749dd53b981f24ee29e1c67b24154efe9df8b49032229ca9dfd3bf13d94f063858786a77f25245a793bd81f24d9e2519366a777457c5a953b985c244ea9dbd2e907cd4ed6169906ea76711f426653b185da41329d7c2fb2747189c9d186a8a75b180c31853ab85a604fa9d4d1350f0d4e9e39786f4a74b10541fb53a38bf219ba9d0c35309254e7e0578176a73b0ddc332539b8b8e0fca9ccd0b51f69486e321921aa72f192c8d783230cea1b143648629272b148c86d50f78cf643da9c9c6c50d9246bc33a868d0d16148c28684f8a723436c361538f8a2618c29c6d09f221d4e2e17a93898a7619a29c3c57913dd4e160e2800703b14e0e2e585c909f14e0607f86f88ec71b0c36285ab06161d8c1f340bb82ca02ec0c0537f8a7218e425a839306d216c41f187bf0eb93ec60ac8fb0a6fb169472b537b82b205e29bcc37508c14dde2bc937586ae3e4a9b9c0ff1bed4a66217929907794dc624f8761253210ba3abc7570fb94dbe2179361a286198236ad0850da94b463ae87d925a11efe8f48775071a04449b047638ec61c540bd47738ee61efa9b6c11f222e190c3ba87d8a63b4c740bb536b9ff205ea9b4c51906b94d9e9ab93659fae48129b1c0f102a14d8602f8152a6bf038c1fb535d824e054a942c701210a4a129adc47107714d663c191e924954d5e0ac816c8b0b163c2c253558896117c0a6535380820d7a9a8c45f029d4d3e24783d6a69b153c8ed534b86d2490a9a4c54f0ce94d1e24b840b06ae4a4a9a2c0b700454d0e1b1851507ad4d0602a81daa67f14fc8eb533da5ea1aba7e9c4151fa51e7632386748a831e742a0533b81521b3299cc37f0706349299bd0b509894cd68308554a66701d40a553318d0a4cbe32386c2a65b01d40a9532b889211740a853298c864a1a993c54d09f14c9623381508c6b0da431a532388be054a990c75f0f194c7e0918152a63b10fc1f2531b8802490a98cc30b0d894c5e18585ab0d954c5628593138ac6168a988c4ab1fcd43b68769240a61f116c1fd530d82320b84895530b864e060a984c75f0fb6) (ReplayFast.packedGroup 6 0x529e2da8409036d5296232819b029d09d63018274a947102c2028c54a92f158c2cf54919b82386c1448e4ca91f0d5c2068f86a5cb12bc97253098a1e00ec1b151398a16144c33650a1880a1312042c0e9010a008a6adc43f098a42d40bc4d49825e0c840c8818690a310242d890a10d6a10f4262932107c5213e2d891130c864c22423c41127b91c2e29c8818857318e489c41bd84be44bc32692330e16523c6ad82b90d0a1ab425784ad037a18dc918825904aa125400784f10042007427180a5038a083c13c8d4910a221544238ad3271e213aa47d48f095e356c15c84e309e2524412a85a2a30703e48c15495832e0d2aa48c6850be21b1aa47c6850e1612f46ad82b906a644bc2288493004200741a5819102cd521e8c3878c9ab70954424825f035a1c2c0d784f30352007c00d84e5037a44bc328845108be1a1436384bd1ab6521c35685a301ae523aa43c00d003612bc0524d4b8a2a14643544ae98a722782396c53915b50ae615c870b0e5a0d2a56acad30a7e2b545b74607806e01da15cc2b909be1c2c897865108b61a1436386070b0a144c355847d15d2352a6adce951dca085c6ad4d4b8e16181c28b8d4b27a7525c7584efd9d4e085c6b44d658562355607582789a971a1410a8ee70d8d181e10a84df037a1c2c34286c724621ab4354847d0c56146c6a58ee70c0e35226a5d12f0ca2116c34286c704be2ba67e085d0857306f4385912f0d0a1b1c91991370ac615b435482b90696035c396889f913e2ba46aa82191a952ba610d9490913f35b475582171df91cb619a8255032e4efa15ccff31e3d0a4e10d8f5a837b44bc9188259057248cc34286c7225e194439682591aca06f41498839114e17c457488a28527098c38586850d8e44bc396825904aa158ca438293113e0aaa7e0c0c501b60fd244fc70b24661a14363912f0ca21cb412c8d6504aa158c0de82930c5644dc41b88a5113e17c42d1489fa13a2ba444f4e99801200640844761800e004c084472d837a1a14385829304aa44bc363923324621ab43548495095a12bc315860b0ca2193431b825905721cb4768825f0aa61d842be8af1180e2ba629d8edc8ec3301451188a3113e305c0489383181e10043b0472d84b22cf45698b5316962d3c16f93d3081e4fda15cc65103ad06f6342870b05260954897864d0d8e48cc9188ae9057206f4354862b0e5a3a6432882b904b2154c5718bcf179a14ec11e8f0a9e9321cc43b9136837b44bc32886850d8e48cc0de82591ac906f634286c70ac62ba415c870b05260954131912f0ca219349188f4904b606f42d1887310ee3f027a4d12f15d21c2c91992311ece0ae4571887310ee2f3c2c2853b179935962f6902e95d32ba46b286850d8e1c2c8978651246617c47a44d6595d209549188d6504b22b4c0e68b3c9acb44bc34286c704aa1c2c35682930d5218ac74c84af0ca219349198d651e96528c052801b2929528e385912f0ca2193434286c724660034a4ad0b91e930964a4a8f489e97007400780a49d3306b42b68e99041d35967a58ef504363592574c70b246648c412c825f1e560adc0f38ae90a722baa0dec1bd0c560aaaa50c53911cd527e0b38492a90f145ca4381c4a937145c0e24ed98ada514a74cc01d226d0a4e12f82591db21254149912f0c6e48c4a4f949b1d3209545a8549f852648cc12a8b52a93748cc89786510e163b6425684950c6e48c4a4d949f05aa0bac571549fa92a3cb2a4ec18d0305526e5ba8b8f171a2b5c5c5938f85be3a2a149c70b24660a4c9c7549988261332a4bcd71042e3c0aa49c19b23dd4f2e28d81c29d334f2c29d8ad68527125474c870b225e194431b92332462096412f81d7292652547b393cb179a288c57b82d50362185c14953cb8a762b8c9e589d6a92b4f1c2a9549396ea46fc56b5491843a3a3274cd23324622f3c10a870b225e194491992311d32289476c84af180e024412c8af903ae06c40e68e851aa24fd601f81c09db31c2c919938e9d3348cc5c74e97a66e05da385c3490e15375638081688e5b21cc43b90b88527463c07f876f0e5a0a4a385c2591baa3a5c38582fd05f61a1436392311dce2dd474c82352916351c73f821b1c653a6657181b105d63a82709c27d1c3537563859491225e112c17d845f24623a649fa8f3b056e37547098ed8a7eb0ad47264e99a92244bc32892311d3147969fa86669d33075c7898ed9056e3a62789c2b9056a3b32773c56d246d3a6679d82b91d9901b6039806d00453a5e38582fd05f648c45978b3d05aa3932745c53b23ca4812709c1f702a51c2e91982fb24621a14363912f08be1c2c5c78bcf030e05cc5bf825915f12dfe16881cd1c391c2e918923305f65244897844b23de30645538e13154e3a2c720870b12e22dfc50a827f093a1ef2385ce410e1609fc5c74e8b954e0c645e74e1388be112c0a780f10e162f3a6aece4104fa384a6a9c1fd03811c2e512849d02b24d5c38586fe9a93354c6a48219042e35726a4ce97043635226a9cee71d1608746a94e93803204326eacdd505da0b845ba4dd592ae0b544b44dc39baa3a4c74c828d1b853a4e14582891bb537567898dd5051e3a4aa48d23105f6181c71e548f8ac60f0c0b38187291b02e42e852098c2e4822a45c5170385522601e810ca90f00340079136a683129c048817082e7)))) (q (q (ReplayFast.packedGroup 6 0x16429855c38f6e509e84f919a88d71384a1343bd8afa39fa1dbc3b708d60ef2ae0c7830cd156fe2d28e7eab7b139c2cf55bb80ca34725b8c57f16e156e6225844d058d567e226844b0592556cacf55218cf65482adbc32324b556d626f84ef0c5956ce28d822b08ad56c616182cb025609daad7c67b184556b632986c8aa43548494455ab888e124aad4c6132b25520e2009482ab4f145c0e455878c720c7cac355a58afe1a4a290c51b038d136e18f8c1c857f10741fb426585760afc132852109b5568e34286aca7fb0bb49fe55a18a7e127c1ab927cab3f0744011559d8f8e427c88b559b8c5e379aaccc61712c9565e191834aa54b18442bf92a4ab2b0c2c0de5593a40a1e2c3c190eb25c5564605c8184ab1f05dc05383faa7bb19ec9ee43a7a10a3f742528611085e0e9c96052a188160d5c95084c4a39b0bb48e643a7874e1a42a31c4df28c556360d482a8ab17185c219558981e25522ac3d4f70d6d1efe29c87beab0b0c3c5e954c5a98a2aaaac1d0852b03184c34a557f8b6a55ec36e85e6a39b4ff422091ccaafb18e4a76c5b3062a53b2abdc5b528a955e68b3833ca87318dca1c4fe9862e3fa2abbd2e907c955be18b908fa11e3e767fc909f2add37fe7ce8dff085a3e1a9adc69708da4d6a847c2f3211d473624f91ccaaeb18e4ab9c317067e439c39b84750fa555c62bc8692aadf0c5cab6d2bb08ea4802ab5cff9213e05ec23a92baaad34584ab482d50a722f6aab4c49f06ae185c9b745458a8a152c86d55678c7a18e45f055658c22185c5cf556386a2109c23055618afa179a574c53f15d1557e26f84e70aad4d462259350aabb049402e555b835e06ac16455598a1e403a960c49f0eed1b5e96083868c1b1854306826509b71b5c26d5557881a14e483e527da4fa19a2996c1272659555615882a90c0609e28b0c49f06ae185c8b0541d830a061c240941ca6b3100c1c985790a724d62947c5790a7210341c98369251d554e2528357286d4ff607d93fca6b31294308835726b21d4c1d955518892133aaa7c5b10806179aaa6c4b50ee1552e20d84cf089211341fa848f0301552624f93faa99f06aca674719843a1c627a4c6531e91551e24e8b38a71f18f49c7506f8c3641ba9d5c119275554062b39500a9970c44a6554a38822528a8cdc643233549b624b926ca96f0a34a5b539da73a1acc21a5357893a4d5a835c15920d5549e25e9526aa8b0beca9255438cf6426aa4cc4ab29315276091949c9aa700e46a95541810e082aa9fc463235d4c2e097930a8f0b08943c2553d844a1ca23b3c4b50ecd4a4e24b9292a9271194a49543f832a50faa0cc2a7283154ee25692aaaa73049ca52553785b64122a9ac5b128f21ae2a99c0ff26cd54c633d831720d154be389817aa8ef0fe41fb837328ed17ae26184110f1a461c2f546518ca2193486d90b90d8d54b6202952b86d20f8a3e4c6390f9240f285ec393217943261c984a52191482e9038475241554a60c5812302a642ac8a054a9872652a2a93c42706a2119c3238460aa4b189c354486b8c2e1844435552380ea155283fc61b20fd54863eb90850d211d5e2018756aa331f5c743d0852079349e1a984f106a213ac20d95189a130d3c1a984ab08420f420f4cd271a1207a40f78e86aa3f191ca5c551da4221a4aa8dc67b115554662e783f2aa2f370c6f3827d1b9154562e783fa9db707f40e24eb989221ab2693cd271db6078475c54a1a942239277ecefd1df151f6a3e932eaa2711040bc55118846043aa82c4bd084e0d443299504821f0d3c1a9810eaa1f10741a98351273554362c982ff0d51542e0ff919eaa1307fc22c550788ce109c1a8864b2a0b049c2305503825e0b2aa80c2250b4553fe07f84a3207553f6313949788ce46ba798cf1b1e6209f475653b186ae237a3a4c7490bd50e8631c93b0816702cc1d083f48acb525c2cf85650d85495e1b484a706ae03e421886f90eca1d6492b530389424c0c21953278a8e4c9a9c9c5230ad213e234dc4630c8e4e4a349c69308da1a6aa7dc57b0bcd53e62329050a99b0564a6650b5898a42d40bd52b98e2a1f7c95c54f788da11d487e54f58e2a1f7c35c54f386c60f421b2c0410a2a0d92a78c43517a54e1629481f50a224e12a77c1ff038932e61059237001232e2a76c33f20861aea66dc335097a12fc1978cdaa93706b410784f10045336600680a4807f00fca4d4cb989be071264fc083041511662888457807e071222accb908aa115c22c844719b2327aa75c52903ad53a6008820ea9cf144410094e580720712372c71b0dca019aa71c4e70b45336610e8cd8a9c30b041575415897a12fc21a941517a5537e29781d6a9bb01540ea54db863e2ffaa6cc55d0b01533e29494ce80a7014c0ec54d780a60752a6ac05329a714a40ec404b8096019a1f5c15507d5534618f8afca98b0c5c1888a9299b7531466d4093a842024aa67c1d9002e13e2a66c67b20d1532e18e8a9ca9930cbc16354c783ee014c29781d8a98b12f425f94c3862a53061898aaa839f01340e75415897a12fca0a458d8b1a13e2a5fc159093a05aaa5ec6750ce2150c85f54bb8a5e4022a5cc4670ce952de1448eaea96b0c7c53954b380b601541fa47198a0652c438c8580a96300bc0da54af81c21352a56c465033243e2a55c5bd0d7152a61b4840507c9) (ReplayFast.packedGroup 6 0x14fc58244c795de131c4bb567b85aa0bac57356798a7e2c62b3bc4e70b4159ce2088405181d22462028890ace31f64b37c7830cc1597e175965eac5713940d484f72c5559b694490712cc159a65988e7eab43128483f415f8942057a9fdc7cf21fb4354261460d893643f21b5c49f023e18f425b853f2b424cfc3b987b70f720dac397909f1fba0aec95d93fb0d061832b29c611249558ae31682aea6870cf48de816e86630cc472050a7822a047c4b94005aca60012823c35714812d161ab8c0895db504c95d47b3a6860f4a05bd1bd0679001605b80051c9a0bc416d87b32c562bb450b8313208e09445a2504782b20cf439c8701295a3ee45f2407380e604140a547b39c9a0bcc17880b7000a260c232935d00ea2bea3c0c7810f653ee6253809102dd02de0028c1b016e3ee4002966902b2441c3c387891ff21c047df831302f6029c82382f115da02bc5f48075266603c4a5f9347011e2f9420b80e4a08f59a418991709f730c4c002962b208e58ac853920508de48047dc8972816f0014b3680b7185158de1ad8430816f59a488387891fba1e1c7fc849d02b258dc09386532ab60014455831302f639341788afb015e304c999932d01e20414081844927f602dc6048417016559b6b3480052cde260ab34ca27000b0014b29c6b3062e399419a8175065d582621183d4aa6f582419d4005800a59b4b2996712a6e2f2ab29d66d2cd20014b298e4d0c220bc458f8a5102b259dc8325653acd258dcb3680052ce212a4b3980f12ca61c0c3b4914eace759cc178933315e959ce0ac8e3f2ce60c2c873833b0e761e0c30892e0ace7410414c9672ace359b4b384ffd9ffa1602b3bc0f1266559d62718022ace71844725566f862646a2b34d6692cde59c417996512c7b58f43c95671800a2882b37d62f2cd359a4b36d6512cd71e4c3a09644acd300144be5215a42a1a4aaf1c399082e0f5a8b4ce831cf6197c7264b7185b639320d1c57916e100168b481352c6e09ec0d195e3000a282c2329059020a4f8c1af94291439578e0d19169026a58dc13d8005141611949ae905901e2288caf194ad1439578e02f95568347068c8b495c188ca58ca0d1d169295a05648b484650c22419407890592a6e4ccc0d195e30af21a4c57187cd05e214ecae055e3aa6e2f1a0d1d5371799001630884a1096e18f416d830f023e57bca1b93e50f6e0d340198ff90e5e1dc47dc817d034600128b4d1692bc645a4308906b120d45a6a159168a31716d48c55169a2d22614b178a28accf15ec3495169a2d258161798e4cabc30d5caf0934aa2d3241c0ac91692c0a25e2389c71302f1581672682f32cce581222dc4cb0b8e106423e847f07e6116c3615667884a58cc73a84d3089611fc36185c72c0f0ffc4bd535b8e0a1c243aa87d126b55816b338e4d05e6581c20d9604accf3934179897ea6970ffc9a55665862602bca97557793420e4c1b480af2aee05eab29c1592ca5598e07896618942453ab2fc53f0cd141ee2508369029e054c078805f229e41ec1c6565d880e17a2b2dc5392c41596629c853f1619595e3da833caaa312ac209955124f5595623284ceaca712a40b6565189364812b27c49b27ed4dae9b58736ac9b185c334518b8bd21b741f347c1a3161f02b25c11520dd5826b0490e6ac930cd4b23c3031cb95916189833cac8702bca545641862605eab1fc4a50d2e11c41d95609ac121ceab1ec7412c770c4c19f56398606396ab1bc6590c5e0cd418196370c22396ab1bcb912c62289ab1ac159062605e2b19c42509a9492e206924aac63185c7f1562f82b245a617991689fc705647f1562d85b60b9c1798954ac570b6c1798972ac530bc47455271880249c2b0fc31d17895786af0961e8c1b039c306562786ae587ab12cbdb05be2c12b11cbdb173618f4ab4562186d21dca925c49f06ae14e4925561f893e10baae9c7650ed6427c3aa95d30d6d587617882db15cd3e167c2961b8a2a0d72b0cc0af1755585e34283290d890b1631e82c4ac2b0cb47325613894a507ab08c62b0c4613e2b07c49f06ae10bc32f8386ac1b02bc3b1560b8c1619828d6c40d235958161d28539081a5812925c42f0ed63f742ad87b924954116822817cac131e0c9705607a6b225eab02c3572be5580e1b48746ac03484c1dd55ff8a724752afec4dd0ba157ee30b8611177557e621e9242abef0bb41708b76abeb1edc88f5583ab061ee2af9ce67221639b2265c5c708324fa426584ccabe342e436146f38ca61b0a0b0c53917f1057e07d907e809f19ec5ff4005809e057c0b080050de60402af7c63d05b6198aaf6c50b0aa157ae1c992c0abd3184434a55e78676439c39c847521c902de05b8022abcb0c7c94455e385e618e418b956d0f6e4f52ab6cff9213e55b2abdc539081a17a2870c68528a102de87081d100d602dc1b9805ca5d3100c057817f25d255eaaf0c75f0ed546e633491b90bc1577e5fb8317183957761898bf6abb714fc72255bd89ba56f2aecc4eb09ea195cab155d789c613ac2a8551589d60d4427883532a2957560298152aba711c41da55d183fa56caae7c2cb0586193c13b4443a2260da422145ef8bde1b0a3bec39306d21dd43be4d4b9a960d72ae6c2ed05c22e02ae5c043038d57260dc82b09acb359415555c781d609daae2c4e509e6168a02cc1d503ae)) (q (ReplayFast.packedGroup 6 0x3e4a5f8251169202445f949ad935a356c0bc8af301f204540ac87c52bbe11a292dc3a9258126b61bd86851ab605e498b830b24b626b298bc11502b248048d4870f160643ac17a912a935b26b472646518ca21b12881c49701f6185cac950c3873251927e2c637262d3e7628a900e9cbf002c27082769ab705e450d4af385ea2bba509c2191c5126b635e893705c22b923f2c17906f645145184331a1265abc19d4179ad5a05e41bd833115e64ccc078936729f24ccc07881592bba1eb619e87390e02128c0b6471784a225220bcc7e506f60cc40bc87170f5a056488147e58fca1c5c16d82f312ea0dec579833102f21eb429c831302b205d419e87370e725a0c380811104a20cbc4a98e5f1f72112c87c899e8f5b0bcc8a2897e8e2f0dec0bc833102b20c4c38b853923811c5e189914512fe1b8e0ac8f9c82f31f94198815915e61eb472682e705e60c4c0bc9103135905e629c8e7b02b2077424e910708221e1c3c58d5b1ff21e0c8f48179070e0e34220811d0056198403385050dc61c5c0d081ff1c351f961bd86590d0a284c2eb85390fca12b473d8a11a0c21f9eaf68fc50d4d1f968618a130a720cc40ac8af303ba55dc16d82f314221f943f3849d220e10443c387890f163fe4380878323d20c4c6ad817902f60e341c38441023a046c015866100ce1b84366807b085a52fa861ca130a72175c1bd86850cb2194c86184ad09a639ec361841b20c24f9a861ca1306f61a141988af32aee0bcc861897c9cbf397c0fc82caa1870bcc329853902b2077424e910708221e1c3c5878d1ff247a48c390c31ab605e40bd838d070e047408d834d0056019c37087e92675430e18590c30d9555de50985390662056418991c094270dec19887ad095a134c20d83fd2d4e0c2c8a284c102b2284c1798f9d81f211a2509d5772d91284616d82f312dd1eb63d696bb182d1eb619896bb062646a44bf433186f62bccb5d87ad1f3a284cafa966b095a52b4232932d099e0ff420d833105b62864507937f14210cc61bd87ad08ca2bcc7ce95f5265a5acc0ba8330acd73e745104a13abea293452b84ad295a119431c8a3d265a133c509841b023e29141b4954d2b131d94ac49332abeb53e45105345a68a0fd27cecf9d2cd65b128b6c57522d93e76b5d8a228f5b5b2c3d696bb120e288c51486391f3a57d2b6ac2e705e6240ab69c42d070d5b4630b879aad9f1cfcb66d0d504d51eb6b5d837b0f5a5b2e17989068f5b1a1448396251446288429c84ad2c76134c1fe87acac4b0454b1256c9935250ac4cc56c78b6a17a2b62c41104d55aee12e8af2ad5b05d4b564af3ad762bcc32c85591cf614e457b56c38b5647d629c91f495e70dec8a296bb15ea2bccb5d96c3220e1e4c3a08afd062e0cf2b07c40b2c1d2bceb5d96c3220e1e1c7fc8fbf15c60decb5d96c302b21a143298ff115e60da4202960cad875aec4eb531b86d209ac3c3875926355b0618b8a28ad7f12bc050859d2bc55af602181c0ad770bc472656b98c123f0c35756b786ae25e2b5ac41114455ace187831714312bb639b873f213e435457656b1835e06ac16656af8e721c048c95585862e56127f4c53b1fd15ab619783131cc95aa6a4385e8a28b12b48a256a7a0a2112c89756a381fa4982b50c21b26855a7629d85e8ad07427c7fc8985062e4aec23a8178ac6b03ec504562586264f82b11c30b22a1561e3429184a56f0454b1a514f882e39d283dc47f0d890dee1bd969c9a47017cb51437b86f65a84a56800517ee5a8469184a1000a3ed43c48fdd229e03c4999967e9a475a841bd94ad000a5a0c5fb842302b218442508fb525461e241aa8701210a5a141ea85750d250df618f817a86f7561c00284b7256e0dec4c384650c225704617853906fa2f5408f863d0cc21edc7fc877106ce0da4615841b099e11f418c83f51456029c0ac817e86fb30bc29c8465024e135423283fd083641ec615437ba56e001425b84a52d425aa4b53861124960d5c5ed9623085e047c31e87652aa64dbc3b8962506d20df41bd807500e630e41af841b1a455aae16f853b0c7a45ce8eb87b70e5e45cab53d6a9256e5a8423284a5000a049c996861124960d5c582842f0a7e1dac0a9855b00be5a9ab54d2b72b825a82b53d36f087a0e2a1c4c36907fe0e22b52c32f05955a5629c96038726580a95bd2b72d295a8e078814aa56f001495b8bf2a2e7047c18c91728e63047c18c873122515a86ac3800512ed5a7e203956d86d2462e057918aa50355b490086f50eca1c3c940813cab0f561cb4ec00517f95a6e2068e66ab0f5a44ac35699a1964692b45c5150b41561eac3942b000a28ac00286112d16492c51856978af6395a3b9c2e10c7a1dca8f3c11523cd5a36254968cad2b00145fb5693873a0e6405f568bad165a460ac914cad1f09445775587800a561c5fb568d8afe3ee48a98696ad17561cb4593e32b0e5a2c21280052d1a28dc2698e75145611fc1ff8ff114595a36002968d05ea09744ec568d800a18e4aa98a2aad17001451751b1882e46c2ac3c0052b0e39341708bc4ab0f0014b418159220e04543c38ff902ee427c8d48e4d2d16561c5ff568b85ea2bbc18586530d8a1a341218e332d13094491b568785c23932a2ac401015e5152b42c08f02dd5a0e0028a1aad0309445a4567f8cb2156473d967d8a72) (q (ReplayFast.packedGroup 6 0x11bc90055f9822a0c743218b3929ee11bc7e455f78c863f223bfc57b0d2d186630786190efd57d628c83d0abe7152433755df822a05f2aeec60f0c324982ac9c4012bf15636afb895905aa25aa2dcc31f132502ae05585b924c149461ab9250ab170c4c0be5589862645d2ab6c39d01194e862cb9382884f109c9d052d18b8e4b429c4c2f1271155a629c85e0aacf3a4475e821b1a9d557609394c8a97f06bcac65485882e4f9e1cc83f6a783167435753a5892e562a9cdc2f312d14d167ea8696a677125c217531d8af63db2893c2e7224d10561cc841507ad4b461cc93a4a2b712ec8ad51bb8eb23fe423a847126393a2e17a8e8aa317092c2f45173887e0f9a898c6110cc1356e36186c50b560c2c223817b08de11cc2629321036d2e6623784c4918b194c19186c8888f1c447fc875f0f0e52121bdc399082a4e6a1b5c41d273505261b88794821f05e415e836b295a043c462807502922e64a568b0305d614fc51781d18c2e463c8a186688293356c15e88c500ea01bc02f810f06f60dac25781790cb244c42ac967d03a21044223968302922762223cfb5088e1e2c20b91e923762e5a898c06f095e108c2c88bdb07aa12341b185190d5e095c1804d5b811e22ec6ad4bdb895e44c2462c36b02f20af4a5694bf17ed22f69e084c483a328c4b418b9a8293185c135904b2cbd043e15e836b295a05e4087814900ea07445ec8b030fcb18f429f82df22e5074615e814900ea017c087837b06d605e432c88bd03a21564b3e849d240a1e2c3c191e90fca104473691bb082e2f5c99f8b00917b01bc2118591117a0f541b18a1b0c56561c99d48bd811e286c45dc159093a48143c4870102dd05260bc82bd06d652b45fb82bd02924f9c0e847e597b64cfc58244479cda1ecc2088405073230e20e8c10f057a0dac0bc84b7101e28344068a31023e18f424b84c30f0e1e2c3b8878306ce0da4aee8a2d266601cc20b83990166040c9a2414982f2043c1bd82bd06d622ecb35410f86f60af41b584af295a05e40ba81d100ea043c45f88bd160614fc2238c4101aa05241fe84172ada30da223c127095e108c0a487e5013a112c8a084c72be5043e15e81d100ea0dec1b581791ab6043cb3f414980de1ecc1a9848f073a0522087c06f095e108c2c8810f088e1ecc1ea848f073a0d8c27281498fca45040a4927e888f127490287890e020564b4241d1857a0dec1b594ad02f24b44a5f8c410a7207441fe8417186e0da415e836b295a05e4620853923150746a568c410296041425781d12ace1eca0e8d4ad188222fc0a581050206049c991955b26ba1124223844502ea028404e80232ad22314aae81d104c155a625781750d0a059c249956787325a7c61b54bf9ab60af49f3c14b26cf03c49b353618a7217aa968cd5b057a052c078837b06d612bca56817902ea22ec968808f17ee12749b294bea5a3108c0a5810501ca1ecc462969295e74d8421948c5a646049c02a96a491831bac04a48bbab0e1de4152814a91730c043bc47e5a6ba416403780690206008c1ce809d0f650dae15e817906f612dcac9836b185a12b423294f9228a133c61a8c2f07fa106c31c8c2b0f7f0da42d887bf25a10dae15e817906f65ab4aef94f9228a559cab482bd2bbe11941bd94f9095a133c1fe841b0fca129c0bc96ad2ace45141b5853911725a9c45d937f17ae4ccc1ab831d01e2552457995d2917730fcb5d9332917314e4460937f11722f5c45d95f49183559c25b8be1187e047c16f962086d7577c1bd84ad057a1194267841b02f25ab4a7c9567228a12dc6258bdb118a230461c831d023e0da41b5954d2b124f9ab56c2bd02f20decb5695df095a1194267932d07fa106cb64853926ba416402f80f128155b265828c3920b214fcb5dc36901e21be2b59c61724955ab61bd91452bbd5a9e25b8ae5023e4f9a3f2c2bd02f21f9451b937f14595a0e7ef8fb4abbb5774506566ba676356aafac31d06d70b7c1b555f384da5322aefc17917ee564e15e81792b26577c03a967eabbf05e4aef8bf2ab2705e45f982bd2b2601bc1af807500be05e42058499098a1e2c8f48357071e0e24733853f083a2c02ac9c17917e6126420584c50f121c0415e8179029603c4ac994bf012257b612b8b48a647112c99155df857a052c0789346abbb4cfc4ec559381e24f469a38a2aa6772f14aa38bfea50314ec8eb51f38b6228b215ec2bd26751de6342909c898f1a14ac391f30d850af63bc942b057a356c0ac8179098e311425180f9063e18e408a84b72501131e6ad91070f123f7424e93d1098d55de07c8432a39f023c0b444c782f2356c24e84c7022a441c3c38779096e09745fc8e831c9a104432e8e750ee2105c1b48bf4935b04548e742bd9ab605e415e89ad277a356aa2ec0f926ad4f4607c9306857b0dec6ad81790ca62fdc34282bca39f0bb48e749ad97b20b84a2e477982f225dc1bd89ad228a356c0ac81790ef255dc61a93d1185d55de6ad89ad02f20dec8a28bf906ae103429c95f324ae106c5fa53e796122c14580863908851de608a837b095a05640bc84b72d4e134c185841b24021c3438787151fba43ac9f38c2b094603e489583690ef210ca9f3c0f92a914cee0bc8976a62f0bfcae452c18d0a3fc24d6c179135a25da579c0912d0126b64d68d5b02f22fdc88387890e02) (ReplayFast.packedGroup 6 0x5421d1c56b07455ede287866caf6b048485b56e9813e0f4a99ec4af0b3a4cf21f7c3ef0ba55346a688a62a0f7048cb7442a78a360a9a7d3c64720f63f9a7cac1af03560b0a695cd2b1f4e0e0c7ca57b38c721aeabd8c50b0b3d5ebe7b78f032f5b090476a4269850209a2bd5c4a10c2241d2b64c64b08ce4774338850d2d91447618f911d02aa4deabd4c121020642dabd3d351264603c402f907ca5ab0bbc07c806525a9419e8339204af4b185c1769162a78b5514337857527895e8e1878bcea10712848419666af432e3cbcfc61b184921ae566886a885310a413b579d82460602bcdcacd151921ae3088a8e90cf21ac4334acd8c2e186c566579986260c34549567789ba59daab2d5b5255d23deab28c4d0c362e72433c8670c3623daafdd5fb18fe186c5dc5797824e048c1944b658b6616f45b2579588ca0664996579395da0cf2bc8c56f1dce1b0a7dbd7911f6e3d642ec8f5aaf233d747b185df1ed15e3e06b80c503015e3605c8d48af173cd475881df1da94a3609181532a52032494657898bea5d3abc3c16503015e160058278af073dc432f8f66a433377c90c8f32af0307fc886577f8646194c8208fd10d895df6a5c850d292d46ae25191aa80af119c3238123097e063c8a5847b08fe1204230932f00ae0602399c18f1e3909a617b873304d15dee1148d52abe3140c10e94b08d631a1425690c50d5a1ac431185858b0a57c2bbcc759213e490cbbbc43d0d695dd631c904aaee7192c1635771824e0b1a398c2df0e611dfe254877eaedf42b491a803702195db626e85290c6619cabb5d67f0f9d5da60858df6aecf02442bf8d6ca76f0da49db50dd86164aea042c325031a048ca4e818721ba112c0425719ae32061abb2c467024e192c25c93cf033654e4b9294b9246a409c23d850d0a4e0b240fd8554aec70d0c79d508d8cf64232bb0d107284f509c3c3575f8b265492baec6392ded5d6e18996e29fd30bc47f4417f896e0da4057817f22655d6617f90e0aeaf19ecba3575585b644b2ba6c41327cd5ba60c784652e9a5ba2abec2f32af95d4e321831106615d4602d81d8ae9f416c345932eae9b02140c1574b8b66504a292c6ab0cde19c42928688ae930464170813eae8f0b6486f55f59eda3ac410c8f02a5bb107c2c884ad0d5a1aa496e848d2be9435e18b941321ad5d16229844502a15d0e31497418a1619bab9fc6470d915cf66da8e5b051a38fab9dc50f06c53c7623284d49d5f085410546e78abe026437381a48b2b16541ea4e958bf240ba6ebcdd71b8e3abc1438e949baf3c746eb82851be93c7614782831e39176e2ed94d884d3180413441cf856e073a0d0c1df03415ce672e83431cc95bc609796f12e6f12440c45735862e1ef2a00c2d928015cce0cc914aae630c6c427572f863a213ab96c32503795cae09181532a525ca6065972782c60602889c579095219ec88990e50eb55c960cd914aa5ab4b54aa4554b8836552ab91c125031602d40c045838432160ab90d72105120a0c78a57219bd209f46ee410181ce0402b8fc2831c795c7668e83831ead513e14f8fae8ecf2b7c56e8adb0ece2b82948c61b289d42d60ac93989d2f1c04948471f82b2127474b44d782b242d20e7c71f0e4e073c26b8268a09714e4261904b0cc15c6e0c681230c8e4372b8cc467010b054c0a78051006e0212b3ac1a92cea071ab8bc0392e2b14440e3571396fa073456c571188560432396c53f0e595c3e27a800f04ee04349a882c6ab97180c13942a7854e572a043c08704255c363848168ae1710fc1c64139887e04e41c6570983364efa3e9c67b062e0564389833d08821f4ab77c759213e5bbab83c4a12db15c16172906eae070c841a557018c92191427c90572be55bfe2e39330ab27427c3ac85bd2b261ad2b7ec07b012937166e282871d3d4de62989378a18b1a14862456f8ade48dab66c0f70f79549617f95248f635b343d856fb9c0e3d141448ec0adf310a431956f7862a4972b7ac32b2dd15bce19a810e87c30f843bb56f18ca61b2ab77c3e7036e10f496756ed8ca6084c2b786c2aa9702e4aa5819308fa12041fa96eb88ba06020bfc4751fea05fab74c123031e061ab73c27104e6004c27481daadcb0c3c08f96e382b21c4ab70c42524e545de8bb81632a515b7e2bc8e56adbb0b9419d45678ace0f3ab6dc61120bd04c609882c6adb303e43de443b862e10eaac7c11108ba563ab6bc1270c96556aac2c2cf066d2e6619492328877427c7fc843a82f72e640bd54c5ab0a5312aa5c1932a954dfe201937eaa63126ca9854af833a52ba899c3ff22654db625a936ca4af100c92b568bad160f4a987d30f0d9117962d585e48ae70e6c2b956cb853a5b263018632aa270c7c2d99512abef047cafb56bb81e21e8a21dc17b02fa11d421d56ad81f649b2877d0ef04d54116057904506755a9e29785d08fa71f4c39b55138f0e504e7fc909f0d721aec23a95128f870c5c39b873f0f86427c86a941308755a9629e85eaa0ff186cb334781893641fa36cc7870989186633d86968b5b029ca42434d869a0d6ca9686d90b5e16b430c461d8f021872b49c43d2a69562e057958aad0b182c3d1567fa1aa5942956d4ab0fba02bc956566b8cf61ae2990d32107c9597e1b883f4ac430b743d25055863e16cca7b86b90fba11be86a9055240a))))) (q (q (q (ReplayFast.packedGroup 6 0xda49c04e318c465f42695c5391ced0fbe5aa83ef095a5ccc4a44b65a9265e543a68e3087df2d541f78b651a5660464f6980fac5e29ca695cb5516ca34ac5a9980d81c654ea30ec5050c3934ae84483ef2c0a29ec08a8315228a2dbc2d994130eca34ac5b392ad080e11d49db4d2ba11234ac5af954901f227d2695c4ad0836133c224908919420e6406289f50b1e0f4a5b2cb55026a2d24c0682fb277e12b426990890d6648e420d942b04b203845b285d31a961564695580d9692067409a8d2d2ff9507617d970287df064c1f7534988c639c6325934887df0fbc8a28b5087df0fbca0e8e71169150760ca8321283939c6abe819321122d4a1f7c5b30bae1acc73883fd2a760fbc5a4957d080e552c5b3580b862a1992738c5b30bae1acc0c9954b01a2174c73843ef895a065426983ef1d015f8624783d0aaf700240e454038c2e18f416a9402a12f5f8484b46dd86d20ffc2da957b0dba490ac04c463269138deb6c8e6a9abb357471b5807880615e433d86190b625de43e3580582460cac0c158038956104c26942c58c220b12c00d1470d71429601e90a502115ffe2d98e58a2770bcc89d57fd82163702bfdc5791f555fe60c996e0a267190c18d9132a6e3182c9b850af8a6e42babfac4252a75469617280fb23495fc692b841b16cd5fa61899706ae9f0c9cad6573b8ee21d94b1356d99a724ac40a5562189565c92afec6112bc1575620d97ba9ddf158cafe93128fcf1a1483084ad23de112c92285f30fcd3b2e53c853914f536867658da1047e3bbaa95c6a72ab65842a85c2f30dc54de6251916aa01b40349bc46d786ae0ffc1b486d6a3870b648e154ef84b21552a2cc1590f75513e07f926ca88b10aca2c5395813e5cea9b5c2c9262b07eca6a4fd3895e3f4a974c1272413409c1644e258c06513a704ce2503da38228b2c1272ba941f632485430ce90a8e15193caa03b539c6924fe1a19604f2736c1192c4135566aa82790562002ca774e53aa160aaa71dc687203a11aa71cc4e90caa09dc1634d2d81f234b2718c6fb13e922f624e8159117938b6865912a8ec74ba4201843f0ec504ce00b80210266558a715c3230595388e22e90b69c17191cb9f93950d8936be323974f2971351603281429a830c646814d3b897a537c02c8489265d17b625684630d4e19b42f684ad08c61a9c98a866c9a7301141af4d3783325b82696c0fb13d1340e25496cc99ff061c0c2845f092250ea67ec1d729ba075427580071fc1109e00e802102ce109a679c63d19e533de03280f920f933ce07f8cf299eb522c9e586a899e7128c9044cf1a6d60cda676c19d2889339e0c8930a8b1f0d542c2c4a32f99150625196d88a3f056408a916488d3056423444cb8d4e163c2c244c986165b445ab832714e511662de97c684d3132c2e3847f265d073e203952a81cf03ecbe340678a1617b42d04027afea386c6798e6b19ea1164bfa8047042a14740e482951ff60774bf4901704363b6c0ff81f5004e039c06d8ce71a7635046a28d2d1a72019c69b40e79cda390c71c8e731a4a36dc7118067856e197c09d80e704d1009e10a8ffb03ea07fc28e8edb008e072414a827b03ba405c2648db91c7633fc7228e250276009c0e7804d0dc2019a264c2151ff6147476d804703920a5413d97e9202e13241c28cf08993177c27d81dd0a3e0e1467c8ced1a0633dc32f84c90a8133d66798575042a5fac728851d1ff63b6c0ff8cfb1caa036c1c28e5299e75fd470d8cf319ea116410d8cfd1a820e0406d8e6c99fb397422c821b042a144480b8cfd1a5a5e04151842d1a8933f610a950899e733d422c821b042a33cc67e8ce72a1233fa67ec21529ce03546a044c98e4e33c415b84c899eb0dfc1c18459043633d467380e11a7d33d606a80db19f933cebfa8e1a99e333d467981f519e133d60fb81fd1c11073e07381ce88b35fd47058459200638aa22cd7f51c1611640ff8e2d2fe20e0c67a4459afea382c2ba82151ff638acbfc8e2d0a225e0422c81c52fd6010c1518e311b5d5fe6bf88cf52fea382c10a8ffb070638aa718c42d1c615fc6bfa8e0b042a15d46a98edb0a3614747188e2b01aa5fac15097f0afef07e488d57f5843238cabf5d7eb1a795fce2168e6a9427284c72b57f1885a36ba76dc0391db55fbe71982171c355fb671482171c215fae72b821b1c515fa61519416afcf16d47404fcb80ea3f2abf2c199021d14ce1c18532a27703e489d57e3893a595abf0c31728255f7e814866eaf8f5f1caa457dda61612449784fcf861e0b647e757db8c96119c8ee90210ce15f6632982caa52b16f494a57d78c865f3abeac6392f9d5b3eb67833ea447184431c9222afa70564389833d08821cdc39c909f0e02464c35b57d18d0e1822a0fc4a9283d5f3e85085bd0f0e1d6484f92cfa59e54b2be6c0f908610af60cf82bcaf970c5c8d457c98c221e8abe3c7650eb24d2abe2c19d1fcd484e9098696ab5312a407b95a8af87128cabb52838ed211d4941544d88ea05ba987d44d261d05ae25180f902d55f06231819509a95efe0ca91eeaa630564a9855259f7a5492bdec46722ed5eee0cc8f1ca50f056418b816f0dfe3fe484f937b08824a1abd3c66f23be14dcbd353eb8c224faa8c6d10705e24632bdcc50d0a4e1552b94c123031642acb949140a2030bc4880456b80ea) (ReplayFast.packedGroup 6 0x3ae43f78401093213143c987410f0e1d6498d94a90b56029c8a5887705b20cec185973ea41f044c44788930b7a37ba898d6ef0db13ce641788930226223ca4187870eb2590a6f7d34b0eb23ce26dbc8df2a8621ea089c113114d2d9632192ce8fc3153c907434d81f2202a08bc5b10c861ad2089c893001e00845b287ef0226045c211880b080a4904084878901f21c046db9357032220ba08bc80b1126228c2da8b650fde127485087870f121d6438080f92a5a11cc0b6411396ca1fbc2608893001e008444591311016432408480f90226045c4518409240a4a4c3c5878d21d6461c09e83832d8d045e1a785952a22108c18284051bdd044e40580f9069e101408988a30b2a544421183051bdd044e08a882f080a49043c487010f0e427c3ac80f9252649b4089811708821f8496788b3064e48cc455916b08e605741a652cf8b624b3a898c87710162d943f78edd85b204649ec4b658982224c1b484051016432476e888b098a1e1c7fc8759213e2d9443b8fbf105e3ae445995432d3222aca8888a29dbb119c0cb8edd265a44c276ec4c1219221dc44997d71166097c76e5699862254d2b43c0af06f9576607c9400aa2f0d3c1a9842109560f4a9cfc11502b24e7aa77c7890e0245aaa66c19d285545ae24e916a96bf12f45af53c5814216825afd72d16bd4ec620280af0e3d4a069409337864a5272940d0b325013e2e1a783ff06ae3e2c6fd861101f2207a977c34f0fee1ffc1ff861106ae3e2a974c61110991dce08c8772a5cf064ca1593b0a503048caec51fb9d7a361c10b8f0ca36b064ca15519f87260ffc2538fb901224bba2cac423014216528b2c4f109d61744bee514b864e5bc2426c695210a21326e2c327206604bcb9b47b18f6217a26e1c4f109d6097c2e842838506370c14082851b893ce63c394829daf3b5c15b8f38a26313d401084eb002e049ca83864b215a07641648277052e335a896d33726f5448e233864b215a45949749052a193125c25188149dbb13ac27194ef2a3d3b2e2d889f48267118c25c86472b6e04ca5ccc3351731209e0c588269077063ca56882710753ae609195269d3f118c88a4da9864e48ca696c60b2a7d2dce1778340969b192c5a64b678622448a5b2ccdb2a0d2d7e34284268507370ca8b827f05063a7a5a6c4b908c6558a100c2012e2d284e5098e1096870c941a5494d832250744a64b418c9612fc097956294f30c7ca6644838912120c230447988f211ec2934a7789023ae2538c5b5187d284617692e68a3f0bb428f49f7ad3205a2151c22905450a8602182a1038127d61b48357219127c628d96ca93df087c76d49eb808607124dec62727890f9629c913087130da41ab839307121d141f243b58eaa0ed24a6c2fb0c4e551412a825f2e8619bc71d82591aaa251e8da919e9237570c940482782463f2a3f3c4af22b517b619580b087df01fc5a741b385b244b203fcb55036601fc1f781932112552c8fe942b13de27d44f986dd13e10fbe0c990892a9612b48fe91ef089611942f687e70d0a50fc48086c328562d2477783ef0d4e1ab418082a51bd23cfc29c91fa8fcf47f4aa5819328562d445a68b572e622d2a2f6d1ef08ca42245b78b6712a2495ca158b5e89971cec89643ef85b20b6c4a8407f80fe2cf20d9c3ef033a0fbc0d98199129106ce5aa807f09962d240d987e7104e0c3cc0889f52a76108420d89ef13e2213c4fb86852662191c2d585ed2f8e189c69648278fce3f3c5a447e7969227acb178b432a76108420d8b3f24ae2d020d9cb51169204d45aa807f099612b48e58463302206ca265c3ef0332246c03f8a71033a2d2416c8119137a2d542658a7d0fce209c53d953b0842498c53a482794f2246c5388b4905b212b432c853912023cfa3f3cb5507de01fc5388199033a132c53e85ef895a05e48e544cb92362d244de84ad099629e48e58463301e29ea265c311099629eca9d8421083629d44278a7687df01fc5aa84ad211245141f78a7b14e229e4765863d285629d42f78a7d096a452c269891b083604642218a768bdf422425689011cf50fbe2f7942b21120fbc4a8914516de12b45af84d32fe227d21f7d14521122dbc5a184ad07dd17be25b9145211212b4087949319da134ca1585ef023e18f4b43894f129a252c29c84431cf61f9c4a945ef979a251c5a08b3f24ae27aa1f7d49329f21194a568b4916e6133c5af83ef0836213c5b344cb8c7a0b6c88f87b7213e5bda264c46523dd0fbe1878317168d06ce5a189511f9e27d20bcc44b2c2d01fe5aa83ef16ae1a1437985ef00fe170c2df84ad206612e4213973302f2209c2648e312c22132a0bccb5507de2d5c91885ef13da12b4b998b492c5e252203fcb5124621a148198a73169205e49188b49095a14e432c890104c2077432997911e16038c7cc80cd01ae03742068da91b0234a403f823f004a3b7404a81f50dd63cfc75d857105ce06ca480c685142113265aa83ef16ae1a148199231169245442f7891b099229ba2f7d8150bde2dcc23189f714fa192c338860b16ca516448045ef96a61a143798653246212b4a9d846323c60c0486286ad0c4a17bc2109312b02b48745b9981383264222be8c46323c551e60858de8a7030da420385b128f24b22480c9012a76118c32591e307fa108420d89450cea252c4a685371cef)) (q (ReplayFast.packedGroup 6 0x9ac24d9344a5370d749b497b6a5034e0c998526dacfe1f72928c6112c4d35de1ab8d76a3932ecc0d88b188873128cb6643e188720f828e2c191290145962069250898f5444263512d894250da025c0250095447625486188daf127c36b4cff864a33fa884c1272fb142363299790a09b191cbbe45838a06160a7c8c4992541019e2b18066800b1a3c0024f8baa2a044a693cd27022508e61159508807f08e401f4f49aa1e044a2dbd00909ce0f3a132c43f04c902ae2db80aa9ce712bcb5c48b9a46222e2737c4a52549399e201957e9b8718e4aa64dbd88c652ba6cfc49f2535366e25694509b270c5cb0f4d8b8c9214a4a5c4d3389ba13a43194d31893a44b2697cd2b284257c2695c02f075e0252684cd1303c23a825a6c4af060d23d626f93f0830b55040c248f39cde0ec473348df9a6234cc1408d2e830b061446ec165041523666be8f9f043a3ada451c12f2b9d224e25594f2911f0c548464063812a018c884487b8332570243bc467031a4c7a41dc1590fdf02bcb2046e38c2223a232dc1152239173627884e31075135e25983692e750556b43815510c90d3622592448227135c44d85cd11160d34089880b2fca1fbc179913b0dc63f3c455830b062e21dc8a888b289af1734445834d1126202c202849d015e0c4c26b45cd8cb6226c1a688930b9a065c40587ef022a4ec22e6c5cd0cb6226c1a68893080a09ac73a878708461d64b21888e8cb7173408986591126003c27a802109c60674a159145084a223c3168f1d25de04247c545cd8226228c29c8893080e1964aeb8f9901c6228c32c95d7285d0d362e687ef10160d3444d80f9001e0084084882f0326370232bc61101f2381a2e6c82f02460d3425f81130cb213c427a84e3113611940c795630c6e196c44585cd20a23d2440588ab05b612a431693e5058a1844078943726aa452424084ab0302223c06083b11b1517360898123097e1194ab1818f0cb213d427588b30cae17348f788ab10f61094267487ba1620c2cbd545cd912622cc45185b109e213ac2e68113031e228c32c95d71a551d763ae87d92701196e25f8465031e196494084812e490d36417865b069a21ec0c68123097e044c31b86392ac650f4459487b869a044c449880b080a0da40c681230cb213d4271849d098a5f3c3c388b30eb20c94b9681871156029c1f394a90c5a16d444786111146108c73948398c7a04643b8434d8fde20e41a6484581f21e8a1a6c34d0f4520e63f7834d1f6a1e2c87581130c2222ac30b885d05f61fbcba488770c16211487a8838908b0c840c890b090730644859465b905e196c44587ef1126044c41c82f3092e48143c590eb0f0e427c30888ab101644ac986844110ee48744458865116520e608982f3092e48143c5878325c24714405465b905e202c445865b109613c400e820f1126044c43d88b3220e1e4c3a08789210a044cbaa88770316009c90e88451155196e4498113111621ec459880b220e1e2c8f487891fba0d3c32d82db10ee0da4b07888f031616548b2465b8226202c883878b0f0612741a7865b0cd24a8429c888f0b2a228a32dc8930226222c43d88b31016441c3c587830cb6199c31e88770c224874455465b8c16196c41c904d10b920e6883878b0f0613d49ea88ab05fe14fc41c81b9243a359243dc80b0c72441c3c3909f10cb16f418a86ba908b184434941db862a5eaa089c11303b620ba41dcd09278a545a23bc19d2dc1076e0ed88a71076224c445884511665f1440584a302b212cc25684ab2a36223c1c984770e1209547dc884a908b20ec45381db1116044c099951f03365c94939847f265e17cca3e413382661fde23f97c483b720ec45381db0fee22cc25c95070fde2d34088864b08c60d3c00780211016042407c87ff26f60c2c362847f099a37f42108357111d1ffe251870d1fba34b4abb47f7914e20ec25c81db2a0e118c18b887b11ba1fdc47987fd2a76478c210881910ca236425396cc8fef12e4a839349084a1fdca9d881f0ffe4b5442248dd9076229c0ed88930cf60c5c5a68111255921ee44983171076229c0ed8b4d0222562c38887150ebe1f7ca25843d080e54d20edc1db10ed1fde74f8463239223720edc01709d6076c00e8113017e0c3c19a889309ea008405782790652366c6c982b71b3d0fae18e864307d63ec2089c113114e1fdc44d8463032643e443d88df1116064c84484e309e2118c87c97f90b3e224c1a784eb287e173447a88fb25ce16d42bc8f9091bf237ca1f88b690f7118c0c990f92ff2224c27884eb0d66173444797f90326422427184f108c643e42cf85bd11465fec45547f78226229c44984f109d6370c35987f710f620ecbfc85cd0b7a4224bfc800f004249b408493df1b7a207c40c867b080615e4bbc87a72a9d36f607c8dbca7bf1f8c25387fd300e1ffa936c46316821acc19a8db7adea0344939487b832620ee089889a8fef1fdc0c9889a8fef226c3598463211243e45a088dd10f636dc18887df0e825d5c3fb91b71075370e6e1811324da229a98dd3df0e7549b644d888f241f12ac79cc1931fcd370e08988a71126370c75c889b0fde5fe445192571015370e1d28113114e224c27884eb09c623bcbfc819311ea173484488fb0b3e16d4bfd4113914e044c79c888f241e224c459926d11160c946e1973ea4db) (q (ReplayFast.packedGroup 6 0x1a1455486bf07da1a147698acd2e7e3c5e88387891fba463c6124acd8d0a0c2c1918acc9b47104445e4acd82b22f4491f8ff90f0e441a3e2c0ed0d0a2ff45668f311e2e1afc1f687c501ee1a141858323155211a41698bd08f8b1a14b9f8da30d0a03dc3e2811515512b363428ed31836067435f88c51e623c5c1f6868508fe3f9c268810b0c5e112c364830b159a0bb41698bee959b03dc2348acd1bcd3cc6076868517fa3c5ca1f80ed07da1afca8a868517fa441c3c590eb275623145e84f178d0a260a35fc6850d7e260c34586851e2e3caea4b904d0c653c5e3608ed30d0a065c77f8bd10d0a0fb43608ed3092252740cb8aa9184a0b5418c8e409dff4424bbf904101d63b96a63814a9da703b43428bfc8d7f1a1435f8c1b01da2ff4a1f8aa9115222ac36083ed135a1a6c6124ecf81424aba35fc0ed07da3b3c35f85d71dc91afe76986bf0d821a2c34686851826308420492410f1643ac9d58bd12d4e56c2769c6c10d0a12447698111022a06245544ed38b8e03dc3428bfd18421044920878b21d604f412c806515f53b3e05385ab0d0a12447678ed324821e1c3c58bfd18263fe43ac90eb07ce06dc9d5843f08e62f440bb8ce715513b4e7698ee58d0a3b9412f8bfc9dcb1a146104ed38d0a10246094ecf8d0a029c05c8aa91c9f045494f4da385da30921f6c685172103b634280ed07da2e426c8d5790d2d0fb66c883ed01da1a1419a83031bea3b3c1948e4f01da1a1419a830307da37d46c88ecf06524d7c7a6848d01c603347a383f71b460f7c5c44ecf8316397270fc3291e9d36460768d9107da37d470f80ed07da37d46c88b7d2fc627e270fc9fb12ae2e2c16c91709b230fb4342833506063644b168f349beb0c345ba4d9181da2e3c23f8463099a038c7f343ed89220fb4aa6930a87db387c1f680ed066a19e45c789fb150236440ac8df50e1a4804bf289569c3f03b44404df589524214af44d91971e5b6c5c54d33833e39721f6c3ed01da22041f68491261604bc185953491030c4c54043ed8d0a0cd41818f4f2a120cd423f86c1064e120c0cf846301c61332166c2491da903b6342833506060b34a8483ed1102191c345868d091212f469981af04e63f4401080ed1e9e0c9c0cf8e1f1b22118c29384f89a671a1419a830307da22040858d329bd7191c231953f1b5f143433a4d918c8e067c70f850d2a7d34ce78f8f3504fe37da440c68b0c8e1a14a4b94b90a1a18ca241c4bd2dae541c6d7414da2820532166c335059a1a14b2342cd9b220c2c24882cd025e54d21f6c8810d0a0cd424142cd8616364416683351bd6067c1f688810d0a120e181862f1ee2184cbcf43ed8d1a1a1423f934908c654fcad684cd1a6650ca166cdeb1b22194c18588810d0a0cd4181868b08fe186c0858df507da0b340cf84631bee56b426691cb01f603fc2d5841b0842244448689f512150fb6342868b110236443298deb0c3637d4185833508fe3f4400980ed1d9e067c23184832b5a13341f6852d06e93b3e7e8830b019a3f1a6fac10b066a0c0c3178df4859b124409782cd031138a61728dde859b194c1664deb9b2222043428335060637ac7148ea38c5e3dc26facdf5061656c46e38f3305c60b9c0fa80ff13c538a61858d910d0a5b248204deb8d160c2c3298deb024e182c71484670ce605441008dc69c53184c342979e9bd7049cae382c69b2b048c0c781829b230c34185831315261a1419a83031b2225a41728f349b231244091818b0305220e0219714910322043608d9091031a14a878da5066a0c0c79a82e505ce0b3c795868b0d1a365435f8e4f11022fbc4da95b1208207d4ae38ea3051237aa440c6bf0d161a343428e1f0a9e07e42a685472b62174444088832705387e33a94b908c6067a6d2c313155136567a694b71d9e07d4751828904fa37acae38f169b231a1419a83032a1e3cd4795868d1b22021c0668e591c52090470f81f5255a384413e8e349b230ca434283031b223694a798eff1da607d41608f309b230ca434283030d161a3477295631b2209046ca96ed246e087c91e954eaac707d4160954f9b1a09f46cc4ee58652091c12494f31d8607d41608e8d04fa3b92a79c68d2d114d7e3608f4e9e57543ca798685066a0c0c55481590d0a123457d831305c633c471f8f2b014e02bc360935f18253b4e11f82471da5543e24895092a1e553609783272a6b03340c442cd859a52ecad6551bad161692a8ac6851835543ea8486852a1e064c60d550fa9e6543c1859515059e45c2a8ac68517a1543e342833506062f441868f4eaa131a14b2454f38d0a289a6d7c68b0d1a122425e812708ce47746d793270a4e5f6aa5bc2490482368c0438ef4885310ac21452db88260e6496d9228a96b4244994537382164dca47ac35f11ea0d72a57d4b516ad3ff67fe809aa9530854773547d8a5e076400885d4a8a311ec22280db01ae133aa25c611166d50de2f8942f8ac617429f2c03d2e214ec635093b0a7bf32ac09d8c908dcb1114ad541a183c200a4144813b0dca06829e2d13d24221e429d8c5132df14d5626e84df0b9d4bbe21d8786a5cf0564a9752e188fa0fca6bcd2e11af23e341d78f92a5c34b847cf83ad1b0d4b861d583b11af9486619486f3065d371e90c94b71b8e0a2c6fa4fcd9f9a0ca2956c2c12dcd4a960758108a543) (ReplayFast.packedGroup 6 0x48e467697c5171a2e249c08b8e9ba705647d8923f2b2a2e4a6e7c03929ce505c3374dcd9b9a373c77882871dc537366e68dd304fe3ba26e6c28d050237329e0d2370416137cabd53b58c96413c165535f86362dd2963c0eb2911195eb9086571b954b0e13e8f269faf192c1654e939f723f5ca41414780123a4a083c147006e041a957d6fb255b4ab4145828d1b954ab66f4828f1d414a9601c81c0a50b119c829524189be48da4fbc2ed01ee27da912c3931b3d391626e92c29c3b0d2473f4e158a52014c9124e099c2a382470e4e15a48239140ef8e14a483078c0f38e0e869b0d348f7523d9c7e33ec0f88e54a44b48d42ac4131858614bc09852138ca604bc1659195afba52ec0c350fb8a62014a71ac5391645071e71a81c721f6409c8ca41c7838e38d671f8e3504fa0a0413f8e5b1c220a9c6da501989d240628e9c6130cf616cc96484a92a31465671f8e11051236d2575c4af278104c60eb81d90ca604c20e3c1c72e7a1e5c0058aea838f010cae384e1038d45c6a30812f030e228c71c9008a2cb191c07686c4a2bb065c037814aa213123436083faa10f4c9406990b6a02f0634091971924753f1e5318ae313ae51c457a460584e6572c30291de9f8b123c240809f082e02e41e9803b01c93ce6883878d230e127417896292d3a3f148b842b988da0ae2036c06d02953cce8ca85e09a47348c8b2406182d205b40a2802502ba056c03091d296c7128433d82f30c7218445b14f31867a59fc39f4f2ba01a0b22782d7a3154d3b0613e82811d813ace1a181bc9d1f042c95282aa9a5f08746974d7588be112c07180e102a5355ebcc8bc506322a726a6cd751aae3a3c10d8d4c9aaf087410c8d569aeb35d475982171e0925c64ea82f1142924ce49b893305de0b5c4b84f23a64e19ba717c4a92509132e16c940121d6132a70bcfd92a9137b623391e095d70a742904ae58bb253624a1c941127a54ec4a1493795ca24dc499894095cb2bac57282e1160d2bae16c893315d5371e27f81ef036936be48885b51219350626e94e29a7f12bc1eb4ce7804e350c71782171c2d2dfe28881ff0aa92cbe28881ff0aa52b3625783d291e723cc69f42378a2e08dc80b47f78a5e15521dcc47308ea484c1dc4799864a0644ac84781aec61afe75a827d1e451a466e395c72811195e750827f1d35147e2ac8f6687db074c16543a7a10245aa1b5c009258d04ceb91922481db0fb4076867908fe0e9c5c2865717f645745fb9733074e03b40998bf90cf20dac5c2865717f60fb48ae8bf708fe25dc28f91211539195e07683a711161a2c443813317f2416c323836b170a1a1418194b90cea19bc4bb84630c1618cc07b810b17ee14646f88ded06fe5ab21d3c13306d60fb424883a704be195c552933712fe4ed46738bcc8caf056490343a78266097c5c64173a45e17a2099c3a701da04cc5c2847f2f8a0dac0998b8b07da03b45c286791f6a1e24842877f04aa2cba099c36b07da03b40b981330cae54cc5fb46579b5e25dc23f973282670dac0b9815907da0e9c23f86572e4a1fdc0998d0312d248fc3868701235504ce1f6836b074e05cc23f86572e4a1fdc348817502660c2c34d46918fd63504439465786d605cc32b9533112d195e1b581730cae54cc44d46578cae0daca9981728caf0e9c34881970cad1a461b583ed02e605643cc897c8caf1a2c346951f08ce2b3499394eb17962dfc57a417382e6195c35f8691112e50fc41546bf913650fc41746918cae05cc3488aa3074e5c6c4be83ed0cf2057a348c65702e60dac1d3847f287e5c947f387f71e662a4c07b82d30d220d1434d46918216377a32bc173074e03b423f8a9d1e722fda0b9c0ed0d0a05cc1818a9d1cba062c1f6836b01da19e432b897682e70e9c2488691064a5cfc0c8930b19fe3994a3681731c6608f47134691874e1a2c3428f2b07da0dac33c89210caf03dc3c043a787da0dac25480ed0cf20e9c5fd8fc717090e9e1f6836b09521244246867908fe1afc5c78657171612c479893371502056488387891fba42143bf8b2f0c2210bc1d3869106aa2e1c2ba8ed29fa344a45ba4f318d7e2e3c1f6865717160dac4ab91070f123f748af465786d60fb4342847f2e4a255c5c7810b0c5e195a35fc3ed06d612a433c847f0d7e3cc4b928fc718313cc635f84a90cf23cc47e3c6130d2a3d363e7876d231d3cce4be943f12413cc64c08c19287e2a9c6d7c1590f331e64381876925f11afe24886bf1b5e260407b91070f121e2c38090eb26ae4eac5538ce7179d36be33c915c8d7f124433c933722ba54cc553436b93f60fb46d7836b120e1afc510825f14463cc451286790c26126c84384c29e63202c404868b0d1a547c82693271c16275ca678323141607341688ecc9dff3bfc4624acd8d160c8c09390412b8e053a35fcdaf06d611fcb92890686d736bc566836b0d7d1fde3458685279e37ac31946bf8fee28821b5c3ed13f60dac9da8a0a86d7202c4048acd13f6191c1f6868b091a0c8c46295b10a5e186c86d96ad0d7e1044202844914460dac50f4ed381420f62566c9fb159a36bc769943f14413b4e1f68a2513860bb4b254daf81da286a566c9fb220628923e2c2ed01f6185c6f346bf9b5e414a1f6c685144e12443e283ed266e3b4a1f6c68507da03b43e28bfd0d0a11fcb928c1a87db)))) (q (q (ReplayFast.packedGroup 6 0x34e649095ab12f91ff63fe8d3908c62a7cb80c42122314aee564920b151534e63fe8aa50ffa03e455191070f121e4c38090850e822aa48c9877f068229cc177825114c51ff69de92ba8ec702bc3b142bb857634e449094750ff95bee313953e8ffb0564919830b066a067c194897d220e1e1c3c4878d1ff21c048c3937b1f7204443fe96f582163704a92c0ff12ad1ff699885ab0d0a191c3138e310cde556c29b90612c7e1ff4a92894eac7f103c2f44d39857634e4a3ad80d211134e607c83a5066a067c6e08d392851459e20785e696d70b645b594009b2315e46c84dc3862602da15dc2bb1b8624845548aa50af2459c38187692f86182ca9f8aa2a2cf03e48c98aa31a5a4c0a6e1d2bb130625fc189833d22ce370a95dc313256e5c1c3ff8c1a9b8755c4305953f12f918068c9816907624a8227ed0850ea215e4ab8842d2c7d0aee7da87890e0256ac55289211552103c07c857923264a8205ed1490902365205dc0bb017a008a132c41d017251d2079d1070f1643ac3c18787213e1cbc31c831b02320b84a3393ab23aa5d2495d82bb1b86180427e80f30d060992b78d6f501a21ccaacfc19908ca4cb603a931e8583062c9968449266601d409390ab00e6040c058959f00460b04b77c0b500b955d6203980aa3b314e479f47a9822a55d20dbc5e70f4e1ea43ac908523b206da3b9c4b30a720da43b955c1a13e223a327c64f058d509ea13947ea32f14ec8cb55ad8afa2d528aec10522b94e360cd95c09dff03c47a24ee5a71a1f1a715c1270ca60c8c71590412b5a3bfc772834a82ff0c7c0bf56eb87fe4eda89cc6470acb44e42b250f7a13e43dab65c40f0af25b2ab73c47d091a1aaab65c24b0bcd5b1e2e38f28ad730bec25786272a8a165c29256ad8f562f3292fc15924bd5a9e84f95e4ad3b327c6b8569985924c548ee568b854a4a12b44d0850efd1f2e1908f950f9559fe1a38f4eacdf15bc997536bae861682813c12708ce48d432590ad297219c4813936a9173095c45c564b897e5b5ca8397bcac8f119c3398151262a0b2aaf5d5eb261558a6a918e08aa0b11fc24683d29173194c45c955b0ae54376b6b951121b94e5e078806c9dcb0a5c772512388ce5b5ca829396a17347742a7846720fa448a7e6c6391d15237632584af2a22478c7188627089a1946aad90768ae71de417f95870c4618ac34284bd2a22164425784c70ca242e422891371f9a0e6c2b988dd0925437686e962923b9590e186833cac83194c193818b247612443624635815e18d29cbc32308ce4e5c8b243e9887e11c41f4562d8a22146c339562987364e562c884af08462f6c9ca83d0ac3f0fec089466588221992b07c315067941de83b866eabd7124481955d78b7a1024b7755cf869237da9d7c627209e4ebaad8c31f0f7956ae18997e294f3127453c55958c8e1b2a8e8c09d23a1564623a877ea8d751ac3c3433f86220b6419f558b85ca0d029d7c64b275e189caa2866f05965d0cbfb554f825e0c8432582cb2ee642cc0b18187283a1e5cbef47b5863e5d2a19fd54f067e11b43da557fa45a4592abdc18b1e5155de2d990d68f97063c232935d0f9600dca9c5563831e48848a4554fa1360b648484e359c6a2c9aaa6d54d164615f45884d6b9ec23aa410e8d6aaa9b15fc2bd965918bd54665d38baf2e5e2e02872c639132a14e4b37875ca12b19ec84a90e50fad4a561b4831f015e4a52a8ac5b30b6a31d22e2c4ab22b505262e28148a897186ca25550f835e06a46eb550981fe03ec48454f39a3a3ac40f78f669ddb35c47b6821b1e053676776823f1b393ca605c841d07ee1e5424796ea9e2b50cca444ec19d823c5474d828b1e513d160cb93329d833b0475082851e89505ead394170d5153c600380110149538e44b840b11194c261a9930892770d441a983f3022524e649d8def127153661f992bf01160fd29f8d3f1038927a617d87d513d1533e9ce94f0a97f1ca42b786aca6130d449848112a96f2e1c36b8b88a93b003400f8109297d38b60ac81151c5a05aa66cc01b19b1520e25995eaa8db102c69853db8c4e4f6aa19c0190016029270cc28d1c314c2620e83f4a47f003400f810ca2b303fc8c78fd99fb24d0286ec46720fa415cb8091dea103082c91b80110032139c27781d904ee0b0a80bc013000e0432778c46720a6049c85690272ee53ba626d8aa29dc73e54bc68e7b822602c25a6d5cf059603ac9a84ad783820a848ae43b7881a0d5c1db42bf81720afa45dc20b2a8202240c047d585f60d2445d8a81169a2e2cb968b9310ba21644fd8e7b12ae1f545c78343202d1f5624e92050f0e1e243c5909f0e021e0c3ea8b7515ae055c23a90dd29392b5e0b680f1029601d499f8ad68fab048c42e8859064242cca30818702ae573c0b6805501e245743ea4e7b85f60d2409a89fb1ba7042ca184b4d93f6524c085943112ad22ee17d89fb02b20d2417e88bb1ba61c347fc87010f0e3ee45c38b4d28562e2c24e816f011e3ba426248bb85f60d244fd88bb01222e1ca158b8b16ea48c45c98ee31cf62e3a771d0811dc53ba61fe8411080a2e348ac8b889dc705649ab916b01e242b44ab4e7b8946056431c92050f121e2c380878326ae45ac078895726662b5c0a5853f1cf6198498497f291772dd49188b9302b2128c0b786ff0eb2427c45d8b8b095a) (q (ReplayFast.packedGroup 6 0x541c8ee928520c2182c30f86252a464e0c0a880f1281a1d947fc8aa51076303a374c24d257654cc5c6424d904e1ba4919933106160c9c2d58bcd0316048c57b8b8d23d607343f6873702ae1c940c080a704991ba60c58335060659045e681c71c7e0b5c56d46d185761b44233882703163ae48bb931f09ca13b40d581a92c5220fa368c4a3240a1e4c3a09645154919b6305928485ef305c024c2bb066a128c33692050f261d0441e804905ee0cf46d2920b11010bde233923326625e5c19491dd250a148c30586250f46548c9b1429f81e2041685680dd02a1012625e94fd094648143c987411b86541c0938789210a3f7438084670c8e0cf41a0830b062636948208829105a09b408280490c160a7c99d95710d2642b40a8908706aa2a7c2ba80df07a9012609382cb08ce128c33996470a5203c40ec843102da464c0b4804902b605743bf869700621b442bc88c0820b5b5c09382b304f604d425181dd00ea4c9480382f701e2041401187350862464c0b480790dd21dfc34b80310af202526e1c4a3240a1e4c3a09799067920f675c8d3b01da20f4b2084a3240a1e4c3a0833d2c8637d44388bd0907b119c8d78625107934ee0c5882708ce45dc98f84e509da06ac0d495231c1220da4cbc48b030120f641384670c8e4cd433a47f789020602336c7f705760cd441e91652f2e0c2c0768467094619b419491dd250a4184312952302a203c419e87390e0205b40ac8aa28cdb1fdc15d8335107a4594bcb80ed265e16ac18584670c8e128c413818b2bd634ec4cb80ff17960b3c19c87370e721cf43928fdd230e4c1c33685370bc617a42ba86a7230212040c080a7017209340e68b0b08062c524cbd7131c4d1fde15d883d066a4594bcb80ed265e191c4cb832923ba4a14b64850d059207e43fb4997866a4594bcb84672a4e062c8de483d8576191c13d89970576119c41e8b41024e370a8dec123263e053c037810d003e4a328d8c0e107a9370e0ac84a31b8603c407a80fd0ad6054402f831325ce5b8c19e9343015202b421f87390e7642148f48899112a2bd4368853d07161bac21683572cce02526e1c1591b8605b25a0c15916822f2a41ecaa308ce209c0c58eb922ee139427681ab035220f42aa8e08a2970b5c8244b41861e047c3894997971626566f68c1a90eb2faca998b8090e303fca2f47fb88c61e7234dc4630c8e04bc1938b412d621a6a3f6d1ab237a56123f4c3292f323992382c0f90e091c5e18985408e0b441c9de89968c1f2f3408c82d927b2305a2d7cc1b1dba2f421b6d673182e59cc2038c0c85770aec1b6819308c65c042d7864725365adc73545af81f216ba300cc132f8e30222d7cdc102163974152953e8aef13bc2e843978b3a46021b6c2bb06da0e5c2bb84a3240a1e4c3a0964312d115de15d839712f9141605c948489970c34b2196af1b210e5e1b680f9072e441c3c5879321d61d04a008bcd07ce2f44919830b06790f9e42284a3220e1e247ee97cd0a0a0d5407c878b21d65004380887110ea42143c387590c1e464c8b581690d2e1dfc239815d011e00c42ba85790aee2f1c04a83d50dd6105c3698bc90b5e54b21cbc0f909962f2a1cac0b923610dbe07c84ca86db1c1430089790ff625fc19392331306265407e80f5094648143c691870f1242143c387590fd21fb438b80a7017225ec20485b5294e0f9c2388397072a0db41b795dd0d291c5e8a585ab0e2e24d42088b448e2f1044a7d8716968b14f42f44995894648143c490851fba1c04193812f02da10c48c9816902ae0d5494986968c031c143fd897f094648143c483272466103c30084fd1305180625192050f123f7438084310c02260a3fdc97d0e0b0c9c91987fb132a1c1460b930b18411c164ca87052616441c3c98741064e48cc5a28b7315f52d1619392331156128c88387891fba5f343c691870c8e04bcb58900708222d1423f848124424bc40c492530b56033c99c85e8968b104445584a3220e1e247ee97cd06aa1e348c387010f0e1d645a28c130b6a54b42f38473072215d4979816aa617128c88387891fba5f341aa90850e0203e4193812f232645ac0b4869702ae4a4e047857526160624769c0cf07a91c1607c8327025e128c382816d02ae399ea9a930a8e0b191c193812f2466306c16596b109461bfc38187050e021d643b491870e725f341a0835505de2bd480381d31cce11fc240922125e2062406180b9019e17442b183d49ccf226c5a28c0d0b6a101c1b494fb0bce0f8c5a7857507223b4a5a2c0b9082e0e64b7487ae932b0c9c60280f9025e128c60191070f0e1e243ac870102da055c2398189014e02e4a538c008ff703e4193923309461fec60b91070f121c047ee97cd184218041d681688ff70e9407c832724661fec883840f0f124a4c380860116891fee07c8327246604bc2518c1b0af21fec0c481570ffb385c0b647fb814e02e47338c0c85770aec3fe87fb2a76106c1fe84632e0248cc1858685153e191c0ac8541132a0da4b0649978f1643aca008a928ff72e643fd8921066a067c342864701f2370408586271c62413c337955b20c22a7c41797068ff748cc19a819f0616150425196f524660c2c34286470c4e38c4827866f2ab64184b2b87fb132e5c1e7e191808ffb0aec3fe970708c65c044bc5715861e4e62b83c2bb0ffa) (ReplayFast.packedGroup 6 0xf9c2938bd32dca2aaa66dc2d721bd15ae09184670c96592c856976f085603ac795447987ce11e42b585271842306c554866d8b66425a2b5c47907ce149c2b587ab20d654c4300c60b250a2f2a2b5caa31f6a1e1c3c4909f210a550c3c8866d1525149e233818b02463974b2490b7054a4c7c8ef866f0c92548c27184e52f7911e600a8c29002a0f9c23384a3183a22cc4578c2310e23ed45c987870f12336cbde8ff90e0242145558fbf02b24d5c5e9816f01e2049c8ee9285011e42b4992856b0c16037cbed806f2ae211e42938c0b090e1eca1f3cddf07ce399c4c180f907ce377c733846309461804b9a8aa88c033084aa581930b6643e43004e679cce19ec265897e9ccf128c07c973508c6166c552954b0326303c87c85bd2f8e30126efc01518460f9c00a89850e2e2aacaa581930ba65f9c60a43e787ce377c60d8e519f6a1e4c3a0960e8b5f16bc4c14ddf8cf6166c60b8fb50f12421488e897f0aea3ed43c48fdd0e021e1c84f84a301f25f340b48355011e0ec460283d5062a52ac20b8c0e87cf0054611801507ce261438b8aab0c96261407c8ddf183a38a69a38c0a9bbf377c305866f0ce214dc2248395183a3054b3987b18b6a1ec26efc8451839183e33890210ce90f9e30783e71851183e30789b287cf30741f3898494db29b45654dc395922afc41f8a6a9b4b0c5426596af067920de0ac883694db2b0441f8a6c9ab74fe42194cb38a165fda5ccc643096a3ec408f8ff4927b03fc49e4b6b8622162c4964b6782320b649314adb8b662f3249ec2cf2ea524e66c5805290eb056449c8317127a2df4a988874927b4e648748bb492732edcb8a8b829183374c48e4881925224bc4968b67123d166e2d983150cf660022c5c0f916d5132e2d98315300100562c584cb0b360054232812710f652b4bca8199183e301c57c814f02a603c402f883f8a7a502a3b1c6c506161d8a41ec1270ca6556c193869b0316061c8ca80b902260b022cdc59b107a0054ad58c18907b0054553459b8b165904265c83f0996162c0cc94f889fb0bfca2d44cb802a2f3c26580150b35132e2c5883f002a21ecaa58c1f0b1652b400a8c25002a20f419e87390946301c60884cb080613f22cdd6e5154d16362cd858c88bf112c22f856a907f005460c883d2fc51be61b483ff0df120f61868bce8b1700542c58980907703b48194837a34a432c8d5458b8b16005441b86ff1ff24adc553483781f2128c0b687ff82b22a9a2c5c7ff0b1620ce0c995ea904b1a3c30d959a8fff00543ff89808c6b101c31a47ff8ffe00547828541154d1ffe2c58015179e064ca1580f928021bdc60387ed9fba55223f5c41324511fa63298327025e1b142488e668b17162c00a89808b171fa400a8981002a128c07c858b243a306490287890e023f7484297cd184a464c34b816907624c2c603458b802a162c5e747e9802a2a9c9de8c188e6b02e473d4725894644ac83697cc8d37194c19395028b173b7460c44839b6a39442168e5a855f04bc0c34057a48a162c89b404982d203e44c040158092005402b426989464cec21b80ff1511005600a864701da4cbc2fa94b8802b0cd432394b9002a05d42fa8482802b00547a4882b20550056233907d1d7240ac00a826906ea171cabd42698246191c8ef8467097a11840c591f71965015e02482af00ae1a6c3928e9f04d2118ca9f879d0c1614dc7f1895d0dae256a02bc69b0e4a03b499785ab1d3e09a4bfc891d124e015c49247258d36042c07c833501da4cbc74f826908c654fc3ce860b0a6e17cca9d94b7060638a2368ca6125aa2a5a34dc4630c8e1a6c8e5847f0d8a0c2c36887ff28591a6e34d86d184d2044c74f84632a7e1e743c7860b0a6e1fe436b87f48d371c9434d86d08e4b09a408984630c8e6024a9f878f0c165f0c3b78741106e47ac43946d184d2044c74f84630c8e60243c7882525aa20ca304c2d721510abe02482af0c12042c19a8175033e50c4076932f0b8e16ac32386d101fe3f8c6d98db50c160b8c18192fd2b0e24e449e46d192be257405784051ab5182615791650c120c9c19a819f1ba62482304c2af00921b4430480ed265e171c089916506161c943f590ba8e4b0cd418187250e6a255c43882cf12e51cd64af82cf12dd1c960858ddf01fe42a44af46d181f203b499785c70b56128c304860b086641943b2876f08e61d6436f9401179254b45e5460981da4cbc2fa866e855f012415786d102ea3d243048627066a067c19a86251cb91b4619a8175033e1fa215dc2bb12dd0abe02482af0da23d24304860b0c4e1c92304c1090a8719bc2a1854920b6436c304472592425f0c7ee8aa315521e24b2846d1866a0ca44158f4924590abe02482af0c8e04bc19396b12e9e55fc2e38112855f012436882ae8dd3581c4bc46d18092189cb7f81130cde0424bc442af9e92097419a82af293a189612b8304855f48b418582af215218944b482ef15c5189616c82d712690abe1578bca85770b5c49e42af92fa03e415d8af4821306bc006801f0352042415742bba80246448f5405781fe5f1a024c2bb00ae012217bc4e90aed015e02b833505ed120e32386c9265e120c19442f78c8e119c33a8deb03325ccc7d3847f20c2548c91a8328849b436c99740498576119c25e804905ee1b44076824d0dd24cc45cc81272dae))) (q (ReplayFast.packedGroup 6 0x5cd2303c58b002a181c4c245318a620b2a303d7e91851162e2938921002a0f9c29386d11556192c2c5860708c63a7c97587608c0f03e4251860714c6019417790668b1703e400a83e70a4e1b4455584a326922a8c7da87890e023f74842843115520d5430c934702d215d42c58a9e8da30f9c293801509462aa455586d1123e21743f0908a8da3149c554801515560f9c39287052eae182c5e58e9f25fa1b42430c95f29fe25ba3b0c4a30ec224b49e289248ec35f0c3b487cd0f2229ac96a8abe8c0f0cd40cf892914ce03e41778db30ec2181c0328cf88da31b4442ecb6b21c65d5c16b89188da31b4448f45ed812203e43284527802a149c42e8861066a062c0918467029e4c7c91f806f021a00842b585ec90db087469e486188ce478c091833503164c7c19580c9030d21761f397f90a4e00545c1886110ba30a45c888ab115224f42b58bd090bb21c4b288787213e21b4aa1885c90db21c4436886f104e15ac6fa8ae090bb2dd442c885d0ad5218660d8c1d062a4f0c43188610ad622b25c1c527002a36dcb258fb50f121c042518335170536de803852699b722ac454917697070cac0c58b82976f0c345e94b83824648ec8bd90b6915b209c9e188ac95c32edc5708609170522b656c8bb516fa0b5ca5a452787ce5fe42934725a3865f0c3b487cd0f222f42328ce1702d118fe33d8cda8a4f0f9c00a85270c7e1c944568db71f6a1e247ee87510e02194469dc4a312f25adc218840b01fe255cbaf89491f72024496b465195e204bc32584af2a224614343865095e33ed43c487010f0e427c69d8af11b6f182c31395250f4534ee4b48979127a426c4ab84752ebe3ee44a44af1a30a19e484d8968915b18fc4be4725930a18fe251833501f2375439290791f6a182c3c487011fba5f341aa88ad25fa2bc437d85932ebe042c701816907620c5431f8b8695e303e47da87890e021e4c3a0816901222bc4458c2ef22f922b625785911a764612392cdd500c203e471440618e4a03e42518335074a23746db8301042a408430597c30ede1b7c38488b1115a2e4c172806104ba2bf2810c59125fa03e42518afd05de01940a286f70e023f740b497cd105b023c1aa96088e4b1c9407c8bd3105a302a733c60b28d11c962c8872517a5375660e8b671baa399c97e8c0325aa2bd26eacb671baa399e30597c30ede1d045c583152db937568c286872a2212bc44b90769b6f164407c909d0d52123430597c317b61dbc047970c96cf2d9c07c83350c4e5d7c97e88dd0df636dc38187692a92300a6dbc1690122300a5b3cb670b2236da5b3cbcb16ce300a6dbcbcb0e4b12bc07c91c30232576416c860b0e4a1bdc8c283550e0234ee24691cf07b12b1604881690e021ce419c482d8232576416c872521da1bdc1d68dd4905303e46fb458b811e5822293c01507ce20a4341801507ce20a42938c1b12fa2f2c32583151102182c33d858b0e721f5c19d86b929560bbc2d58c0d15ea02e43ca854f089219ca2c5c0f90e02473c07c84a31fba4214be69549223a0d542c58c02905330a44c284a301f23074b2887890e023f74842919302d25f3434b8e67011e0d542c5c5752c11149e15985270b5e5d5caa187dd21aa3ed44be45278b1626121f3c3e728ea149a31bd6d72a0e15aa293c0150a4e18dc6118683862a5f8a320c3392086219231fc2e501f20cc6198833b08824c6a31bcc170a4f005425185270c6e18fc25186412982595a320cbb7158a02de0ac8313016e46aa31bc5271b6e005425186370c7f0c54b2b8da501fe2e2a31bc4a3183a595c18688b3115e2f4c2b5c123097e119c0c595290ad6058ca0245279b6e0f9c347801509460cd413d862720423ed43c3909f1a760cbc83e83150b665bdc8cd90970d7218dc320863f152620b4414868320da149a83ecfb50f261d04b228aaaa0db049c07896469a7740847da8787213e36dc1f38d3b2dee18dc6f64d3b9b6e005469d505b8c965dc2810c01520423074abb8aa2a043401c6db4e518e82562a6dbc0151b6e39444c24db7802a36dc82d90209feb14c41644db7802a36dc7fa906d1ca339444be506d802a36dc7fa905b81f236927fac98501f2128c5e98c1d1f6a1e1c3c487590e023074097965702da0c2c0ab84730312029c05c836d256630526dbc0151b6e0dbc4c24db7856600546db8ff4a077098ca645021983a26149de8aaaa00f225c44d97bc9a7722cc69d4125824a01a40a94ff592fa25a47da87930e822614188833c9f7f12bc86c458b82320b642c593d906223072795c35715093c1618b97d29dbb0d9c1c54e7b89564b6a154d1a1055139de209927a8a63118429897509103128c4404db78622162a440c7bb25065f0a30ed5c10f8d149e7da87891fba1e8c30e843088f35d5c3d5888087cf00541f38479295a06642938db72f2a42b491a80f100be3084604883f15f536de2518db71cee2aa457d914b17a139de0cc933301e22aa481d8bd09b6f0cd46db45ed8246119c98f90b700de48fc2f64ddf8a7a39da536c199097229b26dbc1991b6d29b6aa5856a8a4f0f9c23c8a6d0a4e0664a568ddf2f2a42b491a80f100be39ec3e98aa49cf71f4c54f883f14c5377e2cd96ad154929b600a83e708f2149c0cc94ad0946377cbca90ad246a03c402f8a6d02b205b438187691ccf55246054ddf802a) (q (ReplayFast.packedGroup 6 0x1d2e0e88c288cc718f439d8783223d074600a81d1066a5f940e88663062600545f5897f2eb6110419e873b0f060f92331c0150c2205645f583132a6e0bc412e893483a3005430881d10cc61d2cab194ad10f62a949258a9e8e9707443318beb10662482331c0150c22198ca56819910f62a5cbcc874b14c12a5e0cc94ad08ca0054251954b152e2f346e382f1263e01d45714dc7802a18445e48bc70b6a100c2bc8d55237214ec5714a9788ca184431e82db22c603c40a7466397d60054331896894c300543088a97179a55c43e787cd0eda1e0cb30938901e24ccc53046638c22198a0e8c1d1155611940a2954b02262e4c45791768e970b6c3a595ee8f830e743d946df9f324b147d146638c7a0b6c3e0866283a32fac4c24145816e005417381450a7207420a2c14510de1b7a6dbc7f722911b7e5c181451b6e09ec31783350dbe063cb1c4db784f621ecafd46df828a0054251918f22aa1da423a87cd2b0221ec5644145802a463c3b786df01fe0b9c6db8921154a0514032825d14c536de07f827b0216064c6d94875a6fe2a82388c7ef015e21d43884da58b6217a43d38759213e4e02435c86b2f35366649d947690c302744304d5583164cb2572c4fb15c934ee193921292670cd44994d2f80f634ba52fc21d14bd34c68c680149a57097c9604cfd864641024f4c2fd13d133e60148dc697d744ec00a4b838cb200525b5c5c30b7e171c08984f8857f171c15f848d1e5206447f84b67a66216fc2e196ff0226415a578cd5504e52b86010970e95b713a4bb64a89894a4d6a449c42111250b1625082c494d7062cb954a5f80f634aa4cac3151839257e0d58cfc928738ec354493d87fe4faa435c65910d5249607d97a4923f3b1c6cc82491e3524666108c130dba3022456c53b1c6921d63af872490e31d04baa438b8a720e2a437c4ad2e6521862118ffe90bb129c04893428e4b0e4c392414d8246062c855814c90b70d441a9961e90af451caa1414f8246062c0a74841881e3a5c7dc4837a64619ca3fec463239611fc99784630bea1e72082c12708ce04123b0c113083a24ea392c3ff25651c162bf80912d1a507c23996008da3047c2088d308c7f16d4b2e46018622213a1bad1b306e9162e61185b51829152611f8f028a4f08fc76a438987ea044a148c57922cd09a625187fc80930ffc1c44015802a0124148819908ca47bc14881992c9101862d897c6802b012400a82690522119403081990a92451412e85270b1641640788f048b171f4c5f7454985220664134831702b21194b728f050e260cf407884410e6e416484f96f71799149e82487ab05ae2c9a00ac04900c22a9c148819908ca005419a81230a4e109426784811b2a060419580c926b9149e148954b022611940cc826900c2149c5e7905922ee03c46d288f08a4f09a41598311052211940cc932d0246552c089826900c20cf439c87010a4e45fc8c945278a4e2b6cc004527a1be0b5c4209176809309a40308049062e15044c0443b9a960d5c7ab404980c2260421d8061154e0a4421280612a9647f4612826900c219ec18a80490fae52ac608404980c2128c3808fdd210a0124be68619011e0d542ba83b107aa301a21dc0611302018460f80f91b4a09a21f3c60b075b120487a42a985520aaa148c2690d060a4215dc2ff04c10a460308c1884d300540308c2681570c4cb2b406187ce018469b8549075a018429383e7002a128c1348159062e0a4415d90971f6a41a49cc87870f121a047fc843b1fba4dec08e811b2a66216c42b8b75250a182c99d913d06b60d541ac8b8701563f4c5c442bb84d22e2ca7f86011fc50a4614895312a662e42148c31702b2119c148864b05763f8c8d593c30c161c0433987390a9e0cec1718b1c85771f4c5da429190ea53fc9e18bea84d3162c31f92850c160a447da90790f1203fc7ee826921ba3caa148c58b250a182c32583350576298c093903b052118fe5518607950221c455442bb8c96119c2a7955d0ce6180cae382ba8b1753142c58aa321520b8c16b8a7e8523128c54480ff05c60a422c5c25d14c224f452f454980c20f9c69b8061075a15243258ded0b160c5cbf1864b0fa626522c5c527075a2aa418a8f31154515261d6852707ce005419a832d298a162c303863f0c4e476c2a4847906ba3e0c7bc842d2fa518fea628bd102b24e6460d4607875a54c42d7c7ab1795162e2938015298a0cd419683e70b162aa4549934d14c60b5c79d458b875a149c1f3825d1f8e18fc54944798b2246042469394875b01841f38d37002a149c03083ad08f2307414fc467024e3ed43c48701053e4d5a23cd4c5183a05649cc8bd2875b00542938aaa857701d4906406187ce149c00a8335075a5fd40cf8061057625f47da87890e021d447ee8d3b11ba5bd215dc4790b160c5c03083352fea067c1968af11c8221849a682ba8b172614030c4792fea20dc03097cb16ce2e2a030c0f92fea30740308e2888f3248419a97f5033e374c9a68e4d05de298a1d6c58b0c0e1b441d6864b08f2118c338860b20d6260a23cc58b0c0e1b444be953113050eb61f385270b16181c3688015066a0cb423c84c11d3e109412e83ad26d257cc1ae43ad862e128c1d68973133a250c1ab82d71e6d0eb618b92870f563de47be83ad12d911e62d7953108f225ba368c4a301f2) (ReplayFast.packedGroup 6 0x5864aad96112a1a1bec7dc80af18a5047619c86e903ba012447688eb02b20054189871718f61c4c19e952f087e110408d811d0e721cec05487010f0647a4251934302da03f436686e100960e2a38bc33904ba1ba60248b1f002a0bc40ac83130a7e4702352c4af082e48a49d0927a85770aec79645ef867201245a0407b8bde012419c8c1b00920c4c0ac801509525b8c9a1952f067a10fc220811b023a029c03d87390e761c047ee878323d205b4016889511321a0c36680af03ba1b84606804b0716494460b92d118051a0e8808af48c830124551433980922a8c160c6a50d061a9435984fd06721cf418a818b002a012444b86e905ce0bc45c582c115e90ce63598123066a0c54195818b21561cf4a308187016a02e400a863900920ce438b874a867318e419c8073004621f447082db0c810ce631c961d0672190439d8b1517ce1e0c99f474b8c820054024871725a62eaa39ec11301724c247c546e98c7253b484886392f66219460b85ab1e523032352c4fd002a1ba43a5918d0d4a218447c86a592ba048c10a818b1176009c88387930e8200548c6849d170625d44388a6126661cf435282db26c22f324aec18b002a463419a895d152e218641e8860952f005488387930e82463412e8a61aeaa2b8a4bac33506562edc732495d842a433a47cc83b11f11e5629c96788d4b38fc72382a50d4a24048b4473d866a431a374c74b0f2a13f4b2091070f261d0400a86e904a25d5459e46e990e2257434291070f161e0c00a83350df60bfc39e86e915c62f349c48f390c16103c5758bc68e7b543430595ef15c60bc439e495d802a062c4ae933301e23934be482db17a1257688387930e820054baa8d3115c521c688387930e821e247ee80152eaa463c5ba47958e96005427e879510e223e688387891fba00548c78b9290e3062c72682f110c322bc45982c115f91e5619a832b176e062c732474b89fa1d2c3ca883d0bdd1f0600487c08feb0bc457a47958e9620ec2f7474b80922f2c27e801505b61cf60c58e4c8e2f0b9c16d8b7c8bdf012460e44fd89fa17ba388c67b0efd13f600a84fd00920c54bc9897c89fb13f43f489848dd3441c3c987412eaa00522f7c0491a710af60ba82bc89fb012400a897d220e1e4c3a0975512d105164388792809300543a5962f002a17bc19a874b00925f9425181590d1e051418b84fd00fe435ca9793430b5616c4053809112f65d344bc44fd8bde00543a581451fd20cd4bf282511269051600a85ef0bae2e0c19a874b009212b4bf284a302b21a3c0a2807f2dca1ba4342890112d24544379830b211a16ac19e93430e7a461c29c8f0b0436178a0a2c0150bde0cd43a580492fca051417f86e90d0a431427e860b249625e2374c015066a1d2cbf28984828b005419a874b2fca05144ab45ef802a0cd43a58049095a5f940ac868f0bde0c5c530871100fe25fc21291cb08921c5cb5b89791f72024437f88f9282655ac37485ab014e1e5238bc015066a1d2c02484ad2fca17bc18b8a6109461c44347807f12fe164443086b302b205d4197820b1f025a847834711802a0cd43a597e50bde0c5c5308a968bdf1c5c4ae8015066a1d2cbf2897f0e965b940248015066a12b4bf2815902ea472c225844d0bde38c44ba8985095a1a147a4845b248a170c2df87d30fea1c443fc4975866a22e44c245ef8bde25d254bc25712fd257600a83350e960124bf28159028a25747e78a611726588c5ba495d895a05d419a896712c2116c2f791cb12ba113445c871112b523ee1ab896c8e2f1c5c3a5487585e247e23a5c74b002a23ec54d8a9708ca012425694ad0332133c20d8875153d2a6e3a588fb154a21ec54bc74b11f6248418a833091f701248cc88fa8b1f3f742c74919880e246247dc015152e55f454b801505e6064caa588fb0d66303c2e985bd1c912a5eaa58015152e55d44bd475d8f061d7254bc8fb12fd246629c8da491f747f402448f99f1a4d4c6be48e3a6d2238a3a5c049095a5ccc3a548e3ac361a9a3a5c0150e96238c47c8aa5009212b45c1890112420bcc8ec48f99556238e02488e30d0a40cc00a81930cc63932471c1932a961d2c00a8c23130a30541799257080e302c2108e4291b703e413447d3ac223434353474b809245140cc842525b2113422591fd095a1a3c00a83350e961a14362830b0fa65d6403f9617124222e407c82f3158a2a7a3e9c14515011d2e02491fd1555198e16d939a83a33a3c98b4049802a0cd40e880490fa60c5cbf28a9683b718446ad40498cc6076c0e880150e965cccbdd804907fa602c564404989020664a568465028a048caa58d950302044c05388f917224d748bb805f11b6012447148f983a21acc19a832a8cc7076c331874b83b62aa40e88315002a18e4aa58c1310ca1f7c12e874122ea2bea331c1d1062a005431c833113625bdc821960e8663005407c82f30661076e00a81db03a300543a581d1066a5f920e8c74b08ca07440a2887b295a066447c86632ac65e5482c935d01e2017c6e1466383a21d2c00a887b11f62b24bcc8a9b05b6198c19c48fbaa961d2ca5681d11232005247cc46515a223e447d917717851d2e0e8874b06262a5e5308982871714e495e838a94c3542c00a474b8e9629840e88833155129860e88aa90326074400a8a612c0a25ca530cb710029)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56400a89592a12108413489868d9f5f945ce44c9802a2fd221bc36f099206641b743a987da235447088c1128a066c23288f926220ea45c880ff271a5754610843717d201845f2443798125cbc60943a983363f9c24a9311075211dcaea84370fae445c5bc8bcd22262dea21bc67b03363f9c24a86590d9d0ea633d8159096e03fc30d87910f8e1f3c84f877b0e0e1db488b8171086e0ea45e3494587da066c23289452a724d74078805f12aa20fc4ae94ad271a2e9caab8bba907f11940cd935d00be54e407894ad271a5e546328c7f107e2c9a4aec63925a60bacbca8afa92ab128c0ed93c3171d25160cd894492a730949c682c181fe128c31c82c10c2e2f3429c8af28e5b19ec31c81db0c2203c44268f450e59251631789451d062e440ac91552356511c89a86fe928b056430987ab16e9230646a86411306118c4608945033a43e4325895b253650a24a2c15921d22552320c64112ca258c308831f066d1906320898291c323845c948eda95a4e345d49653177923861f688d511c223b44c248f9824e192c9ae96c92d3123b661480ff033649cc1fe9621271a57546118c0b182a15e491248eb9846594c60548e187da05648aa8c2691ab1c5c36586cd118305643094865a2262f5a309c61b2356454c3c844fd863e13f21f6c3ed0c26219446a8b8b07da184c43288d511822d3a46ac68f00fe234e17e8829826a20a2460c13511330bf49b948658e2e0fb430988650a8921c62d985bd1871219600a8a9d10ca604c17686e090cb03dc09a94788c270fb4309886510e22e2a44ac321032245c2438c3ed0c26219460d83ed0c262194438487d8fb243cc3d2487182be3072432c13510ca21c40ce88c09053042c414487190e22194231887d033a11dc87c927315922afc20d9257158521f64328aab02bf19ec0af4875aa9611dc63a9257190521c64328871151a2a3c54884a901f2076a438c0f710ca04d4085862f10d6381a432c195026a374a42ec67b184d184e309854510ba1952430d0eb27552176365885d0bae552c0c983030ba65ffa42ec0152ff22fe23fac67b002a16c4889836926022f523f4c5b106d24c023dfd3ab1789184e1f687170dc2184c8d386cc8c2700545d08c51189e17be30980f71c5e1ee437b92e287db0fb42f787bf04aa2d3a3e5c2eb1e591efe1f685450bdf1a3c03f85ef292600548cc8a9c8f5b18e425a87be8bdf24841b782fd00910fb61f68b4f07da2d5400a8b490f2a1eb4b1087cb2ff217bc2d283071eda4f0c5988b348f9729bc9e18a7c8f5b254c9e189448f2b0c1c5aa862f28963dc22f7c01516921ba42f78b468e97186c30b8c848e73186c3c846cd802a2ff232ac0151539045e839811687db0fb432a897d0a8a2a8c0c68321049e45c232ac6550d9a1c5c3748a808e2f00545c246cd8d9a1ba45558aa90df62a9c254953901e2076a37dc19b21725d92374c19b024e0c8457087ca8d9b005454e801517fa29b436586cd0dc115aeb6b856a8dc300545fd46cd831e13f418590b122911b2e00a8bfe8cab255c1b78921032a42cc2408985130606547f38641930212a43098f4d207916b62e98f6e87db0fb45e58c1d18362e2c254831b0d95151600a8bf687db0fb42a2819b0b5a0ccc555939d0c82195454c8a7f0c0a0d2c11487808cab16b4555939d15021b345544641a73a1a0c54784fd155116b632086550b5a2f445ba867b179e418c07895a08b5b1954320938d0b5a2e449af819b095219ec99487d70d9f421434b8b8d171e15e49888b868b5b119418d86cd1156309445485ac8d9b12a4365d3290fae186c74346558c824e3432a8b75179a474c5e846558caa4d7c5c886838c220cda32ac639058119065e985ef9726152c2328c27115e22cc2d6ca6b2f81152e31e82c08a8b261425e895689fb184c19b44bda786260a1f6c01506de5bc454e438b802a2fe21b7c01512ed0d065688acb2ca62b0219ccc470af230c219bc4a920e90b0616a92d282ab15e44c3404b83363972024c1951cb900560aa8015066a01240258135057905560aa864102aa0b02198c65507d90b0616087e900922f2c1b7804a8583012c02489950662307215dc60b108907460dc82ff03a1055688387930e82012c00a811d85e60d0203dc63d05b6199a025c07b2b56012a07ec25715a501ee02591070f1a461c3c987410f0e427c00a82c100f62a94bae975515562a4c32980fd06165b0c36440fdafc6012a03dc25d00f502de2a2854b16d61b2a03dc04b058234c4531404b80960ce403d831702b2005431c804902aa21746068c0321ae54bc2d585ac80f701245a78251002a01243fa804b0672005418b863900920cec39d87830d05012e03d85ef0672047415d84fd04ba056418987ad01e202dc71881270ca601d419b932b2ab605643d680f109461a1425e82c100920cf4a97871326861ce439d80ad015210fc220808f0e023f743c191e90d9a012c25784270d49012e07e80f503ba012400a8539071646b402588d511a61b3a366c8e50d4a316cb138fb90c164c5c5b440b7809202dc5c5433782b20124b328c0c857705640248015066e02dc36687f5009200545c183350ab21e5415d46cd97662b641898874866f194c34284fd024e0cd47a492470de6170c2df88b900920c4c00a80b70fea05640938049066a33c419b87390e02) (ReplayFast.packedGroup 6 0x1244be417f863e4ae4b4341178a8a01261d4813f022e01240bf949305821f54a66843b12b50b06a4984ad02b20b04a66937301fe0d248a28ced24ea0ff418483ed22b215f491289a287db266c30b90e4861326648ac89ae8583524c1f6417f80920c24232819b05824c4447c817f271a5754b6c86412a322eea320c2150b4a59a45d1857f26e905fe0cd927307fa4c440ac8215271a57542d293c30ba605fca8a8fab0afa2f9462c811f063a4eda0bfcbcd18c231bc08f864302fd184e048857d1b0d0b060cd846502b2085416094ad09464e342d28613166219045df8ba701220d5c206937f175e106c6bd93531f0d190633d872d2d1a2e92309cbbb0e5a2ee2160c159295a128c07f938d0c264f0c1608c65107e02445f7840d06ae552418e86432ba50b069c680ff0c720b0430b915915e65e54b2c4613a78631848ac8c7e8613056432086e912ca19ec30983088dd3190410a861308ee042c2d2870701fe380a184d68d12b5012618494930dd224743ea80488dd30c24a4986e902164dcc07f834924ea106c2eb85d31c091ba6a4984ad0dd248e449546e9a92647f44bf4309842a0c24232819b094652b4374877b1662213447c87d114fe2a3c54286430cf602443ab95d5150d21363bd862f042a175c2d28b31060e3dac5c88611171d1dee3bd87d108ee2a2a3e8c19b24e6085442685fb0b491dee10a8307271a2eec3178215271a1694afd93ed17451ba6a56821501fe1dec2eb85a50fa21ba44268abf012215f46c38f151c0521360cd8fe709020854091906310ee06041838f151b9e550444f46e98fa208542eb85a501fe18bc374886b157e02442be8e011e2a3612374c6e912a51f4610a85d70b4a03fc0cd84650c3615ec3e888f91c063eb47a194191c4a4b0c75e47d1842a18bc1838f6a8ef74f0c3bd87d108ee2b223e8d7f918411dee10a862f060e309430b8f7086130854184861308ee16940ce8e7f0e0f1dec4d8857f13310c2618487068ef715ec2be899c8e0f18bc085870712ca258c4ad8e6f0e734844928430989460c2439c896512c6258433d874b8c72184429c884c8e7318bc085870781fe381c27ec61b0c2e26d2184d3e3032a24749e1892c822f0ea409f8117061213f43a6877a8c27118cb8044fd861212b40ac80152e66263c8aa89588613056410a8015061213f439c86130b4a22643a581990e0e2e7c5ca87ab01222ddc6b694332edd1c1e10a8309002a23043838c3301fe02446f98f151ad91c1e25181590cf61a5c84a87cf0e0e1f42460c1992f2a48d4856976f1e5e4a940758eab04fa3c623e8c01517aa03fc9a0474b802a256408595091be5184e00a8d3712b2184c4c8473989fa005474f94ad13222634367c67b0efe1ed43e344fd842a0c2400a84fd2fca52b43678c4d1862024447b862f1ade3c5494844fd802a263c4ac84fd1321045e1d4813f0e960dbc3a68015022e2a0c9e18ab6822f08541848463002a29b4a568d371a4e552c2d28899022e02443e88d6c822f00546198b95185e30ac5ea867b022e1ce244cc8990af615f46194899989215fc617474b827e1d2c1b747eb86ae30ba3a5c86f042a005418488f70c5e1d2c72d47d199b250cc78a814c8e9700540c78a8324162ada21bc21506010ea609f83a9086e307237ac215060d10de0ac82150d962614a49819b086e4c4437a8bc317524e342bf96d90b4a4dd237ac19b24e60ff4988949301fe11dcaea86f5190631a463a857d24491bd607f86f501224d042bf8a888deb186c8418c6289b715fc94c4437a92610dc5e188ed178110dea49815901fe1d2c9c6843722b24d0464287090fa2569221bc437295a31a221bd4ad18ce318c8c7921120fd0fb69b983b9869242221d4cb93027e307410a86cb077203fc1d494930df60c1c3028f351bee3c7c140827d1ee2506475843a988c624bc1d497bf13710ee63658985292618bca49874b042a0c1c7b843a9895224bc0ca97c126220ff44cf80910afe2a241dc9340827f0fb41d4813f09b610dc59987eb0dea2cda3f5c15900fe43a43f58b2c8deb10dc0ac8b3323ce01fa21bcb4f086e01fa26dcb6d1676482c03f413f8dea0fb41d4813f09b622644698b90913312a437bc0f92b611bd637b83ed075204fc26d86f5026a226460d4791a0724a9a37bc3ed075210dc26d46f581ee1e4409a843728b226b430586f511324f3c5e846f590520bf4bcf44db972604fc1f683a9026a1bd444c8c7d07da0ea409f86f509b6340a37ac6f50dee1fae9e787bd8c16516237bd45911a61d2a37ac0f7026a056490591ab0e0643ac9d58bf105fa5da209fc3ed075204fc2f7c31f0a8116be18f811502b200543de942d08da1c547e487df0c721ae42d98c46827f0ea41f68015188a2e8409f8c4f0b5e3144a9d97f5083610846258c3f24ae30d22d7c01524162e8209fc0f7022a056400a82ed0bde27dc09f8c51011e1bd437b84ad1ff21c040b684a7186a16743f5939f187d10de18f8d0287530ea45a788c1086e16bc4708197204d23861d4897c8b5f23041d483ed12fa30742d78f350c0a3c7c5c5827f0f222f2a2d7c3ed075210dc60e82fd0b5e306a46acd232a9123061d483ed183258c45c547cb95ea14fc3e5479182b21e4489a86ff232510de2a283a987521a3c03f843705fa524c9b989568f230c74afb477baa76)) (q (ReplayFast.packedGroup 6 0xf3c6d38feb1e06085c1198d70879f29847b78eb103c20f3c78182170abb35c41238ac4879f1e1401442cd9ece08460258d1d070a5c741e28f5e83ef00a40fb97af005207dc76a8f6f1fd62cc20fbcf6f2052369c3c2895c83c33ac4014804b074a07847b384ff04223c0c0fb8ed503c608cc6b88719284252c2119c3c9079a2ccc7af41f780520b3468e823303ee2b4456942cd80960e9467c871b0dda1c641c182cc84233ac40f08233042200a2166cf57079a35c2108ceb11ece13fc02583a5042240146b88079005e0264375857115a206d20f0c1e11e065ebc4a28f6e83c300a47b78feb1b4e078498a82cc83c300a475882331fd6369c7b78d1d079e07843c28ed4879f2b4c12488c0846700a47b7804b074a085411982251ae23c0c38c86eb0ae2091cbd78da720522cb2014cf6f1eda00a42ae83cf1e06086c3cf43cf842a2a5c76d900109be3b541e78b30952f3db4758821d0f3f03546b8455d805208547b78f6d0aba1e7c781821b1ae208e47b3971d1ff607d4bd6479fa0022cba2aecf6d00523ac410c8f03043a0854b4e40299ede3db40148f670aba1e7c68e8a971daa5ebc0fe821f15d62b4a54bd0011e06091c3d0c0c91b4d1e7e2ae8f6f00960e9457287a10dda0e0c7ab879f1daa0924bd78da7043e55023cfc04b074a07d48008ffb1e0608ac6b8807d004a02622aecf6f00960e9457287a10dda3ac42ae8f03048e369c38c80c51ae11c6601790248abb012c1d28ae50f3e15c47588cf91a3a17642ae87191daa078caf88249018235c238cceb119f2347402583a503ee40c4a298d7115a21c62014cf6f005214440ff8a971a3a27bc78194d52f592a5e7b78b3703fe400410f8ed515222b4a014cf6f1eda00a468e93151daa032459840299d623dbc59a8d71152e00a476a4a9784922a62014ceb1005240a46d390230dd615c454b95f0966b3dbc59a8b379e065ebc4a2d02912892cd61118b35165f3b541248b2e966b088c0fc8a9715a52cce1bf8f56966309246d340c18182369a597d5411b4d012e544804a965b3d9c27f8ad129612b3e0ff9781165e07147fd862700863d5c7b8842d1bed012e0258b1f159e3d9a58fcd1d162b2a14570c3851ebd2b3e2fc850b2fee540476a8f0304823dbc11382510ced2a365428ace812700a40498cf880972a2468e8f6d15c235c45428f5f075e012c546841114792bae0f38f3495c3036c06a8acf959e3d7a56bd48728fd2b460f68f34959f2b047ab8d1d260a143c565c3851ecd2b160628da695830e0468e4a9b8a2e08b476d4a9994de369a54bc1eb1e692a460f28f34951b0ebc2eb8025070a0e047b38f570bea0d847b78eb10aba08742818ffc95172a147af4a8981ba3972543c2471edd2a160718e5c94ff08fc6d34a7da0e657a2537c0cd1cb9012e0258a2103263972536d1f3146d298676a82491edd26564ca8a1a93ef286c4f9c3151451268eb8e8f66932b0c345054975895a568a44ac5b3125d21fe0918db68acb101c2068c528097012c43f89c31442159443d8975112a1094955847f08c654ec7a486f30b8616fc50d89071012289c08a91af2e0a42fc4fd4975912a21ec22d8a1b144a241c50f811512c70bcc189904492c3290c1ff8a4a92bb091c781495b86ae271a4aaca29211e28924a9c0cd1b4d25161238da68097012c6a58f5706ae2872497ca570b6a292a495c3571485247610b8d7091f3531c76a48edad82286a2b2cd571c3d012e476856500962882476c9c30aca288423288950332043c4768a3d14a60d5c323929b1ead23b60cc810f112a23e450e489594365b0444a4565923a23b45108a271446287448385791eda15944958a25049e3cd417a89d6925716944358f6c923b270c72e8a1b11da067c50e89071446045447c82f3144e15e425283132bcd23e651385791eda28942b2c64708c61592476c87f14362254b6089c291c3129430c48d3955a15e455b48c183f23b5244ac32f1e9d21fe510886d833a3972435c86b13e628f42bf8a5490d721ac03f857d148121ae2bd9386909b3cd4758978b03d6531c68e42c1858231e4ad68c5c85830b045b4857916b520fe2bd857f18c50d061a08ace906f18e433d92e89053005425384a918651f46626810f156d1f2e1ab8aac82e3128cb30876f0ed21c243e6817108ea57a23bdc4032ef11d2e33d8b530e962d423bbc4650dd11cb65fd861117f91bd625a87770eb61f5cbbb83e28dd3048c8e346419cae21b470842d19ac23a7410e8f2e8093045c4148048858315ec2bf8c5a827f03e46da4117827e085408b82c10faa0c0208bc049026a03dc08b83492ff90b0637a813e822f10dc09f404980922e2c08b82c1032e1ba481386e9022e0b041688641027d0b4608b825900920b043748117032e04fc10a9027112e18142338ad715ea195c0d88ea105a221fc1a1928d1dd23ad2374c11704b2045c16081970dd2012409f82150e5a2c6c0d88eb10eaf4a940e0804302951cb612f85590f951ba608b8259022e0b04374813f042a097c024889515ae15641a18ee91d6a3dfc0d891c90a722c6a374c049183204fc08b82c104b2085456b967b1d4206c457a4641832e096423382150c824f2c952910d106d19068608f351d620a2c1448f711c4a37da21dcd8b2fb50fb62bd867b06121a5a1d4d67f1cb90c2687b87c68583) (q (ReplayFast.packedGroup 6 0x54f478181e12052015475894f3018a09546b8821715a50786008953d1e06369c543825903c600442b1947d0b3207820f1c4e700223fac0f18f0289cf3b54122cda7002254f42a440bf9e8e3d741228ef880ab07d480484e70a2e08b402a825f0b4101560fa822d291614ac8048517038a002401f8ffb00aa097c6a080cd1f7e507405f455f9c6234321efc55f07bd16de7568d8d048e3a322ccc52f2036537a119c23319d11596623801514a51576a518c5b07fe31aa1efcf591a2e0e0c7a8438988221592119cd11042e341a111c1292e4d07661a88353071106d630f894281fb144cba04057afda34f2014c59900ad004607e81d920023ac40ec80fd002200a42978223049e096c0da903484473db40ec80291db235c410e884c8053096407e81f91ece3db40ec8029002a09744ae8f6f0bb200a400a82230116031406d8da71ebe0fdc1ef8c38802303f40ec947d01fa07647588f6d1ede00443a1871904663d9c2ec825f164a16f458b855d1ae2087453f455d844616dc04580db07ed08ce07e81d904be446c12a8a4c80b708746b840119ede03f40ec8eb1005200547b6871900b617642d98f671612534ca7580112dd9016e7b68029002a2c1402d85ff2bda087406d8d7080b73dbc01480152052534c2fe8da700b63d7c1fc83df1601076611981d90bae3db407e81f5151629847b342338aba0964119484d80520054b40455d9e063db475882190466157453f47199d62254c07e42339e063db4758821903b200a400a80fd169208ec1198f6f298e0284546455d8aba21347b7455d9e063db40ec80fd046717644a28f6683b3076412c871883b32a2438c8f031eda03f412f855d0a5e07645458f671182085410d8d71046653c22aec0fd0e322a2412f855d118329fc12a88c09517144488d48c19e6a4e147b381f11a3a3b6c460851b2f062dba2aecf6f1eda3c0c10d855c95133c0c75887191eda086407e895314ff095456949539e6a07ac0f689528e3303f438c81f50e323db47818029002a3ac410c968092a73d9ca6a8d1c8e3329fc07e89530a5e531c79a8d1d005200545458b050e322a22545cd1d0bea17dc5708f6692a7254c7814a8983e23d9a4a9cf6f1cba091c4a94a7f805200547818f6d1d6208645a4823b1e6a00a400a8257160a07ac06a8d1c8e8751f44628742949b137426f94e903b11c662888554847b085410741e39daa08f41d440fd83c6096407e41e39eda00a400a80fd03c635c452681fd0e3129365268b1f1ecd29862ef8a8a8e331c647584a4d805200547b680fd03fe3ac40f1895d9ae21c6610e968085273be41498d688b5b1a14a2d45218072148228fc4812fc103f60f180291eda35c4530851f01fa29fc7588a4d04aa2b4c7fd871904360244781895d151215ec5888b2b07aa16cc20b85ac951335c4014825515a602445868a8507a929360148015149929fe0148015043a2b4c12a8a4d960a2c0c2088a8a8a3f29840f180fd14fe147c6b88f6d04aa2934569451f8052005428f4a7f81fa2984014801503c635c47b68eb1043a2b4c12a851f960e00a400a967d0a3d03f65308029002a078c6b88f6d01fa3ac412b825f16923fec048960915fd03f610e80fc94c33b545488a891a39293610d8cb91e05257632388f984aa5e42460cedb29ce146c33745818116174c81a92bf0b0121fe23f90108f4311fc97a479faa12256238ec481269d1c66354862719e91a1e62080151499078e0f18ed91daa3dbc0628b3083c703140f18ed48cef4f7c66345818a5a0fd22b8c3471425157e2af8f53070a34522afc37f0702346229acd9d1d9113fe27f8f6087b70f6c7ad452b83ae075426e8007038914762b786c689ff3aa410c8efa89f73d6c753821d1ad10f6e77c82191d4d0f3e34393c727250b364f281cd142d090e51595e114590846008800900ed080e291852b0ce907de10a9236836b42341ed409b8a4614442ab40979cee1124a4c4001812e000404d40c18892112c29a939080f3063c43f404b99a633342168caa805300a403c85f1009608b428b85630b4203047b38a9b042103062918ace809700a44268eb100f200a402583a503ee34741218f03018235c401782170e321bac2b881b509fe3d9c1018676848754f403c41f780be090c76a81f700f200a40258cd519ae06b411290050116007404482cd0a16148c97280668487017c03c80290be232cc16641e38a92369a0f0cf0304863d3a03cc079009600a47b681e11ece08cc0f18d1d298e3b5407083d50a3a27bc78183c7847e1e820f1c1e101332c547b3407983c23d9c0148eb100f253cc0f188f880f3012c0148f6d03c23d9c1198d71005e08741d295f10e361bb438c80991e0601e42ea42339db23c0c1198d1d0183531c76a823f018108ce1e38eb104560f3c02f8232878f3b64781855f04320f1c68e94c7079f0f3c76a43c789f60e9467c871d0db60e0c2c08f570bbe0f1c7af41e1805217d42918b7f03c2213401441e18052148c2fa81e116fe3ac23c2c21f0ada4fc20f0c04b0052078476a83cf1ae23db41d2821d005e4414af843cf9db207de7818a6f14fd078601485230bea012c0fc81d90aaa137c2e88399082e52ca014cf6f0052078476a82491b4e3facbd741e183ee3d9c01481e1153608b4119c1f51ff65c720f0c02900963ac40f081f71ece) (ReplayFast.packedGroup 6 0x454a9b8617120519568b089be83b7271cab7890a812f04dc39c81db0c5e128432a80970c222744bf2871a8cab2b3c45c4097812e043c32a40978332025c5a341db8f92076a39cc13700020c0c8cc91fd0e72302c50496b314ad1ce650d863902ea1d744ae957d27fa280a09bca25000204dc39c82fb144e28a4437c611094240f43e387cf213e1db421795e512b51ce6437813700021ce443d97e5166a272a45cc9090bde28da437c1370e7221bc3e4d7e516ed1ce609b8a1b1452241c4e1831712a9076e4928a34826f1f2425087d10002552c04cc0991452184439c903c81331844521890b147212d431c81db013204dc81e47c98f920bec51347d18e6601e4065818e8f9317143e482ff00fe12b400081932a9647f426983fd0fa2295c525849f125615f4b4a47d1aa96286c4a988ec8f932d6c51a446981ee0bb423447a99b825fcc741473785f62962374c6112e4a1254232809903b640f407887c72a721ba484f89c115a24a2238dc10b122e58d470346ed940e4ff448a46df948228e451e867b094229f496f4655802a1f244df45c5800228722d7d6b3140d14660008bf2839f0054b6a400189565ccc0004167824e0b22000d42b033a25cc000970108c650ac0ce86e12e02118c5124001800250ac0c9819d0842059c0e7801506021674050887f072e182c122d4591539073e0b380012e02118c226844b2856064c0ce84210602167405083d510fe34fc1cb839b0a3218c427481cf048a251451441cfad7e49140e785d0898f12cc0a0416780025c04225942b032606740b38015098e44bc18585278a822a72263c0f909460054a15819d2e02118c0c98421095619540ac816d0e0616bc3b48b6882cf0004a15819d02ce286a122d42b033a286a0b3d70108c6112c222942b033a12ac1798527048a491489785ab0616059a0e7c8b92c2d059e34281150676439c39b815708e620243ac915b098e287c0e78a22800350ac0ce80010605025e0f084a10c22025c08a8a1114122d8c4fe4097938a1ea44e84001ae02118ca158193033a000404b801516122ad204bca9114650006b808449088a50ac0c984210956059c04b942b033a00042e281e11435171600086112856067421086252e02118c00a88ed143e101c29c86de8a4f50ac0f1c1931385059e000970108c650ac0c9819d0fa207840f14001ae02118ca15819d000202ce52c801518990006210970108921114a158193033a12ac2938001012f025c1cc80b308b6172c65085cd0186578c1e987b30a2a003400590db02ce1712000d42b033a064cb80846308422ddc1d283050c4a02845be800128b2289a000cb7b0c2a085429c84071f3235f42ac81dd03723adca58871b0dda000400a872c96fb292400a8c3c96f7312400a8a5496ef2adc00a89ce8a4f149c2f78c5096e311d434c47bd8f7a414a5b7c015178925ce1b78906909b28c45228a57109a2f324b2c62f12ca56644b980ff1bcd2db654795cd15312cee0ac811516752dae17d811685730bb42d882b896d316442c297c306aa399a0f1c1e314652d6e00a8a268dab2ab455c8aaf1d962ada09bc369026e1b52492c52712290ae631c89250c2e0ae25a3c01512060b9c04c41e3946e19ec0f187c7213e27dc944477783c61f3c3b6966101e21dda562c61115891dee4e2920f0ef52d0607c813c96774de407c8fe0966f005450f4b35aca6271a45ac8b5002a20424b9d5cd12e50dde25080990c2216640f18837026e1f1c3e787710eda0dda580c0f9160236ea598c4a52a92367c3b484710f9a1a5a030cc51187a01846194b2f932626444c38ecb13112cb65ca82d317a92c5658a898c965711949ae497392ca0b544b945e38f4e178a2d7c0f90b5d2c7e8e883d48b5f16bc5ff4b1585c22f32584c72d28b12c16ac68fb2960342946a14aeb8632150235ec1350d7a0b745ee4ae582b22a724e0c9bf05aa2702570cc3b14fe30c21c3c38706d22622538c4df28e521c64388a7082ab05544c84a6d9b2629b2470c8e1145520965028a59122603ec4124ad1863a282a567d7e513892b2e259965a958b54748af4a99822a056425180f9219a44aa536d4cb152923867728a6e880702442018f9b01b6360a3bdc9c5145628dcaa5857911c219ec5168a6d0ef61f1a545c015151a241c00a8a8b14392a5e31e921e952300545124a8d802a270a14bc297058d2a2e08a8713894a0c4c6c884750e252a26543859b11d9187630e8a6e950f00545144a85982229fe2da89f4817702ec0c04a6f8af22382530c36926d926862de89a0949b00544fd495d802a287236ec6dd1491254e00a8919143d1d7600a8911122e240c47e863905ce552c89f875d1219251600a956f138523b600a8a228fa3005419a89c3048b23b44aa418f831e09122f7c5ef0cf616640f180f90f8e5a9c4e245ef946a17bc55b4743821e1f44556867b0e852306abc96129103186c5d2484d86d212d432192ed2a851f2633d86392b06449a3d4c01516c623f23a1c73903c51c6600a8a0a8b3318442508d5a8a930054483452785e6005452e87a9139d139e35e8936848b119498f420585920a5410241e3894257a20f0c6111101026625086110f9100465378d1d150a3d7c565809900aa0984008850b1b4e0894781911b0a4d02665378d1d048a3b540fc809880ab097c0f1801104b2)))) (q (q (ReplayFast.packedGroup 6 0x1dbc3b487550e121f343748a6f16a10ed607c807f01220d5caa481370ed611cc1da439f8b4a21ac73443758b663eaa195cc090cf62f1c60287e91801073e0af89fa816b02d400a8bff016a130408b8061039e54ec84480d9095a5ccc19580b5002a0004be882ff065a29b45a4871b06ea02446b987cb02b23ee437f8ff91f6248044b54375802a17044c3432b80c2604c0e7c303016a00540e78c51000230d4414806108c60e7c55c84b707d60d5c43d832b2baa5eec6258be1187e0ff42bc811f07260da41ba90af0e8d0fae00a8ab902b2236c4c9439f816a00540e78061119e2344bde80b5002a073c4c984611896000461a954b24ae30fa0e7c0b50982073c08b426984d22dda0e7c001016a20a400a8061073e073cb788d372baa0fac2938159096a0054221867b0c3a190c08f86010efa30e230ec01510ca2f32221c4b518922f7c61e8643023e110a293c6d515650fae6198bd5155a298461541cf873e02d400a80610002073c1f585271322248c4b58987131a1806ace8a6e8a4f02d41cf81cf002a29b429343eb802a118c00091cb08fa10943008991124625ac4c3867b02b23ec41f5870d173216aca41836707e62622300c01501f217042fe81190ab6498c16e825d14c917f600a82691529170600a8bd5155a156e18e8540839f0e7c05a801500c20004230954b032649cc1fe81cf165e26320e7c55b002a03e40e785c10af22cc22e0c4b5002a2f343f58c390c86046493485848ab700546178c330fea30aa28cc0150a311186bfc8060873f0184231864b0cea19c414c82a5073e049c90681fb859207ec49c439f80c2192c23186710c16000405a8829002a0e7c230855b132226344918ee52079156e03080b5073e192c23186710c160004414801528b203e46ad8ab688c3000432584630ce20a6430586750a6e005425c91cb269211ec23e84610fe21fcc4918987297a0564b1386d70eca26247fc85c12b1e3fd2230c4630c96000494d8671054a10943058829002a5f0ca2c80f90f761da455b8aad0f9611d43e686511bf60ebc34c439f80c2192c2318671053212e409782c92a96064c806847b09a102f632a8903059e241205ac06128ea1b7c05a8061146a02f4518877b0002238205ec001145634dcbfc84251212271408a80bd141a09744ec82dd00ca39b49d3814286eb0e4c1b483ff0ee21d3c1d940bd88c64d244ec80bd13fa0ba483740bd8c96203440794bd0ce219d4305853706ae589c03286d70ed628b42ad8edd073d02d605a80bd00c20cac0cc85fc86575ccc23d887b08c612e48ee9285024e5e54bdc40bdaf76066403080bd00f2032c91a832a816b0dd405a8a890c010dd648380b500c2118c000837508c2136cba38a0a88c3118c8e584950c964d24338860b120e118481e87cf0eda589a300ca552aee273a230c9cf13ca589c08a82ef00ca404c3b743759482242c4e3867b062e5d1c507864b094219c43059579207902d603084630972552c0c997f909a211ec24087390c02192c097818108c202d41ba4601aa9618745248a550c02285a30ed54b0e0a187442647439492295482385b105091ce603097f900022a24520471bac360d8447a8d4c8e0b243476589108ddb182c36b44a5a6d2442c3374099894a026236fca87146d195616c82e513f117f618a961489b719ec51340978bfa19ba030c4c1012e19545b580970982018408b43bb8122136a030c3bb0dbe000404b8655033a018417c8c2510ba0d5c2518e3706ae1c144a843bb812e130408b86df012e1954251806105f20eec5a946e9812215fc96693408777024407c8357026e5524239876b184a1d542bf83ba8dbf00040308c068cab025c03086e084d3056413445ef802a03e43cf45af87fe0d5cbe38dfb0b56442cb0d85fe88b315fc8cf40618982025c024806105fe1a3c03f82fb00020d7c2569733002a17b44bb435f802a2fca09bc35703b50186260809700920004030813705f206746148c0b06be21ec0d195be86bf26145ab857f1589076e07c8fd90b0904de03086cb012d018604b800100c2128c09b867b106e57a43e7876d04be09649289658826f000404b8061033a130402482f9026e119443d97bb2baa5b641fe942918c21eb462c413780fe30242f6898280c3025c00080610cf600542cc80f906de06643bb874280c3025c00a88cb119a000403081992f761d0cb94818e80c3005461981371892264407c85ef2a96018209bc01510f6264407c85ef2a9611645be4097800204dc04b81da850b0da485e41db850a076a15cc49f01f60d5c8b791a4850b12b4b998913140a28fc08580fb06ae37f49b4836106ba0d7c7038dcb09c2002c14282771bb9076e51f8a59094a281452d809986ae186c9fc842e812f025c0008099069227a430b84ad2926451467681db1486492c52b41db8c2e18e40ed93fd249624420edc90b147a0ae451c4099813204dc000862f03b6290c52e86112ca61c6c43d8a5683b718e44378a410b5e076c43d8a54813304dc000862f2a9602645218a5d12c21844b298fa3084a295a04cc137012e552c0008639013221ec37486df0b5e295204cd54b03b6128404c41db8dda29020e7c0611891025e09b80010e72025c2569733039e302c50491cd122d073e31c81cf145627f49fe8908839f18e40e781db0caa0c5c849957308ea) (ReplayFast.packedGroup 6 0x301c44682fc84871184121800109ae21ec4bc44d780c250fc00f80010c22127ea2c8a9e88c3090c34783eb842a0c12195c06108b6044c17ec4630f1d090e121800105f63022121c519003d078e308888081cf588c5ea401f803e018400080ed01ce06740f184ad05fa097c1a6908919da3bbc35394630ba2089e26e941a83c7039c0ce801f00c203b400081e308c6191c23b932f24e6106c6f5953f0cea18cc830857683c703b4adb943f03c6575443d822704860cac51286172ca614e436b8a488657272c5e68a532bf6291415cc63d023e135a121ca3d138e283c51f8a3905aa18f408f8aca844f28144ff8a072ca6280a0f1c62f01da56dca1f810b03c6089c121890b12265acc48842438f8a20941698a14844f50fc07695b703c6042c317819d08b61094b19844b0d8616ac12182271215090e3e28a3f07d6291a0f1ca0513fe27e450389032892184431e965309ae280c22d8a0081cf007c03080ed0002078c256973304864cbca9d85ab0836039c51589fd2a125f1c51640e783c6090ca9d841b07fa007c03080ed265e16ac25697330002039c485832b1219039e00081e3095a5ccc1219813003e0184076932f0b5654ec20d83fd08c20ae44e388fd01ce2722230c9ff14020cae24f835726960a143ad85751fba4bec35342b985722872121c243003e00044fd8a23143a5acc512424383c612b4b99801f00c203b4000845b224210948e5953b0896491489785ab06160c042c986a70c16090c230851d06562894b6895e1121914764ff95e1140111864e395e113910cae515879b1215078e181801f8b8a018400081e302ea007c195868f095a422417d82ff069a134c03f801b0b560ff420d84610afa0a1451696f3148d0a161ab849f050911860878a528657171400f820500c20cac3fd853724e6106c7f3847f265e16ac230864708c6000494d913926ee288a230ca5514920da49a584278e8a46b2195c2050b8a0cac512965314450cae2e2832b093e000410282f910d61694030873714aa411c2068539084e580c5244427881a33b420d847f02f23e1c8308ff68657078c00f810f1449081612f8624834701847f387fb24e611fc2f9932e82f314e42068f851fdd007e030832b03c60bec00f80e302ea05e496c401f81c60cac03081e302ea1a143798653095a12e421392d9089a007c2e485cb2a560cac96c8449003e113417d82ff000201840f1817500361a1437991510ca612b4b7d89010b8a15d435093130a2e0374066826107ea08141c894e101e2288c2068d9e803f0cac03086850de60bfc256800103c605d417d801b0b8a3bbc353936901ae35e200dc4b9095a1a14213845b2396068c222844b0036007c92283a3293d0cae0cc819d0656286c51381e302ea000454588ec826304c446243b39dce1472195c19d0c49078e03081e3065612b4269842508360bfc1a6868f00fe17140008eef077a288a1cfd273083601843fd86471fce11fc36185f320c250fc18285d109be09442aa432b8656078c000846300c249cc3fd86471fce11fc36185f322721714513922b14450cae0f185c500c20cac1cf89cf139a594c4e5439fa87e57ac1cf8a33146a594c518439faa960ecc1cf856514fe291a1cfd54b07660ee417982db073e567c4b843b9aaa618f450543b394b21b7452a432b8b8a0184000845b0656273c4e689c912b6127c308839307fe494436b95e10ed614dc2d58755076615d421285fe86570184a1f8624844f244c48a95fd1219073e08c863d09ad068e34284ad2396112c92296170b8616fc71887d2816b1fec9988627044e1a9a030c4c10ab6018408b4099aa92367c3b4847127dd018605a806108c200042ad927307fa02641dc81cf05f21294b70841b0b4a0cac1ab8aab0886149c0d18f928a4f0d5c63a8b5513720244293432b81320caa2adc0991451149e9b897a6813302640308001094a1184a14444382b2236a04cc0990982045c04c852708860ee403080b508c6000417c819d24e6156c4bc97651812106c33d8bc726da445c1b487d718aa5a245ac455b8f7a156c5e345278002073c54f43b9816a0ee40304099839e018405a80010886118493985270b5e02640008061016a073c22184612112149c1ab82f9094a16944358f928b5f149c7f3849524e60ff4844841b0e8609544354099883602645018ecb1401149e93983fd2112271c520867b08364a5451c4461833a02d2221c06108ee02d21f5c10b01f616ba1dac1590f21073e03080b508c65efc0e783eb076a552cbfc80791372269c53f89b287d7073c05a806109820ed41f5954b2ff2110c08b80b500c2073c1da83eb2a965fe422180f92f820ff417c81a31661110e5258a57125e27d21f5c4632f7e21d452e43b5839e0cae0008c0a839f02d403097c108c65efc260954b2ff20cac1da81cf00f2045c089839f122a207453541cf876a02d4195806108c65efc0ca8fe70902552c85984c1022e136c0e78a17226629221dac32b2a96044c05a806108c65f0400084c1076a045c4088a6b12150ed61958061016a118cbdf80010982302408b81ce8657552c03097f9016a06547f3848121661254be083fd08c65efc00082f9094a1694195807912f2260c1ab8f930e0e15e44a7439f922224346d789f480f35f0443b80cb00f10cae195839f01f20ed41ab95490ed6)) (q (ReplayFast.packedGroup 6 0x2884b28878b0f0657fc0c895eb1415039e030890700c2289c030800114422894b288789210a039c50582e106325d8a073c0011442126c19186530d8a19e4af4406185f201844a482f900c22d4c17c81e116a9007e17c801e80c301844c1825f01cd055605c839508ba061a073c06100020d24073897d095225fc490857b19fe029c05c897b0b6a10240db40e7869212a4030800112fa25fc2bd80e72e7219e4185815482c315ec073415586321b14329896881cf4d14b28406180c2097c61280e706860be41d98259026e59dcab2902f22d104de0138e7e81cf064455493bd00350186030825f03c212a460f857b016b441c3c48701210a1a5c04cc47522d5018612f8001182e30642bd8ac4803f00045a7401b9836000600080b500c206741a18fa6800302d40308eb3016a007c030943f0036000409b80ed2b6e05540b080e72baa5eec12c83fd02f202645df8c731bbe2c9a0bcc0ed158e2ee4afd8bcd18da12dc07f9627023e0da4be3876528721dc204cc0e72f760ff403080b504b257540b08001003e006c09b8155094615e4bd0817901fe02620bccadd175a14f436b40e780c202d409b801f01da56dc0b0943f154e039c4c041618002018400f801b016a04dc0aa80ed2b6e50fc0bc95d502c2066cafd8bcd15920ae4637419b82c2006c05a806104b21564000801f026e05544568255003600042d2807f0afa3e920b0c1370c5e05820bcc061003e02d409b80ed2b6e18bca1f810b02c225943e28b6c82c302d40ce943482ab128ca1f8155174a319462f8abd0c3603fca2c843313361d94aea87590c6a315a0aac0ed2b6e18bc12c85592cb205545888ba717ca0bac679415583c63ea209bc0b5003e0674030943f0036000417c8179026e0554aea8c25150a307a0aac19b02c2066c2d28154833729ec221895082ab02445808980826f05e405a82f9003e00040ce8061287e006c0cd97bb1c560ff4b6c825903462f3431e81db02aa04dc0ac87311645076e2ac8ad51f1d068e00d80b50002018400f82f902f2066cbdd85a52ca601fc06d861283371694a1f82430336068c4d884431591068e308897f28b22a920cdc19d077905e60008c07016a0674030943f003600040bc95d51c56066c55d8c6118aa2f3425b861106d218f408f87710f6e1d948f696611dfe2c320cdc001181202d417c80010c22066c2bd8b4a833705e400d8001016a0be42d2819d1f5a0a9496293332cb23e920bcc0b5003e0184a1f801b000205e455d89992d2231820bcc0b505f2007c030943f003600046048611093e16944a585390af63e949628fac82c315fc2be8c7e82ab2b2409bc6110775039e09b819a816b006c00f8061000202d40aa80e72a76604c3a6841b02f2128c8b2830b0c8e00540b0836f2d9a2acc92b8aae82f300544c382691559039e0aa84ad2e66055400f8061016a006c00080e682c303b400a8b9b172a2a0c5cb81590ec5039e25680ed002a042c2f7816105fa039c1ab8179160a238c6f041798bde454418581790c2e0054572906481cf00540738aac82f30054541854112b10586256890110662c146f1816117f5055618180b5803e00540bc815517f60bfc0308685095a000405a415582f2006c00f8061000205540cc97332baa5eec23f83fd03461fec997953f1bd6402c1529332834720a400a8c47186202cc19c8c3b07260da41ab89f51b3e1d1c2d580f10a7a1b0c22f8b0682ab007c0d18001105205e400d801500c2076c23186470ff644e429b8269130e26340aa929b081a0d5c7c3841b2c062622134cd2d28b1076e00a8c310886263a0d1c1790036007c00a80610002076c231864722724a6c0d18ab30f96234c7c941db988e2ad4059954b15c1068e0c9839e82f305e4bf2832a82f3007c19581590cb2006c00a80610002068c34784ad05fe01fc48080e70122076c2be8269081a0d5c29c83b702f21d4c20d91e9070d09a60ba80f915321504170830b22a217f2073c015130e2a642a082e101cd068e00f832b002a00040d182690c2251644bb426982ea00544c880f904d10cae00f8015153a1f4403088330326552c00d801f000210dc34784ad0d0a0bfc828834d09a601fc2268eef07fa42ac35383a30c161b940ab832b0122076c2be929883b700544c687eb03b50cae00a898717aa30ac07c863d05c20caa21bc35f086e594c00a8b7d24ae264221bc0151892263458a8bcd1872184407c863d06570464263401b84be006a09bc9ad026d0bf600a8b9d156a263c21c945915320c2c47b91511f65090e53984431291068e0ac8015186645344c3401b803e005400d95ec833751642a08319288d04de0ac914d16d9006e12f843700c2116c121801b026e0bf423187fb03460cac8d7853703361bb43fc42fd826e0bf443d8980826f007c121844300360184a1f824308b604dc23187fb065646bc29b86ed106904de17e801b003e0184a1f82430ffe04da17ec01b003e0bec121806105fa118443d81590122116c91c8425033a11fc26a95b708961b14361830b0b56129c49e897a894f269485396ea88c30bf4a1f809108b621ec493893d12590bf6221943f094e116c07c9239084a067423f84d508961b0c2d582fd0afe18448af876f0ed21c243e68b7126810bf6be38ac2803708540308001060a47f400d42438486018422d81130002) (q (ReplayFast.packedGroup 6 0x2fec128872d003e2bba016c57b2ed6186200dc01b002a00b415c40638a7a01940f9402d803600540168a27093601860558a8c805b00b4030864700c604c2030c01b066a0c1400d8015144e241c24d92050f261d045b9819a805b006c00a802d1449006e0008061020a006ca8f904d029e225c44d83431c15053e082801b00c2525c15291232e3600040a78f49205620ac4048873117a538c448837b032e388a0a7c061020a006ca4b82a5209a547c7a2900b06865cfa082c625020904c6233814e820b056c03081310ca6018c0824131823a04c46ab8bc514362fe43688a9c826301840ad8eb9110e5ef2031c2a523bd0186126825f00c6093417c806106720e7c19183872b6e1a3424688c503f2148c033908d0262174414c8295235e11241a483bc870f25244f68a7307562b4a19cc24d00c20be40318001077610bc22f838708722bec5138bd106722aa221cc2f900023f1c23085ab0872127c2e484c70af64dac70e44c794462f3419c8aa4894f125c0b0449f80020db2230c64700025cfc997966f068a19e4246802725420ff41b683f308920dc4307445f80022bd44be8bcb14420ce45514439892e13143c48701086e0a5c513945d155110de511945d154910be4a48b4f13da2cf48c18ad287770934030819107750ef67e08ce687770c94b9f864728761a34248943d0cea148c3cc85d0876f194c2a1904f2ab509361268063073e286c4bb8aef153a0eae0328b3a873f0e7c34d43a380ca104429e9110873f5d3ca5d8dc4849b00041268bf686730b7454c429784d6521ca7d424d92ee018c50d815d978a460c577410988121ec2031c00100c6194c0ae806106463e54362868b0d1a07e49938109113507e619186530cde19d414c95b88213018c329815d06460184362868d0d163e5499381f90c16042445541f983f24ed20aec0630ca60004126815b0672310c250815d00022ac44c58a2f033e03e42a09459167605640b6830b0c161c0c8788769089a161414b83831b710ce60ae897714364ef454e424d849a0472195cbfd17f2126c2bd85ea849b05740ad89770a9e14dc5fe8a1b17f22a74b288411022a1c7c8d4878d049646220aec063064e04bc97b833105325d3c8198dc50d1a056c97e948c82b700b45fd40638002018c0ad8061183600040ae860b049a28844be9459154509360ae860b0942191c000943b0cf21a543e7876d0866288407c897c82bb00048d7815d144225f45e58aeb1545056e0008bf700c7056c03080630c160cac1268339070f241c490947112d10ce624b8647108a48143c490850d2a270c33c931929ed0cae0ad806100c6182c323943b0212093651388451305042633c905e80c7056c0308063235e4bf433781090a6e151c2a6815d06560934483897f1242368c4b4424d892e48143c38ff9049a2f4451392031551093624b92050f1a461c3c490850e020ce4a2e880b14460934208857b0bc90ce64e18aa52b2245aa195cb552ca21e1c7fc8b3d13da480c539415d869250f20adc30500c70be450d82f917fa0be4015c49d042a22244bb8885178a441c08c87890f161c047ee908521d645ac07c858508ea056c0ae813d02d200ac34b83b100c50bf600a82b980022882016c2b9000200b4162c01514410ae632c801b005a04760008bf6805b04740168b5a83c30b6c854411d8cb2006c0168bfc810b4334ba4402d823a00b432c80852ca21e4c3a0801513da00544e19589033709444eb411daca21e4c3a0802d002a5d5408e883d14150476b2887930e8200b400a811d120d00b632c801b143659443c487010336196400d808516922a749ab849b02b205bc016888511121e2c3c190851fba0944577853f0e5a417c349933b1f22198433e867f0a02110431d929f0da61bacb7e41dba4062a720cdc6590036286c32c801b033607844bb401f8c7a126c16f91ed058a44b4b2787b907fa0eac7ee908517e6028400f419b8cb2006c0cd883d1789066eb28878b0f06196400d818b0e5a1e8c8f6817981e24ccc5774085842a006c182401f8c224854217401b85f2018400d8b5513da0be400f817910aa214c0428a7a82f3097c00f82f900022d3c25482f902f2441c3c4884b109229cc5a88b3d0e020c9499b818d024640dca30938f02ae2b4c9cb816c82f30be41918cfd0ca6049c7ca829704da212c0bc8a72803f0be45a9825f05f2065c073801f26ce441c999878b15a62b543c191d71679006e0cd8c250336006c5134179824e0c8c0c6903700da076a00dc25f003612740cd806122ba065c0bc8c21115622a45e891c515524d9c9c7933315f509a699988ad2339076e0c68d3a8037006c0cdc19b00c22294453915d032e471455380e7179e0c64b9c419b84be066c0008a21144606de2bd849b0c224fec349419b84be066c030800122ba065c0ed8269064a048c0c380b902260db405881b724dd09a6000819b00c245740cb81db09522a940738a93048718f40f1c6112095076e551889b112e52020dbc0f1035e58aa0cdc25f02ea12a40308001032e066c88387890f161c043c1935701e24ccc7158fc7036e4cfc5e641b78af64d820cdc0610002305c2bd817903362f2a0d1c2df1e7d066e0008611058a1a4c16f87cf15ea1db4b318f4482f30184073c1971c5501860308a2700c2241c12f80e700c2270c5118a250002) (ReplayFast.packedGroup 6 0xaa20e3ce1529d506863248ada827b09ec0e3404d809a068209cd1070f1643ac8f487830f123f743c384b1082214e488f8139027905fe5788e5282e71044a0740ab8322006c72e401fae06006e000801f0036288204cc399082e51948ad816502c63f14011401b8002007c00d82fb0a89007e00f801500360bec0b9809929fa289424b80ab132a078450540ab802a487405589c28133006c17d801f002a02644ca816e813302640b9801f02fe2a4400a890713860bccb12417f8036007c919830b02dd026604c8173803e00544f9816f867a1cfc86a8fb4803f006c17d801f143503ce39282491bdd026690e801a803f007c00d82fb153a0564443809905fe2d240b9801b05f6007c54e8159093a0bfc5a480f317e64d947dc40f380360bec5ff801f153a056404c849d095e16440798bfb220e18e43c4870102de023c20a817f17e905ce6958bf51d2615cc5f9415b804e3982079c62708f2476a04cc01f093a006c17d82ff16922a745fc8159013221045f94099803e006c17d8a9d02b212747da87870f123fe4380816f011e03cc5fd815b17fe02640ed8bc48133006c17d8fb50f1a461c44588871c62026414c8bf482b7006c17d801f03362a72079c01f00360bec54e80f31f6a1e1c7fc94fd03e62ffc7d88bc481e7007c00d82fb153a12740ad8976813312bcaf186a506e23f0a00fc01b05f603cc5fc809905fe2d2424e8fb50f121c043a8801f17e602447dc840b06ae4b5a00fc18b0246164400f8e7e81e7026424e801b05f6048c17f8b49049a062c5fd8539003e17aa04cc01b05f602644bb91070f1643ac0b98bfb01e62ffc90e8295a61a2f12079c01b05f602644bb801b05f605cc5fd8639220e1e243808787110a222424e82ff169203cc5e2812f05962fcc0488fb9052a055c23a830b2b260a940c442cb8036441c3c48fdd0e0216440fd417380360bec9a6815d00360bec9a68aef0c4e23743378bf30a6e102c67b409980360bec4bb91070f1602645ff817321d6006c34282fb17f64c348198bc4813305cc00d82fb12ee441c3c38789213e1c045fc809917f504f607c85850ee20de409e4173893a48143c691870036189c17d82cb17f22ffc20893310b5605ca165c49d240a1e348c387890e021e1c84f801b0c4e0bec17f8b4917f225dc20882c70b66558432585e917e614dc339844926f20e54239847510a22fd2163d19b17890a9605c8bf4853316d48fa4131831a04c214ac7870f12427c380944d0d6d09a640a8015117d07ce09381f2840b274400a8ab88037081400d424d910e222cbde41fb81f21614416816883f316545f941b78416339a016cd59043a3a4200fc2150059006e000801f1836007c00d8001183a007c0fc801f0002305c17c81b7003e00045108b4f0d9e2a8a0fcc0010a8a0ae20f9d28523ba192c152829903f64c920dbc1b7003e07cc0008a2f0b361a1a0f9c001003e15140dbc01f0002305c00f80011442000417c8b4f0e221f1c84f919b17963524bc68c0d036e4b7c60c41b7864204bc325977305960a64bef419baa263ed2082cc51002a297200fc105003e1b3400f8a26820b007c610819b036e041400f8a27184a2aa49b3819704d1066e00f801b185204140cd81b7003e289c554954717a106de00f801b185206dc082801f1842309445588a9031a4574058830b0cc906de082801f08ce336a082c01f1842006c082801f185230944c18a27220e1e243808787213e02662d980992591041600f8105144e2aa49de8982820b007c00d8c29003e0414513976117a10416325812f06420b1c165829903225f7c0c3402d9176009a00fc02d020a007c0fc81b703e6159495a831517f106de0fc802d020a19ec00f819b2db6307a0cdc1b7033507e601681f904870e2c51141f9805a041400f849b05f2288c4bf8b51220e1e24842861903f24aa455241f9825e0c840c881872a82009a0f9d2850c1641720a7d0ab0e7a4502016c1050cf6007c0a7802d250a182c82f41b7868a4a1414c905a805b007c082867b005a06dc2658a1a836f007c082802d02c3005433d849b12ee441c07c87890e023f74842916b02d2161430c8a6f08e6023c1aa857517e621441ea841717e900b633d849b066a0be40b081b7005a27b20dbc67b093606dc0f991070f124214388815b14e507ce2538948836f42cc0ab84a71f6a53bc4a4419bad1642b20b0c2f9094e4efa0a7c1050b36041433d814f05f25b6c2538b52829f041433d872d20bd04c6190915d1dc50416082801b1845041600d8a8700360414098814f016b02d40b0414f80362ffa098c105184e06dc5ab410585f22ffa00fc01f020a0054505831110ad041600d8a87003f006c00f814f05f204140b08131154a2f343d58a2282630be424d8131141627b44e1857b212904c633d82f90262129c59e41318936551c0984161893628a46118aab16ae15ec0ad8985032e4d9c99996a515f9041617c80b5020a486c5e6410585f2126c0828a0b07da27b2082c2f92436041459e40b5893622bc4598a2918462d5c2bd97bd016a26120a7c01b029d056e0ac92050f121c049bc414f97fe486c5e2413194e64fec388401f8036007c0988c1f2b5e5b6a098c2f9093604c433d816109361d2a098c49b17a6090c6134105a20e3f54388401f97f22f1400d849b17fe007c1f68b48803f))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc31682aa830714ac0eb84e91c8a0eea0aec02b02ba25340e8415d805602ac24e818302ba06820c1c0ab0056418c13d90d110ee00dc233818d02463f2c8558125030606240c3818102c6053cb3a84ed035a13cc2e78343123e16dc13e85348313062401541d18246418c43b8037031a03240c081630219068643b818d024606240c0816310b2053a0c4c0c910ed05b68f095450c4e191454d83ba82bb063409197a920c621dc01b84c1029e25340d784e509da06a427984f706c6076c1dd85cf1fba1e2413583fd01920604240848f07ee0dec1e98ecf07a102ae055802a82630c840c39461003e0d2c71c88a3060a093c80440ab831a0c8409880aa81ef441c3c48fdd034100ae0b680f7005600540ae802b06dd03de0e8802b805603dc1929165031205b40e9972d03f1074e01580f703125cb45c88325220e1e247ee91650343457c5c74189832203dc192816d03a600ac8b294612e5a09c4085862f01fe13f46f38df91bb60ad44b4416d805620ec07b415da20e1e2c4308bc481ef06840b6815d002a1b2c0fd818901ee127400a82bb25fa2bbc174806520cd07ee0b681d180561c5a0d0c01512ee05b612f815d83a2057401591070f1643ac0b681a1002a2e6c9d58bcc834305b40e8815d0056441c3c590eb002a1efc0d0416d82ba00545fc815d002a2ffc015815d03a200540b68b8483130e845fd416d8b66005420880f7025e441c3c487010f0e427c3ac849d03122fd405c816d2326055c93386b8831316cc097849d2262029c0fd830b22f206220fdd69324b9074600a897702bb00ac0ae81d1220e1e2c87581fb179a4eac5c641fb83a200ac0ae8191034203dcbfe41d183a225fa0f9c4110a7247920e8c98502ba12744b4919b21fa1f720aec15d032200ac6a4978d2a9e029c0e881f31846441c3c3909f0eb22e3460f8c0f0c724f242de83e90d6907ce2e991070f0e1d640f981fb0b16309c60a93c9081245ca0fdcbb10b6a102493b41f3a20e1e1caeb85b318222e241768e4883a305744bf8d49014e0644aa7978d005612740e8849d12ce269c4db84091fbe13120e8c97b0812575c36c415d82ba07440f941f9a20e1e2c87593ab179e56a45e841a1a20e1e1c84f81a116e907ce4c284bd03a700ac4ab415d805605720e8d1070f1643ac01581d127562e34883878b21d64eac3c3909f0341074601591070f123f745ba92f917a106868cd8b92830706840eb41698b660c6c76b8f2082bb064419080ab84b245c201ec01515dd00ae0ae80ab002a00f40158977178a2fec883863d05c2519c3c3878b28ae182c397878321d603c48ea82ad04c6428cb47402b82d202ac015801512ee00f45fd812f02ba2ffc163801517f62ffc31c91070f0e427c443888b1c62006c24e8bf9057649747e686a906162bbc1988fbc82d34874015403d8056189c0ae975f0156006c00a8bf912ee441c42280f90f121e2c7ee91e921d616141aa83a315de4c5c0e8803d267a05869a38bf28057117c01580ab002a441c3c48fdd02ba127407c843106aa4d1c0fc402b815600540b08bfd0156057400a802a82c302ac00a8bfd025e117c0558161064e441c3c48fdd093a03e421883550e02464c8428015074e05a40ab8697011e0ec40c181890aea3b4c5f94161815600545fc816117fd057622f91070f1643ac0ae81fb03a602ac00d8295243a1de40f980f9268d0a56055845f02ba0054396884482bb02ac0e981fb06de3d2414a8015108a1f840ae4295864e0cf491641fb83f60a5422f81d3015600545ff8bfb058f18e488387891fba127400a80f90b0a0d54be7934717ea3f4c5f9429588be074c00a80ab0036441c3c3872f03f64d3431386a915de222c4438bff1cda2f149ed855e83f702ac00a8b4908be074c8838789210a3f74380849d002a2ffc5fe804f283e18645f9857503f507ce00a8bd5261a30c20e9c01501562fe419580ab08be074c883878b21d6005414a8bfa83a7118422f82bb220e1e348c382c70d0a10bc00a80ab169204bc329974f0d36556c2d581d31116006c0f98439081e2fca163c01501562fe4055801516920dbc88387890e021e1c84f832b08c210bc445888717f62ffc31c82c70b66497409792c9061611d433c8331108a05ac305809103e62fca195c01501562d2400d832b08c2189c23c8015220e1e1c84f8bf9058e2ffa23cc68526621aac869866e88c300540558b4908be11845fc432b88be02ac00d832b0c4e36a400a8bf9220e1e348c3878b21d61e247ee8787213e00545ff85b3082203e42c284390bd219e41c1929c8657117c055832a88c3441c3c490850e02005407c91930efe2ff2195c015108a182c33785370655117e055836e887355842f3916d17e510be055826084df09bc3274415864206441a5440b8c1603c415843ed83222d0a1dec5d710e10eee00d8d648757006caaa439f80361ac21c5c01b128d02f600a80bc850b0ffc142438985c22a5a1c3c2ef0d790dee1c4855c822f006c08b43458036572219ec01b29390ce600d93a28623000496e43078002366a156c01b05590ac600d82b08557006c155430580360c1a180c01b06010c0e00d830285ff006c9d842fb80364f9217cc01b2ef50b2e00090c4846b006c11a42a98036335a152cad304b62d2214cc01b1ca509360c5928c83e7006c73941db8036) (ReplayFast.packedGroup 6 0x58c0ac80f702f33c5c5c840f7a40e03dc4ab416380e6181a0a6c0a9023603b48b295b706160534a4b904d2a3e418430581972a465aec0a5414d8216053409cc15923524e644b4413396a6457c4a4411b8036130472e80dd00a903d629d81a2816b0a2c6d640ad983e5a0c5c640a9826602d40b180a918463ed43c591e90f123f743c38759082202b44c2819711aa302c07a8635182903d60cb914e815b14e442281390cba47fa054c0b50266058c0bc889d11423ed43c48fdd0f0e3fe40ac849d063e0df4834941326f602b405485610d0216ec08d80f50c2a0d6499d40f5a4c203d4b1b4179833604ca0b1cfb50f0e309c3da8c1e826702d4039849d154a2a9c55581331502185cbba413380e62a9c552849d026645740cb8aa70c7220bc4158aa509865dd43c387890f1618443ac909f1fba47a455492cf11aa2a8454f84af082e0e64a3287b323a2040c06a814a826718e4039849d12423a2c12c8a62816b02d4099816302f254cc5c94179aa8e065c813953316e9058e09980b500e62a0407f8197204e18143d18e4d050238f2099c0b5021605340998fb50f121c04a2e8984826701cc7da8787255204ca0a6c073124203e4ae78dc0816b02d400d8197029a476c3138ded04aa409c9e381a10c8a05fa0a6c073029a2aac0ac8fb50f0e3fe40b1912917a5058e0398aab032e4d9c856414d829a3ed43c387b514f230820a6c073093a2a9455484c30f124214388825514e502d600d8073067a02d48ed8627278e0534555898523520c2c9d78255053206d4578414d80e63ed43c691870f0e006c31396e72a8a15d48ed8537067a04cc0b18aa5105e05340bc96b9095e105c22486ab079e0fca0bcca9f081e26f20b1c07323520c2c9d7939c829b2a945508409224904ce4bf87b5124102d603980b51552260c9548c28816b095405a80731f6a1e2484287010f0e427c0998b51221e29ca099c0730e2210dc4bf407382c6001c099807303a6487400a8bfb178a152c5c2407380e6006c09980150056001c0a68bff0ef22fcc0c58d4b285104ce0038163002a1cb41818bfd029a2ffc5fd8073005612740c596c717ea3a8c0c5883d178a101431e93f724de0b7c0bc407383a6001c00a8bf9093a058c003801517f61044262878d230e1e2c3c187891fba00ac0c5888b110e463c5c2801b107a2f1499f85390c7a2bbc3308d55266601cc305872d089203c4081934702662fcc37e83950aea2fd42da956883a705340fc416382c60054003814d17fe00ac4138aef110e078c5fc93310b5612740c141638056001c2338123002a222c181818b0ad6209c0e98bc5237e2bba0b0c4eb09e2173c49d414d800e005444386b303d20534003801517f62e1431c80ff25a64a5c175841115de09745fc414d8056119c0f481db000e127400a888b170a062c05580ff02ba2f14240848b0922058c0a6948903f602640b041fb891e2fd49a390a117e61e1c5ed8759213e2d945fc41338246062c09941e983d2006c0ed80070056048c24e80151116062c12780b903021204245849101322fcc1f38f9083b7001c0fd80150e7a2ffc13180070056048c00a872d031602e47c8818117e6120424581da84c7005424e8007049f2fecbea8bf483f7001c00a8bff03d2001c00a8bfd27862e120fcc0070d9507a601584670e7a45da0f1c46716ce46ba07ac0f52d45076e248809883af5b0cba741a1835e06a415541838986104429e96a882d3062c0918fcb0c8e119c33a90610c1d05760c59804815712fc31b400784be00ac00383252e365cb424e80ab030618f40b4854b10b205745c881e31719060e015818d0246001c192818701725c6cb9688a5183e30440ae8409171e5e84a2740ab805606340918007064a061c05c971b01562f345e78873179205742048b7501fe4a5a0b4c18902bb0634091818722ba1cd20a7ce131c79001e12f80068027393471e82b71c4d001e0d0815d015600ac0c68013179a001c99980f1171a500c60f40078156004c5e6802b02ba06340918af7000e535c064818703020d0c0b181cd029e3b2416f88f0800f0954009800715ed004e12c8255005606840c1815d031a048c00980c9030e06041a18163075a29dc0a7851309ee18c2009c01315fa001e0d0802b031a052cb5e80ab02ba15640034013805606340d0814b2d7a05742ac80ab02d20c2c0eb8007800e043400981da800f001c0edc1d51c1105a6091818d029616cc8688559030e257c05c85d302d207a457141d78cca2be20d0c02b031a048c00d818322ba09540d080c901c203540c08481091e058c53b87b32b8a053a0d0c02b031a095412c915d0e7a02ac0eb81a90a5606820ebc02b031a052c078915d0e7a075c0d081af2d0a0aaa0ebc02b031a052c081812302a6112412c80ab093a537c0ea94dd03ae5c8c274848f04f20fec0ed8fdd0f1259cc26241d3897e53744cb80588307060c0ae80ab0056063409181d300d201d40ea8255060a22ec78183c71da9074e01580ab031a052c12a81f9002618bc86880f104b25af40e941f98c5e4344078810d000e010c0e9cec103a507c612a830483a709642ac81d51c121d9a0c1c02b015605740c141d199d6358c0f88d8083070634091818904b21cf48ae8255030606840649727029d06868bb8449024642ac0a596ef21fd06260d784e50352)) (q (ReplayFast.packedGroup 6 0x16841ea80c30741047e2578b5e822301e4089811f082e0444a9d85cc8223044c08f8417127601e427884eb03b2173c0538351072a09a40a688c7101e20c41bd95270222104438f414d84d2044c08f841700f2076400a8819019a104473a411f829a047c13480790346231c45b880f081e01cc13588310f0e3fe41a987b511a10d4e0398831022612ec919830b117a50b443c95070fe5068e03c80151032204c207826b0f1a461c0b58647248a16acb1f9561003e094429e880482d701e40b0807901a23e2a0a6c16b023e053413488d1101e23340398a79106105ae03c84e309e2167c1a780151032204c9bb881e829b01e408f8113097605aca8395271d7204440d18269118e22dc40788cd1062053443c41a380f2005440c8813103e1c4c400416b89c601e4278859f023e09a4089834f06a60d440b581a303b2029c05c837b002a20644098fc1081e23ca1bdc37b04d1068e08f90c900f203440d1437b90621fcc727880e834709a4089835306a20fec2d5837b002a206440981a3103d0dee46388b7119a068e0d184c282d7047c089819f0172038c0ec411f8226106c0ec80cd24e501e60898f490ec24c2420e873d0b56029c08f8d371d3e11dca9d816b002a1f8c4008823103e0c5c33d807882d722dc3f988d11062203c46684b502b24a9c33d816b0e19047e7a4873d08de047c1bd825f117e20c4407831f022a29e423a437b88de3d241bd88d0823f11bc7a4811f04be234208fc46f023e097c45f411f88de047c3f180a90fe5047e23781131e921cf425d950704be20c44078879063e29e408f8475919a51b4a8888b688df00547a4882308de005419a81131e921cf425d82690fc6541c24b88011672201a237c33508ea09a400a8f490e7a11bc4004475802a3d24411446f862e11bca7b87dd0d7216ac49d885b07fa029c977826a88c31fcc00a87e286ff0dfc690445f9ca21e4a21cc34919cd0cee12a834306750fbe27884e3060a169c19d43a184aa007c00b8021003a003ca4d802709e2138c7a485a11cfd0cee278801d041e08ea195c35717e508ee11d889f003d0a96152831329b50a965558315153904ce3e1831722ad01fe3e18317067501e6a7a95de803f04cc5a7807f13da00545a4801f08723f9c988927309020a94b70841b065650a453a8b5d16b24bfc03c90b306d22d844a58b3f0cf65092195c9ed002a10e400f931109490a964f6801508722d2400f927326221294b70841b04b22b4c735835716ba2d6429e969e803f0a9400f8794854b04cc34783ee826727b400a80a91691007e4f6801f002a2d240548b4e803f27b400a8b530872007c099807f167a3c7425482a501e203840a542a58c7a1844a118af305be0a9429c8b5082672cf403f813327761ee2099c07f0c223eec4a4401f93da117c099801508722d2400f8a728267117c4f68015087227b40ba845f00fe00545a4832b16a62d5c31c8133026a0e82099c611096e12a44a48133022a03e492a876524b22bca1d0c9ed002a2d24195807f295e2524a569539271a0e82190c12f0642061a22fc9ed002a2d240738b4e8877126c9ee4439ae122d2201ec03d13ad10c6616801514750fa600a8a3887cf2a445fd43cf9186005440b43a3802a01cc5fb42c7813a0e7469f404980e60122098c2e305ce278a05ac0b51b65039e12c80e703220c8400f917081cf039c91880a904be04c40cb902701ce097c0549231144a288c51483e907cd04c65118a291386415448340f79cca386c0d894d081cf0b1c098825f074602a407380f71f6a28943c586110f06241c511938b023709644eb40f78d1e09541828323015203dc81f811b08fe123434680d701c6546c7af887f0759039e07383a384be1a3c1d141fb8d1e0954182819701520f3c1a5830b04b210c457481fb14510f3e0cb81271f960f3c85b44378cf64c0c2bd8a22826304bc3478191026110c624d89e314a615ecb52442f9c3639fc10e8d468587049c5a682c288171fb438643f3920e57e450543e9863e270a0b9c5b302e50f9e4eb8411232d09b6a01826d252d0e8e05483a2879f192c093843b24124a121e3c9db081e27821d6ca23081e28720b5cfdd0e0205ac92d8584874f103429e8cf687470e8c24d8a268747270c9028787074628a2136c411179904ae215812b04da3fd21d1c7b514450e86078966d11d50dee41180a911dd0d66482807312dd001e5f6800714310cae191827885d7589c205934685d33b3468781eb1d110b1e0548a268577282c1708a24856b339466f842d19610aae0ef8d0a852b405c0a8428b9d763cfc0f58d2884f300041a54263894620da127c9e713ca276c4f084a10c2215e4a9041d583aa389c70d81df1c9907ee31c86112ce24a220fcc0fb20cd07a6505831b1451076e1fa83f706e240d20d1d487052105fe08f887d222d016602c8e2082f32c6c05489e282c704549139204829b103ca35947a8273383413f8e0e8237006cacb40f786464592056c63d07c902a612f80a90236053409c8159015a03dc0de830b27322dd4b418bce81ef02b408d814d02723ed43c38ff902b205e49038fd0815b053408d80a901ee04e40568159246218bc0bc8197240e2e3c30897c90a7203c473c8f450ab104e60398aa515022a9c07f8411252d03de03980f7246206f41858139150224848818aa681ef) (q (ReplayFast.packedGroup 6 0x3c520f7c28d015214f40f741c781aa03dc0ee819704aa007c0e386412fd6095465c41ef8a7e31da0e3ca9b032e03dc1a580d504aa1ca401b40f7832e097c12a81dd00361d5c07b819583ba06540e381ed85160aac0f681ef1a250aae8d18ea081ef003c12a819703ba006c3ab80cf0686007c03780b103e21f540de80f685230f6406d83d0851f03548d8428d83ba2ba429e8a5284db003c58f42698476095c107425b955a00544e3424d84aa15c400f420b99ce007a05ac0b504160a2470c420b9c960a3c707413984165c7c09c420b9b6236cc13e8dac816b02d46df41d983e20c0a0eacfaf1d8107262338672836b0d2412a80fd003d06be6c08ebb042e3c2a0d5c52f286d068e11581f508ad06561748d0903ca0aaa0c6c30b2e7100de1a18255006e007a0c4c91d1d61016e758805b1ed905ce12a8641003d01b612a93c0801701b412a801b27820d2412a801f004e002a0b8c17102e63c441438f4082e705c4146827f1e49002e1a4800b1cfd05c67008dd905023792036c06d02db095400f87d50609051eae592ae823f1e5c957406d823e01b400d825528661e5c78a92ae823f002c00b408984aa10e400f406d8016095400f806d0872006c12a8f150cad01b60b68255068601b400f8ee70d8e0d240d8818504b253446ae406d8686047c12a808b0016006c00f83050d461a7c036825904164204004808902e2051c2494171ae2232dc653827f196905b612a856e828f505422a411f8506095400d81470415002e12a85a5003e1f54350846b0036047c13b95c70016569c957411f82da047c12a801f0b4a1f5435082b901223b0400d9407046e03fc46f416d84aa169400d816d046e493c1a486a10f5105b600d825508d6039c139801f0b4a1f540b0c6a11d81053651483f31385047e50e80010152300a089c137003d03f67198e1b042e351a067c0cf01b3005440440cf910e033c06c8255003e1f540d681a9035e03f40738ec10d420d0c3c081131d363bac10c8f26822706ac789887281fb033c000889681b307c4067c859035206bc86040bb89ba4ea2040c47f28dd01e612a872880db095464f405780ae2e7c00a8a0680af015c0368b8080af065c073812700ae2ed4a52805f295a4e346de80f1174e2eecaab8bbe80db09540cb82590eae2b7c159806d177e119c09281d480db003c503886900da2a3c0398123176a5294232824c80db09643f28ade80af039c5958bb48043006c07382550c4e476caa281b50a160eec0ff8020806f0d1c02b402187760e2cbc281c4803b003c35480fd095a118c2924007831a00740038a24803b003c0738255003e119c83188772e3603c400e816d2f7a20840d0881d0c1610da00ec01d2e3628a200eca2320c621dc01b80e7021a125ca30830b0b66282c2089410800f001c31c84970042288c0f982df003a275a003c4c101ce01e40369441000e295c8ae8a0905aa069a036d15d001e0954b96830500160034004865901ce09c44fd862f0c2e09b40788dd700da44345748fa880f3039c03c8a290cb2048c12a972d064a0c1481b946113f609c40078255021a18bca878dd700da070203cc00f0cb201e4b968325031202c203cc00f092e006c09180e7098251040038a57104214e40f9904b05be182c30889e7021229749b08a4b1e8a15d408186fd017500860738a0a803b096c07386390d6607a40b98a22802f095400f8349085d003e00e800f002a13d403c84e3002e18b4275811f103615443858fa8803b044c0108419127616ac06c845b003a003c00a80791036204c0a68822803b033c007c017003a233412a801f00420004089800f09e2138c20d8ced033a076449d84ab01024afc2d397ea803b008400e800100f2184443688c881b3545c06c93e2803b008400084f500f2138c00b801c829b4b2c838925082232b5c14840cf802a033a010c11100f2005c01084f509c618b40b08171101e0534b41885f00363dc20b8c0151015058603c881b002a23220a6c021002e01e400a88cd0c22232208fc01700f2207c308881a822309a4010c02104aa007c088825f023e15ec40c411f84aa13c4271801704be168427a807909c6005c3168fad10ce006c7b641118042033e00b881e8043095400f8017015223a403c88e70dc613d4271862d001e0084067801b021a218c0e4918f01fe1da46e481710f9a087434940cf802e02a403c88e70dc613d4271801d8c5a3dc200bc0cf002a007400b814d022209a441888d1220e05643c38ff90f6a0df446380a726110446067801d029a095400f80a904be05844728079022613c427584e3082e235c2d18f4b0aa252842be80911afd033e00e8017029a01e4411881b1002205406780e7249a201a067c0791036203c08790970b5624ec067885a803b053469384ad002e053403c81132a22106496c846502220cd400a84611046206cab78800802f005c40580731135005e08f8255003e044c00784f1004200742718017095a06549f484d32936104c2d18136823f047c405416b86161b143298d56829b202c08f8b5f015212b444d411f802a222a088c11308320764053923908c2203c45b8831254e03e420540d981b2030c0ec407982d6044412a811f1e9601e427884e30b46003c12c81c507de0cec919411f8222095403c8113069e13c427584e3082e076449d85cf023e) (ReplayFast.packedGroup 6 0x5af43ab8dcd02e2086c46f80ff01f6074447f4271a8c245c413840578ada015a142c0131442004c60e825f022e004c0038255003e096414289ab125226a420a871106120d62142c255003e045c0098285163a299c58c84150e220c24573428580260a1416e8bcb022e004c20a8aa2850b045c79a400f801e0eda04cc00f0131030600780c0816f003c05b4263801e1632014c00f0051093e00791d0849b003c7914219801e4a020fdc00f251507be007978883bb003c1cf41c9801e4c9a0e3c00f2a5102c600780b0832f003c9c1418f801e40aa0bcc00f0d1105ce00790be82a7003c82b4125801e44da090c00f21b5040e007917681ef003c3d7408d801e3ef202bc00f09f1008e0078022805b47ecab382190059004e0ce8001000e096412f80f70026015c046810301f204846388b1700ca04942ac8c6d0b3214fc6378d1901c249d2092c25f033a000412a801f24e64c4406d80e118aa02446744121800e097c0098057011a040c12c819d0002095400f8125164a0194090927321124c440708c830b4a20fc68d41258b7a0232090c0f7000e097c0098057011a040c07c82590b7a2c94640853f299a1be46314103934226ca046c25f0026174c000819d1cb1015e12f8259033a000402b908924ea53340708d051a9646741c18e6a80af097c0ce825500ae50ac2d2405784be004c2e982590002015c2ac808d08423eda046c05701ee097c00985d3033a000412a801f2d2e54540468e7d0afa319448c8c5880af015c12f80130ba609640ce800104aa007c939931101c25a5ca8a8e7d0afa2c440328d0080af097c00985d301ee06740038255003e040c4d29515137224644da93110b4a1c1c02b410384be004c2e98259033a0004003825502064c4421085591f6e55940908f631eca18442d989b6824314e429e89408207095400f857b04be0674000937c811b31d463495150afa100a02bc4031339004e0ce841b24ea49ccaa580f704be09640038255003e156409085a500260d0402b89b30886318a02bc0570a72040c589853b0946040c4cf8c6901f2019408a861124a9015e59489b7074e319a009c25504be067420d92750242169493982590ab2552c07b8007003e0234092801302a6015c0818c6482a7095400f800704b203dc0ce841b24e649d412f81212a961694000931d0119049609285390206098c58841258c7214ec1318103133a497c55f408d824a054c046853f0122098c6304153894626bc37b8ac6824b3fb449f945914d10236251853f011a20dc4d8408d81f20bd49ff808c820710342be8f9681ef097c12c819d04aa040ca6680f7083649cc93a8559051a21ac2d28fa481ef040c12f8259033a000407b90890ab20a347b340f784be174ca6680f704aa21ac2d28375147a29142de8284824355449aa901f1cf5040e0ce942b01ee096412f89e10b66067412a801f13b615f414289dd0836552c939927513760c7c0a940f7800e245c12f8a5704b2279c12a801f00ca14f4a668a43125610342be8749071d02367168ac880af14f429f8c7e802725042f68b0e800f096402b80070026524c57a40578152015a00bc6a1002d015e00989d6800f015c0cb800704f2004c081400781ee097c0098255003e27944f3812113be07ec00389d513760c740464121801e03dc00989e713ca200c02b825f032e095400f94ad20f61694b6c89db13760c7c7bb408d93c227944ef89e713aa126c33d8643108d015e12f801304aa015c2d294ad011a3f1c081800713bd040e0548af4811b004c0738af480af0c2c009810301ce2bd412a830501ee097c009819708ca52b459586fb024a01bc0a98057011a210a081c0f70206003c12a83050026065c7e38123117609340d487570a5645748bb8057089201a4b774103af7603840c7833281ef097c009819704aa040c00585a502420c941918fc72e4a5b64bdd95d508fe03846ba80db0d86052c07b85ab01e2276cbe389dc8243097c081800b2929040ea568013032e09541828e2b06960c947e3408d811a2c84b6f8b0e811b184419b8b252ca62c4a02bc05701b60354bdd805480af003c02b825f04b2004c0cb8255024203c40818023011a0154a5696d901ee276c0b9886b07fa106c6cf839313b903dea56825f04b2004c12a801f01ee2c8cbb38b0c81ef52b412c801304aa007c07b8b110afa02446bb40f784aa4c7400f408d84aa038406480f7073a0a3c38e808d24820d8a07bc0e104be096400992b102e602a40bc97bb01ed05e6070805f04be0964009819704aa007c27d901d1cae0b047ac8dbd2a9905ce4f289db13c215e4a47412184be0964009819704aa052c9a880e10242400c0e294e7051e146c0e4817302f2077405481c715d23d620eec0f7058237fa0b9c19702960384bdd4153849e278a090c19702e503de585840d1631015e07b819701aa052c14580f104aa09643ab8013021a4b1c090815308ce18bc0bc940900ae5f2456c41c781520f1a07bc19704aa007c12c87570c81004e12a81c70026065c233814b03ba4c8c07b825f032903deb1689ea80270aac8ae81c701ee097c0ee819704aa06540e285111ece065c12a81dd04be0aac0e3819522ba0714288814b0536007c14681ef16565884bdd852b01b60744048965900262f8a155c1c704be07740cb82550eae0652145c255295a)))) (q (q (ReplayFast.packedGroup 6 0x187c0de91dd024e192c233801b01ba059c0a841bda3ba192c00d90ad02cf571c80b94d302cd05b613a8e252f690596a84801500fe270a0a7c14f1c9904ce32b8116804f074417a802682630054098407f82ca04cc233807f05fa005400d80cf02da078c3ce91af144614dc286861f0212086450f413385fa005408b8a2505ce0c4c85441298d1e0c0a03fc2fd02ca04a400a81170266282c5128a2908ce01fc17189d71ce255dc511413385fa005408b813314510596189801502c905b619a830282cb0bf44838117022a0b949f04129822e0b3c1878015000242a4510411782da006c05840d1817a42a2058c71713f5027e05e890913fa0b4c506409d861a2fda040c545144100ae01f802b0102105c05c8399072a519422e837103b6173c0b285630ad202c424081812006035c1ea4081805600fc2e9402b805646d401f80a9010200540e98c45013a045c7b7409d8b5616c42828c36810300fc05480810b56141444a4081813e00fc05491b50102294424d809d082e02e49f383950a5a173c20881830ac63e7c4f3857b0225027605485d3149610247d080e31d01020604f803f015246d40158081035204a40688a2f013a06f4516409da36a28bc054841701724f9c04e80a1082207c61f58f5e837b126c33d8409037a1312068c09f007e46d451080d1015104a609491b5144104a633d80a9025206f63c3909f13ee1ae2094c49509850346936888e813f00fc05491b50056020412a8a4f14ba28d42d983151f6a1e1c84f84db0d7102762e9935520320e54af18371042a098a040d1b5013a020410581bc813b00ac08f809d007e0c2401c8010813b02742c48575003600fc054812903e2005401581a91452027c160849726c25a941f3824d13ad027e00a860b0c4e289431c84972095027600d84af03521ab43548a7701a25e3c04e809f03f5020600d808083e30b1409441bd816a028418e87a102260fc2094c12900562fda094c02b00e6286a040c0b501420202068c48d095e1a7480183d881030c74023d0030f4100ae00f8081025200ac06883068057011c01f817500560a12068c01b060100ae003802b0ba6064406880a8825b09641184129807e011c2e98191000e05d425780a9050a00ac068c8951d010206009808101a212bc06481f100a90346040803f003e096406280d1044200641ea83d30a2e0e6c09c4081808e06a40c88007003e00fc0ba832104460594040812d03f6093c01c80e504b20ff400c8333050a00ac2e9801f0152225414b82cd1dc102060c88013030e020401c834300a902060c88181091e120412c801f044206f428b8290808f064401f841701720e641ca946503b6088c0b2804708ba1fda01fc1b5007e12bc2c8842304ba08841ea80812b6608d4357403f88460974110812904565e3c01f851e8457097c12e8221084658242fc83eb1ebe2ccc7b3412984ba088421181a9025a04a41368a9b0bf208ac00d89a282cb02740b2956c84ab00540398c42816312fca2280478352008c127804707a502a65118243015202c210ac215203d007e12a801e869308541d94345842a59da1a0c2150b010cee10a94e4866f085422b4333842a14aa192c5ad003d0c8e1a2801e84c7098c00f40298052007a18fc397003d0c76a2d801e86130854a0b4307842a52fa182c21529b10c0610a93c085eb085464f42e9842a546a16fc21520090a8610a82a085bb08542b342c3842a4c4a033c21500cd0b0610a8942857308549274299842a0a62155d33d003d0a3610a9780851708548464277842a15ba138c307003d0986870801e84af08543944253842a4e12128c21529cd08c610a8cb8845f08542d4422d842a354a115c215291508a610a9540844b0854a0c4221842a3fea045c2150115087e10a8fe4811b023400f420f845a007a106c231003d082e114801e841308ac00f41d1845e007a051c0a3003d071610f801e8387089400f41c18442007a0dfc209003d06e60dc801e837b08540e241b7842a09820dac257003d0616129801e82e308542d240a5842a02920adc1bf003d04e610a85a0823f0854180411384a2007a05ac59d003d0286050801e8163004c60b406daf0e008a00cc2550032146ca72801700aa005c436401984aa006428b81c51ff6010c00b8483068e06f400982550032145ca72801700a900663548017803201b40588255003e1f5400b8ec0803301b41a48255003e1f5400d80190c06044c86880b48227006430184ef09d201b405883430692095400d800101ce047c1618ef1041a044c74a91691831047e00c860309de01b4058834904aa007c3ea801b016a0dac10781b4803301b4058834904aa007c3ea801b04ee571c00c80b50d4206da036c0b1003609540e181c11cbe01b2089c255041502c6759834301620d2412a801f0036000464f811f02261a84ae580e71dd2056a089c113023e03ac12a801b27ea0d2400f80b50fa9047e003811f0036042a08fc25500364fd41a4801f02721f52089c25502c2027c00d93f50692007c3ea810d0272006c0b0809f021a09549fa801f023e1f5207fc255022502c61a480ff0036033c0b08343013e02c20b0c25f001503fe1a48255068606141a4801b068609c412a801f00da1f540b0834900360d0c1388255003e339c036c34904aa007c3ea801b054601b4a45910d254a) (q (ReplayFast.packedGroup 6 0x12ac02b804b0d92011c1a381a304720304268404b81761b0402540bb80861b141a3942a808f011c361405791f2007c05b800100ae08ea05bc139042a1a343614057808612ac47c801f0002012c1a384d3079257d2021c04304d1012e0ce8278808723e4021801f04b20cda021c00b003e00040ce97ea806700044ba400d88c65c043fe800d28ea44e2006c00112ea191c01984632e024a6c266847f265e49cc06b80dd033a5eeca9f800d0ffa00046f586750406402cbfb8b7f022608ec145822f05a215b474c8173017a22647688df31a363aac7aa8509009900ce3fe864708c6000406d80e308363f9c23f932f05ee02ec33a820300ae2dfc11d400d8002118c3fe80cf2df600cc02183cf035a06a400684e52e0244e480788b5047615e4206835701b63e1a021c81d002a232a019c4ed0c8e0964307403183de1e72013c2f3061a42a2012c1ff036d000e66a8003004a0bfc14c4025800608dc66a40038856000c0129003004e11ec025848900061ab44f840278006006c214402580860a6c086400399c6121c23d9003004e0f6400181f5200232fc0128297193a33348008031197d009608b820b05420a8c10d8284800710ac0018043004a006c08640258066009c05b8025193900c601883b102750096801848708f60f641438c91004a071409d8cbe816f00cc001845108a60b24243847b2006009c1ec8cbb1982331c11282b7193a33346698c9107620a045bc8383016e333a019c003090e11ec801802707b20be40fe82a700660944080403385f200cc0e28cbf06b60d5c64e813b80fa007c1af86e68067400c6664003890e11ec801802707b204ec17c81fd0532146c290833b13de09ec65f8ccd003e114422982c900060ec46638cc1197600cc15b81e68067276c51582d7141d000e00f8c9b192e3264019832b002a000a09dc48708f6400c01383d909161224ba281711946326c64b821902765ada0b8c027090e11ec80183d90412082c14c860b2e8a114422982c902e206346568c93027633220c6c01f20060ec40c681b903fe09fc05e8b2c831b06344ed8a2b141e019416b8c8e831b005425180f917aa485c57f417188f6007cba2848720060f640c68171037207941d8890b002a261a0f2cc93197a33240f28934831b146c23d848904f60632104d74508a2114c16490030412006c08b828d045a09fe6648c8f0706332a116c22d055a09fc15b8ca8855b400c6618c8d07063312116d003045a03ec13f88fb198508b68018cad195e0e0c6454209ae8a114422982c91976330466382b70cee400c482896d11f602446514027804e0bec66a40278472400c104802719ba33841c18c94804f009c15a420984125744156822c804f035c01342b58472400c0258ccd199e57441c18c908533400c15a429799a2086c64e41e7802a2f52080c451088a19cc6668cd3198e333c64e8cbb0762197c0f38b0e816f144405b4003803e286c4eb82ef05ae040400186f0850f32741d88ccc850b325c65282871931063635696f882e329344ac4161803e015454d93d28033002416f400b80f2097c00f800b02e205849e98259003105860b080d7031a0d2a13ac5df0bba3da20c4c1891de509a612f801f00020674009826d02e209a41a6426d80b60bd4afa426982e20b0c28982cb26a907ae25686e525b1022e0458277205a3aba09fc13f022e38fc91e8cfb051a07ac708413f84d2045c49889d3021604fa134c267000e06da133ca4d04be2e12131c2ef1a89054e99891af040617240a9425584f61a420aec00702b90226044823a849b0ffc9124245800e5f9202bc1ad00ad08d619e80ce83e307dc00f41a18342033a05bc1a10531026e04d84252a760054513809b0cf65fe435994c3002a019c50e88c10369026e03380010136109454691210326120426a844d2156060408280b701922b047af4105ac360d849a9835d09be09a205bc1931cd5026e548956f062e05d400a887b00ce242c35983350002026c6a58357065e3de204dc015122a1acc19a80b680cf12ac91c81f106222ff4033810501360912082ce9f095648e41f3406783e2019c2558e9f020a08d491c8c4e820b019c25583112472041211ac24503e2019c2559239146e08d4b488204848b52b4a668549095644840338e9f062252b44c98991131e242434194ad1246019c2dc42358956448205bc01514520f9c48382f3244502ce2738933126e0e1c4c7409b8c7219ec25a8376810b007c3704067895648e40f88a1b062212ac88a844b08ca48e48908001036a07c474f80b3046a264455b89ad173e056407c88cb09461134a2c854115320214305830b2f062f7c364834904de02dc033809b2be908d64bb8611048902ce74f911508ca07c425591212472116c18880b3146630ec4c78ab5095203e405783b483e3097488a8465002a3a7c5128015120e4f8c0da80dd05e6107c00a83350622000411a89e503e218442508d1d070a0e0493e4235800256ea115c1b50456106404583050892033426a422b836a022c20c94a907ed081e1fc83f708924eca0d2c07313b1000e3918727040e099c00184d9034908666438c890925015e291805683f7189c15841e397b201cc50641db802a0b9c172891283a7096400b41bd8d0a0c7a0b3c20b0036059cae5801f0652355c79d86bf022d059e089801f0606) (ReplayFast.packedGroup 6 0xf9a018c00b001a0202010c00b07ce00545ad8da90042282a007c00f0061034622f9650803b189c0d0801c819f184482e40a1831e00c201ec00b007900c60678031001a043413380d108ce0284172897c81a3119c08681a301da40cc81f830b01a1068e233800d0016068a086c26708ce002c0859509021906de00581b68367035c02b415d82ba0ac20d2c00b0101007e005832e800f089c15c80068017002c00f400180020f7a0d1c0011a65029600080a4831300040c4419d80020a4a0cac00104e90416000810483230004119418d800239520b8c00109fd05be00083da82db00044d1416980020aaa0b3c00104c10076000801c817f000405f416580020c920b0c0011ad505760008e8e82ab0004ad1413d800204f20a8c0012f5d053e0008fb6829b00043bc414780023bf209fc0011aa104ee0008e848273000435541378002359a099c0011ded04c60008f52825b0004356412980023dba08fc0011d1904760008ea48237000411d411780023742086c0011bed041e0008cd4820300047b240ff800235a207ec0011a7903ae0008df081d300046c640c180023bd205ac0011d8502ae0008f008143000479a407980023dc202ac0011b4d007e03c80a10002007c01280d500a90286050812d003d0286000807904da007a03cc0790002015406a8160813f095c049c0011cba000404980d727a500d606b8034813b0e64b2f40118002004204ac00127a5024e00080b5014208ea047c995002a01cc04e81e28113000468e408580023b5203fc0011d6101f60008f6c80b700047af405780023972029c00104d9012600095f4806b0004509402d8002016a012c0011dd9006e1cd8290800f3efc2e840018156082c00380f1000202ac00f8117003600b4024883b028e195a003c0010156007c00d8025005a001c024883b013e51e2016c02500a600d4000818b0156007c016820b036a044c0ca805680a70094055801f022e030401ac0ab005a03a46898ef303a2082c6b180ff1d4201f40498f3e804b02ac00f801500a60006055801f004a00044e180ab003e000403f8a1a800302ac00f8001010200d4b418116806b02ac042402f81c604da016c02d005e034c17c8035022e006c08680eb029d00be17c802d022e034ca48402d85f200b46b181170036353c144827d1a6a357c07581071a8d00b601782f9005a085c06e8e1a805b00bc016820d019236ac1238fab298e08fc76f402f805a0be404780e91e1a083406e80fc805b0be404780e90aea00b406480e1005e3a446cb8f090a0634bc1d78a5f0dde1b6c2ed8f0f298e3b140ef8ef2805f038406e802f075e39d2017c07d05f203a404785750192022401786ef0db602540948582812b363c123823f1d7e531c744402f85f203a40478575005a037404a802f1c3503a60e080ab823e074c0ec404981d2001c000801b021602ac0128049022e37a4172890f0f464d1c956802b121503a6055801b000e042c00d8025009200040038101022e28bc84c92ad00564f42055c11701f6001c000801b004a01244878fb50f261d040038917022e583ca844025800e045c00d8001033e042c0b28dc080270094107400b8016004a00bc4ab09a5001e0ec811b002e04cc0038131003602ac0c5816c80a701cc08e400780a6001c098801b019e03b40ec813316ce05a2029c00708ce006c0678053026605740e380e924d5014e08d84670036192c8ee8127059214a4029829529a504ce098811f02cd04c608d928508ce006c08b91df0cde413c322813111060752098c1170036054410082730505046e003811f022503d60738d251ee60e0c7bd40e781ce347c1c28f7481cf0e041bf40378426175439540218566008450d8fb50f261d0401b89d7132a46da01bc02114363ed43c98741006e270c07397551449039e0108a1b1f6a1e4c3a088270366241a01bc02114360c3c010816f143500860108a25006e002c51080e7141603d412f972d1446270cb55811a81eb03d412f8a2281eb00845128037001628845138007120e039c15d8a0b003e175c2bd8f4304b20d144eb902f01e900860998a2101ce282c01081d90262270c18c83a8826304cc5108021144e097c51180e7141604c401081d907d904c651481310c860eb40f4843a8043001c0998a2101ce097c01089fb1416241c08580fb05a637a2099c00d002500de12f8013144228a40738a0b0c8620245118007029a04cc01b8a1f0b62102424b81e9281d04ce51180e71416509c50e41319452004c51085d701ce282c3218809000e241c0a68037143e1fa423697ce806f0644015801f0732105c28280b902aa5194111824f068200da080c90900e6262a07fc0ff0a1a006c080863080af045c000813100ad03fe07f81171d82006c08095c6824b2b9450d410189d213840da81130aa503fe08b92af0266143400d93ac8183076c51982ed121102f6b269143274902ee2b18124816f3ccc35d408d9c620232052c0b30311020e11083d480af0694581404b892e07e2023cebf1e1e085c6c4404381060292005c0430896194c326801f001a00040ce82592e0247bc26a800b01b60384023804b04625faa025c0010776095409f4047ab6a18b40fb851b0475010e021819d2856002c26f81f101fd010e02180070469010e12f8043095a0004ad194cd0015010e00f80b70086))) (q (ReplayFast.packedGroup 6 0x1040218048802300240f480470082036c0089003009a143caac83c11125013603e814f1db205bc2ef8170808f0024801802c8033038c217400980320d9428a900306c60d740048045078a0f2c1df82df028e024c0c8838505d208540d78a71008e32cc0c480f3009a02d410b813e809b090408b804d0a0e02ac3359701002103ce08f8241027500661b2805300320d8404a401980323e72075c0cd00ad00c601881ee818303ac098842d0201021e4bf818f0af2061a036c22300d9008e01181bb075500de1148037037e021a05dc19d002a2722047c759080202bca2a927123760f82045c0330596144c89780bb24c901fe4858015031d014603f80dd00a101de5258015034d014621292731e3a01442ff825d036a0844aaf823c80a3109478e81c305be09741084039a6de2bcc1ab818f01f2050201ac22b0072030408d8035036900e6045847d0072019c1b0841900ee033402883f680ef00e40338361083203cc028c5f5000100e6045847d083201441fa8373007101460288039807207f443d80768017002c04741f180161322009c00b002504960058124814b002c05240b3801602ca0f7c00b04b507a6005824283cf002c1d140b1801602c20b5c00b02d5079600582a483c7002c21841df80160d7a0eec00b16dd076e005836e83b3002c10241d780160af20eac00b0779074e00589f683a3002c6ab41cf801648620e3c00b11ed013e005804e833f002c0cf41c5801630d20e0c00b185506c60058b96834f002c61f41a3801626220cec00b155d063e0058986830f002c4c8417d8016264a0bdc00b170905460058bc4829b002c5f94149801625da0a2c00b110d05060058a2a8223002c4ac410f80162a72084c00b1245041e005832c820b002c5ff40f580162ff2073c00b17f1022e07a841900ce0d8404580d50001022e0338361000603d420c80c108b612e40da808b033a134c005954b01ba0cbc15280e681eb03d428884192556052412e855681eb106406684d2818317e406040f389aa134c22492e081830304005845b2a960cba060d54b0016106403380c12c3603d422d82a4818310642f880c9040d01fe0da887b04ba084411740538366030402984850916120403f40c1879a161c2f881f7018208840fa8150818307dc04a405384ba014a03fc08b0049014e21180c10442014c01e807f0552030e0168107202901fe13381b100fd03061108053012a014c12b887e80a70f348018052817f0934be385d90df102e60b990f0812f002c2648a1e81230c4c05784090b6a111c0be87ef02f610fc23993208103056424e844702ee10fc9eb84c480f7106c25583993006446422483f5014e030c95383d30b1e1c3201fc00b004e008454e800b00ce056401f835f001621ec03d80f90bde1fc404081dd1321020622c81b480f70d5c7ed8091036900fe005845b17e900c6005810e804f002c50d40218016009c0188015144e008401f808100f6062c48382f3012e287c6958a23034e5b1431e878d1416461c0eb4097801600c4010801500f6062c48382f3004e289c01f8081080a0da413587870f161cbc3ac878323d2025c511853924920266b6993f2812f002c0a6921d132a287450580f3071101ee00580310042009c00a8a27007e020403d8123243a42ac50582db012e287c04c8a23029a287408283571e79026629c8108812f4874505863d0d0a202469580b914465e740f984810916126404c8a1c80f7002c0188021004e0054513803f0102241c179807b143e34ac05c8a230822069c31e96cf14160c2c157407b801600c40408015120e0084202836904d61e1c3ac807b141604bc193974f24f2061a03dc4b1107100fe00a81932a9647f490e94f9143e288c5058773120d00c6005802717fa286c0398081001a064caa5921d05960f9ca7c942b17ea2f143058977039e2fca013c00b004e1a3c040800d07ce00c401f8bf9012e01ec4198bc4812f002caa58bf5295a4d645f9407b801600341f380310d1e00fc5fc954b17ea1dcc4bb403f8016552c5fa84b3143600341f3819310f657ac3968977178a03e408c863d05c20502018c00b001a0f9c0c980150062019c43d95eb143a198c1dc40318016552c00a8a1f001a0f9c0c98a2300625f7450585b5251e1dcc50e94ad120d00c6005954b002a287c00683e70b564a3c8da8a1c804f002c039849b004e286c5118021098614e43c5878d0f06461c03d81d71415009e0058073143600fc01083270062282c04b8a1f2af6009c48340978016286c24d8145214100fe00a803104ca287c202802128f61e247ee87870eb20054018809724a228740da8423007e095c17a88d8812f0da405f8423143a1c94921824b048e0302018c49b0b56171c50f840506d242843c387890eb24214921952d143a11c40da8423007e1a5ca54857502dd00860868111031e00840188b37080a17dc02d4021801604340c78111001a00840408b3709364cbc33c84052142016c3c490850d2a182c04b418f802a288c086800d02220db4010818f002a068c2da8a1e834751ec3c691870936060ca7d81808223043408880208303044c01e4111801a0afc0c085ab0222068c02d41118016005420b80811446044450e418181724c3c997848d092244241fb845d01c606020d1c00b002a5ad404040218042063e018810d8016) (q (ReplayFast.packedGroup 6 0x69200fc015003e0094919830b005b46a40a4401f8006192c01884bb02b200540ed91072352393c90387870f1a0c2c053817b03d23fe48c3814500820e6420b809d27ce0fd42e4844908ba113c05c853104de0722008c02f0022000c00a801f000200b4006868522a200cc086810f012e05140e7816b0b9602340588245000d00b600a81050022007c02380a9005a000c01f97d1021a18e492f8015048a052201fc015020a00b400f8011012e00d40548015083654ec08687b50c7209143b2925f231e044200fc02f002a043c018802f0006007c01f800d002a0524012803503d20434b29807b029900fe001802f0062007c01a81e9004a00540a48105009e196a00fc41b0972049c23281992f2a2cacb2a847b048a43ec0868fd7001a007a016c02f005900c600881f0805f00440f8954b03cd00460178073002a00640f48011021d00be0d2802f009200c401f8019004a04349ac80a8807f00c40128049021a00bc00a803f26b207a2018c055006212b4000816703d1015601785b5009204341b4934b0a72109a029c01502090126001864b08c600bc9e786750c1614dc36b402f83be012401780a907ba00540ea85d30842101c7d0402f83be52b40108015021e077c0578015005e4a9c0a4402f801a1c347ee810d002a00bcbe181488093019c0ef4047806a025a01cc00104e100c600c80a88007000c00c81e8800700540ee8031000601240868039004a4ee4023810924061c3c3c180ac808f012408681dd0062000c01c8025048a52b4b2981ee80730434000803903320914a7c81d90226246c01e40398002128c086863d002a14e402381650596182c01c4047821a0054023404daca6492c012860b05950126024804d00a301d40048112809b0124018819903ba000c0068107086a175c00a804d2caa106c0ea85d31cc501360ee80030062003421a810708c600f40e68049033212e423d8058809300c4006800303ba0054024810903b2046425a864323361f5c3ec8fdd21d61dd42c28379168101260ee80030062003421a8541001a00549e6817c808f011c901810903b2570caff40478e1e1c543c187df2bfe466c0be4003806246d4aa5819303ba005401081d5008e04348448025000614f401e8827009201344fa81c4809b0c6c427867b0fd201fa024c02503ba01dc8cd87d7210a1c440894003804a00540ea804900ee000c321831b081a15e405b4049802a01243d38759213e4d2c8cd81c4809300942eb8015080e17845a28579007a0714413867b0fd2021a023c021006246d4aa581dd002a18f429c80470f6e582c018954b236a008400a81dd008e1e9c29c863d0f6e199c16a91d5034218fcaa581b103461194081404783aa1d6484f919b18164d2c0d3403183ce07740168319216a0692017c60b0c22009400081bc805b0054087402b88ce054a008c4090b6a0042011c01500021a1418f814d1fba01cc092810f028a128c0478097032e056c175401b8b560054039810f028a18ac3118197012e1024008c0af0101001e013846902910006000805b0022001c0174011805a001c000809501b6016a003c277008e095c0964001800200641fe81e9081a101c02480032a760024aa5810d01ba00c2001c3e90381000600c83fd00060b1c0038001045e006c0088161032a07a200dc3fd00060004023900307aa006ca294001800e0ff40018093004607f404990030001008e0498221051e0002003c3fd00060b1c003809303fe08e40414007808e087c09640038b2e014400c83fd008e000c0bc800701ae0314269809d06d9001e00183fd000e5412001c003091e00441fe8acd000f400c04f400380ae01441fe800709761f9c86183990856000c127804d1599001e00c80570b1201441fe836d097254ec88c942b03d60154224844b089a03741ce802b00a649141128ff3000e06ac0db82c901de008c066805c805700641b683fd2a7600aa02bc04702710156a2883c2805700640f4840700ee043429c857507fa011c3e08053005602ec2d987b50bc5014e16f809280a306a40d68092809b1a740614047895e12b4023801903d20126208840d03c5011e02d80e10011010e08a81752bbe05dc1898124808304540ba8125029a1834b658176804b289c00a80f4803300940da4013884a06d400c801324e5006643d801904ba02cc086803d036a14fc00480d501920144a6b80a504a23682012c00901ba015a00cc1b500320094016ca9b0011009600c85f904ba00f401280dd03d900960da80190bf2009404a82df0bf60b7412e803d01ca08448ee810d0a7e0632012c011036900660d981b5005a06d412e82310049004e06e800880230354004c1b30022010c02480e9009a047c004823f0275002600480410032000428580132fed0106008804d008e0102024c049009b095c00c4049808202240088217001204cc1c08147008f038cbf7404380323fac0208011019a5fba020c0430112002409b838101fd00660448009002201f402080190702236200cc0110031010e07180fc808304dc10e811c802700440168009008100460048011002601062fd85f90001004e020801300230044020c00902d9004601280110a2207fc3c2808502520924075805480234004008802f0012094c000401183ea00240db82530bf60002004c0090022014c12e8221008e) (ReplayFast.packedGroup 6 0xa000c0d2804100020094003800d0219001e0088003034a0004012849b000a00640f496c50f123f74020800b0052003c004860b086603c47c8802d0c5218843c3909f1ff2001c00d888f003e01c4035801300460244189860d0086025c0ab80a7032e105c93f8d988027192c097832725ee0cc407b8037007d004600080250022003a004c0050006069400c81e908225b143c591e921d60004012800f0026001c24d87891fba48bc1c7911106aa10cc07883230562002412880c080270004012800f00be0042000c015000e000c0208013021a00040d2801903d25b143c48fdd000a04d400b82e5016206e4313803102ba07ec0168045014600ba00ac013021a000c0d2801903d25b143c3909f0082002c0148015000a110408a80231b52074c92e801e802f000c0d2801903d25b143c590eb082200140a190ef00be03ec00880b08027000c0d2801903d25b143c591e90f061044020800505e6447c29c9249087a0262006d6510f1643ac3c182f327aa184495184410a6619a2003c003034a00f4003800d009e0432006c00500060694020803d002607a40068007003e0ce401296510f261d04458401380ca5b14208853d0f1647a4875970b04c500360028041007a0bbc0328003001a0692007c0b10082000c0d280d10009003602580b0800f001402082ef00ca000c0d2800702c6008401140078006125c0d24003801a004c00e8025004e003c01684ab002e064c069800307a60f5c01d851506c5000e01180250942000c00f867b000e0e441cc80970b620da420383e30dea1d7c09287db062e59aa007c0070006007c2d98013003a0e9400385d7081a00942bc8357004e4ac47c395bd001e000c231801b1f12158c01581732f62064c8788107299e3dca015c357004e5a6c0034027800e000c00f8421083600b47658096801f000c00f8005001e02c200ed08901be54ea009c013000a04d400880b1021603ec6774013800e000c00f800500be003400880b101f6003ca9d8421083600b405f8096801f057c012400d8082000c00f810d000e55f40024007802607a2001c0030326001c0f48067006a1094016809707fe39d2003c00303260034086802b24ea009400b96530059000e0118019001a001c007810d004a1844001801d004d00ae006810d08420134016401d800a003408682f303d258ec39d87832491003e0028115001a043400d84ad0596003c3158623032e000c04b8963004d001e0028135001a043400d80b101da042c30b80fb288612b404582cb001e00e41858227003a008cb688006803b00cc256819309a6106ca174005800a00aa008c04100120014015801d034a003400f809b03d2011c01497d1004a223c3ef87410021011e8cd82d902321f6487987a503010076260800500563ed43c98741001600a4004801d0022007c089803d1a760bbcb1d8022803b1304002802b1f6a1e4c3a08009033e00740f48185004200f4458801e803b13040058029000a067c0158fb50f261d043c587210012004400f869b0396044c01e82ef00c500464588180800b007400881a50006009c0058029009200140239235003253f40c581e9003e19b40114047803a00240898051021a000c013803d05e2011caed4051803a002402881b50ab1001600e8009004a044c00180270022069424d800b00520074002810d246a062c03040058006009c01e8011001600a40d282f1019e011c00f80051a76008a027c003004e007c0e98aed22e901260588051007a000c01382e30022002c01481a5003a011c91a814b021a03c429f80bc808f000c0138011034a062c7da963d0045004600e8199295a00b4bdd8425083607a404b8047021a00449ac8024808f07a4232800d246a007c014931f2e5e008a008c19908ca4144256801f099e004420d8096803b007403a80dd027a02c200ec01d0083000c013401d80d201bc00d804103320074091806d01961cca00ec0410332119403a804720b20072023c02300ea00f40208199008e119402f80f100925b840f4940b285600b2024c04902190076011803d00520b5c027800d003a007c0bf8024809f04340118049800a47bc01240478a7e14f408696e103d1010603a803d034a03247da878b23d2125c02f801901c207a4208853d03060e348f885ab06ce0fe404b400b834a125c03080210082002c0d2801f067e00ac091818b1f96182401e4041801606940f0810c80170acc005403f8c5205cc14e81212b2a158c062811a806306e4175400b80160742017c00102d100b64ae814c805715240a440298e320542011ca8d021d007e5438104803703640a24011880e1eb2007c00100520552001c015000600bc08740038022069400186b30032066c0544003a6ce007c00180530ca6003c093955b093a48143c69187006212ec00d8467014207a485b9325082201d403780c701be00f40958d990b562d1200dc019021a1274902878d230e1e2c3c187871ff2006c012801501ce0f94208853908824a7c8c5937a803f003c001829f0036005431781c700f1006e029800f0062000c00d96d70055006e01880030ca6491c0f4810d2d0602c488387890f0e000c3298e31248a006c011400f8022003c0eb810c801f00440d2800f005e00540f2802c801f00440018015003e003c30581a5108a052200fc01f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37408 : (runProg 6 (evenMask 217) (s37408,get4 s37408 0) p37408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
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
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h36 h42 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u43 (R u42 (R u36 Z2244 36) 42) 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s37408 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4124 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,(R Z5120 u78 78),Z1031,Z1031⟩,⟨Z2051,(R (R Z5725 u29 29) u93 93),Z2051,Z2051⟩,⟨(R u49 Z2902 49),Z7288,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4506,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1311,(R (R Z5236 u29 29) u93 93),Z1311,Z1311⟩,⟨(R u109 Z2317 109),Z5870,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3117 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z480,(R Z4906 u78 78),Z480,Z480⟩,⟨(R (R Z1566 u78 78) u93 93),Z5375,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u49 Z2528 49),(R Z6776 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,(R Z7603 u30 30),Z3452,Z3452⟩⟩,⟨⟨Z772,(R (R Z5009 u29 29) u93 93),Z772,Z772⟩,⟨(R u36 Z1850 36),Z5596,(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨Z2757,(R (R Z7030 u64 64) u128 128),Z2757,Z2757⟩,⟨Z3737,(R (R Z7814 u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4186 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1123 88),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u72 Z2090 72),(R (R Z5748 u29 29) u93 93),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2976,(R Z7312 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4539 u29 29) u93 93),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1350,(R (R Z5261 u29 29) u93 93),Z1350,Z1350⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6072,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3202,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4926 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1604,Z5412,Z1604,Z1604⟩,⟨(R u49 Z2591 49),Z6858,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3510,Z7709,Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5038,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1931 109),Z5616,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2782,(R Z7132 u92 92),Z2782,Z2782⟩,⟨Z3816,(R (R Z7841 u64 64) u128 128),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4302,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1161 23),(R Z5170 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2224 43),Z5779,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3016 43),(R (R Z7354 u16 16) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u72 Z380 72),Z4573,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1397,Z5291,Z1397,Z1397⟩,⟨Z2435,(R Z6498 u30 30),Z2435,Z2435⟩,⟨Z3252,(R (R Z7488 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z589 u44 44),Z4949,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5447,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2650,(R Z6927 u16 16),Z2650,Z2650⟩,⟨Z3619,(R Z7764 u92 92),Z3619,Z3619⟩⟩,⟨⟨Z930,(R Z5061 u78 78),Z930,Z930⟩,⟨Z1976,Z5651,Z1976,Z1976⟩,⟨Z2816,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2816,Z2816⟩,Z3864⟩⟩,⟨⟨⟨Z149,Z4450,Z149,Z149⟩,⟨(R u88 (R Z1249 u87 87) 88),Z5196,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u107 Z2241 107),Z5833,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7373 u16 16),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4654,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1423,Z5351,Z1423,Z1423⟩,⟨(R u113 Z2508 113),Z6674,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,(R (R Z7565 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u45 Z633 45),Z4987,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1780 u100 100),Z5487,(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u49 Z2692 49),(R (R Z6992 u30 30) u92 92),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3686,(R Z7787 u30 30),Z3686,Z3686⟩⟩,⟨⟨Z992,(R Z5084 u78 78),Z992,Z992⟩,⟨Z2008,Z5671,Z2008,Z2008⟩,⟨(R Z2861 u64 64),(R Z7250 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R (R Z3930 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1078,(R Z5126 u78 78),Z1078,Z1078⟩,⟨Z2057,(R (R Z5730 u29 29) u93 93),Z2057,Z2057⟩,⟨Z2942,(R Z7293 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4515 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1321,Z5242,Z1321,Z1321⟩,⟨(R u109 Z2323 109),Z5956,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3139 109),(R (R Z7410 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4911 u78 78),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R Z1571 u78 78),Z5381,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2532 49),Z6790,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,(R (R Z7622 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z776,Z5014,Z776,Z776⟩,⟨(R (R u36 Z1859 36) u44 44),(R (R Z5601 u29 29) u93 93),(R (R u36 Z1859 36) u44 44),(R (R u36 Z1859 36) u44 44)⟩,⟨Z2768,(R (R Z7035 u64 64) u128 128),Z2768,Z2768⟩,⟨Z3759,Z7820,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4209 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1132 88),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5752 u29 29) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2987,(R (R Z7323 u16 16) u30 30),Z2987,Z2987⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4546 u29 29) u93 93),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1354 u92 92),(R (R Z5266 u29 29) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2339 45),Z6178,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3206 u128 128),(R Z7456 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4932,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5416,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2605 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3559,(R (R Z7732 u64 64) u128 128),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5047,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1950,Z5631,Z1950,Z1950⟩,⟨Z2786,(R (R Z7166 u64 64) u128 128),Z2786,Z2786⟩,⟨Z3827,(R (R Z7848 u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4326 u29 29) u93 93),Z88,Z88⟩,⟨(R u23 Z1167 23),(R Z5176 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2228 107),Z5784,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),(R (R Z7359 u16 16) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4580,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1410 u92 92),Z5308,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6542 u92 92),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3262 u128 128),(R (R Z7522 u30 30) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z606,(R (R Z4955 u29 29) u93 93),Z606,Z606⟩,⟨(R u88 Z1665 88),(R (R Z5454 u29 29) u93 93),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨Z2665,Z6935,Z2665,Z2665⟩,⟨Z3654,(R Z7771 u30 30),Z3654,Z3654⟩⟩,⟨⟨Z934,(R Z5066 u78 78),Z934,Z934⟩,⟨Z1985,(R (R Z5656 u29 29) u93 93),Z1985,Z1985⟩,⟨Z2827,Z7200,Z2827,Z2827⟩,Z3874⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4462,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1278,Z5204,Z1278,Z1278⟩,⟨(R u45 Z2297 45),Z5837,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7379 u16 16),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4704,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,Z5359,Z1427,Z1427⟩,⟨(R u113 Z2512 113),(R Z6722 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,Z7586,Z3373,Z3373⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4991 u29 29) u93 93),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 (R u36 Z1789 36) 43),Z5499,(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R u113 Z2718 113),(R Z7003 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3710,(R Z7791 u30 30),Z3710,Z3710⟩⟩,⟨⟨Z999,(R Z5089 u78 78),Z999,Z999⟩,⟨Z2021,Z5691,Z2021,Z2021⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R (R Z4077 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4158 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1093 u93 93),(R Z5131 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u36 Z2066 36),(R (R Z5735 u29 29) u93 93),(R u36 Z2066 36),(R u36 Z2066 36)⟩,⟨(R u42 Z2958 42),(R (R Z7298 u16 16) u30 30),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z267,(R (R Z4526 u29 29) u93 93),Z267,Z267⟩,⟨(R Z1330 u30 30),Z5246,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2327 109),(R Z5994 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3179 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z512,(R Z4917 u78 78),Z512,Z512⟩,⟨Z1579,Z5395,Z1579,Z1579⟩,⟨(R u113 Z2552 113),(R Z6809 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3464,(R Z7693 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u72 Z811 72),Z5019,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1890,(R (R Z5606 u29 29) u93 93),Z1890,Z1890⟩,⟨Z2774,(R Z7086 u30 30),Z2774,Z2774⟩,⟨Z3763,Z7827,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4216,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1136 88),(R Z5153 u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R u42 (R Z2177 u41 41) 42) u44 44),Z5765,(R (R u42 (R Z2177 u41 41) 42) u44 44),(R (R u42 (R Z2177 u41 41) 42) u44 44)⟩,⟨(R Z2996 u106 106),(R Z7330 u16 16),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4551 u29 29) u93 93),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1359 u92 92),Z5272,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6230 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3210 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4939,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1623 u87 87),Z5435,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2616 113),(R Z6907 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,(R (R Z7738 u30 30) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z894,Z5052,Z894,Z894⟩,⟨Z1962,Z5637,Z1962,Z1962⟩,⟨Z2795,(R Z7177 u16 16),Z2795,Z2795⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4356,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5186 u78 78),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u107 Z2233 107),Z5788,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),(R (R Z7363 u16 16) u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4588,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1415,Z5312,Z1415,Z1415⟩,⟨(R Z2484 u128 128),(R Z6586 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3321,(R Z7535 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R Z615 u92 92),Z4963,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5460 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2675 u100 100),(R Z6950 u30 30),(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3672,(R Z7776 u30 30),Z3672,Z3672⟩⟩,⟨⟨Z970,(R Z5072 u78 78),Z970,Z970⟩,⟨Z1990,(R (R Z5661 u29 29) u93 93),Z1990,Z1990⟩,⟨(R Z2836 u87 87),(R Z7218 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3879⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4469 u29 29) u93 93),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1301 u93 93),Z5210,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u45 Z2309 45),Z5849,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7385 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z459,Z4710,Z459,Z459⟩,⟨Z1431,(R (R Z5365 u29 29) u93 93),Z1431,Z1431⟩,⟨(R u113 Z2516 113),(R Z6764 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3412,(R Z7595 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R Z696 u30 30),Z4999,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1827 107),Z5505,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3716,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3716,Z3716⟩⟩,⟨⟨Z1009,(R Z5095 u78 78),Z1009,Z1009⟩,⟨Z2041,Z5707,Z2041,Z2041⟩,⟨(R u88 Z2870 88),(R Z7260 u30 30),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4176 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,(R Z5137 u78 78),Z1102,Z1102⟩,⟨Z2083,(R (R Z5744 u29 29) u93 93),Z2083,Z2083⟩,⟨(R u42 Z2963 42),(R Z7305 u16 16),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨Z272,(R (R Z4535 u29 29) u93 93),Z272,Z272⟩,⟨Z1340,Z5255,Z1340,Z1340⟩,⟨(R u45 Z2331 45),Z6058,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3183 u30 30),Z7442,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u43 Z522 43),Z4921,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u23 Z1589 23),Z5408,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2556 113),(R Z6851 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,(R Z7701 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u72 Z821 72),Z5032,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u109 Z1918 109),Z5612,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2778,(R Z7119 u30 30),Z2778,Z2778⟩,⟨Z3771,(R (R Z7836 u64 64) u128 128),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4272 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,(R Z5165 u78 78),Z1140,Z1140⟩,⟨(R u43 Z2219 43),Z5770,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u43 Z3005 43),(R Z7347 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u72 Z335 72),Z4561,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1371,Z5276,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6320,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3235 u64 64),Z7480,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z573,Z4944,Z573,Z573⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5441,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u36 Z2645 36),(R Z6921 u16 16),(R u36 Z2645 36),(R u36 Z2645 36)⟩,⟨Z3615,(R Z7745 u92 92),Z3615,Z3615⟩⟩,⟨⟨Z920,Z5056,Z920,Z920⟩,⟨Z1967,Z5647,Z1967,Z1967⟩,⟨Z2804,(R Z7183 u16 16),Z2804,Z2804⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4426 u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z5190 u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u107 Z2237 107),Z5821,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3052,(R (R Z7367 u16 16) u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z394 72),Z4636,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1419,Z5347,Z1419,Z1419⟩,⟨(R u49 Z2499 49),Z6616,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3325,(R (R Z7545 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u45 Z622 45),Z4981,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u42 (R u36 Z1745 36) 42),Z5481,(R u42 (R u36 Z1745 36) 42),(R u42 (R u36 Z1745 36) 42)⟩,⟨(R Z2679 u100 100),(R (R Z6970 u64 64) u128 128),(R Z2679 u100 100),(R Z2679 u100 100)⟩,⟨Z3680,(R Z7782 u30 30),Z3680,Z3680⟩⟩,⟨⟨(R Z985 u87 87),(R Z5078 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1994,Z5667,Z1994,Z1994⟩,⟨Z2841,Z7244,Z2841,Z2841⟩,Z3883⟩⟩,⟨⟨⟨Z194,Z4476,Z194,Z194⟩,⟨(R Z1306 u93 93),Z5218,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 Z2313 109),Z5864,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,(R Z7390 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u42 Z472 42),Z4730,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1556,(R (R Z5370 u29 29) u93 93),Z1556,Z1556⟩,⟨(R u113 Z2521 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,(R Z7599 u30 30),Z3434,Z3434⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5004 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u36 Z1841 36),Z5590,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2748,(R (R Z7021 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3722,(R (R Z7802 u64 64) u128 128),Z3722,Z3722⟩⟩,⟨⟨(R u88 Z1022 88),(R Z5115 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2047,(R (R Z5713 u29 29) u93 93),Z2047,Z2047⟩,⟨(R u88 Z2879 88),Z7270,(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4126 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1034 88),(R Z5123 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2052,(R (R Z5727 u29 29) u93 93),Z2052,Z2052⟩,⟨(R u113 Z2928 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4508,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,Z5237,Z1315,Z1315⟩,⟨(R u109 Z2320 109),Z5871,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3119 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z488,(R Z4908 u78 78),Z488,Z488⟩,⟨(R (R Z1568 u78 78) u93 93),Z5377,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2529 49),(R Z6777 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z773,(R (R Z5010 u29 29) u93 93),Z773,Z773⟩,⟨(R u36 Z1853 36),Z5597,(R u36 Z1853 36),(R u36 Z1853 36)⟩,⟨Z2759,Z7031,Z2759,Z2759⟩,⟨Z3741,(R (R Z7817 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4188 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u72 Z2091 72),(R (R Z5749 u29 29) u93 93),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2979,(R Z7314 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z292,(R (R Z4540 u29 29) u93 93),Z292,Z292⟩,⟨Z1351,(R (R Z5263 u29 29) u93 93),Z1351,Z1351⟩,⟨(R u45 (R u42 Z2336 42) 45),Z6074,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3203,(R Z7453 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R u107 Z545 107),Z4927,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1605,Z5413,Z1605,Z1605⟩,⟨(R u113 Z2602 113),Z6863,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,(R (R Z7711 u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5039,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1939,Z5628,Z1939,Z1939⟩,⟨Z2783,(R Z7137 u30 30),Z2783,Z2783⟩,⟨Z3817,(R (R Z7842 u64 64) u128 128),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4306,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1162 23),(R Z5171 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u44 44),Z5781,(R (R u43 (R Z2225 u41 41) 43) u44 44),(R (R u43 (R Z2225 u41 41) 43) u44 44)⟩,⟨(R u43 Z3018 43),(R (R Z7356 u16 16) u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u72 Z381 72),Z4574,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1407 u92 92),Z5296,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6506,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3258 u128 128),(R Z7492 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4950,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u88 Z1653 88),Z5451,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨Z2659,(R Z6928 u16 16),Z2659,Z2659⟩,⟨Z3620,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z931,(R (R (R Z5062 u29 29) u78 78) u93 93),Z931,Z931⟩,⟨Z1979,Z5652,Z1979,Z1979⟩,⟨Z2818,Z7191,Z2818,Z2818⟩,Z3866⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4452,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1254,(R (R Z5197 u29 29) u93 93),Z1254,Z1254⟩,⟨(R u107 Z2274 107),Z5834,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7374 u16 16),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4666,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1424,(R (R Z5352 u29 29) u93 93),Z1424,Z1424⟩,⟨(R u113 Z2509 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,(R Z7578 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u109 Z657 109),Z4988,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1781 u100 100) u106 106),Z5489,(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,⟨(R u113 Z2708 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3688,(R Z7788 u30 30),Z3688,Z3688⟩⟩,⟨⟨Z993,(R Z5085 u78 78),Z993,Z993⟩,⟨Z2017,Z5684,Z2017,Z2017⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7252 u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (R Z5127 u29 29) u78 78) u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u36 Z2060 36),(R (R Z5731 u29 29) u93 93),(R u36 Z2060 36),(R u36 Z2060 36)⟩,⟨Z2946,(R Z7294 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4516 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,Z5243,Z1322,Z1322⟩,⟨(R u109 Z2324 109),Z5962,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),Z7412,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4913 u78 78),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1572,Z5392,Z1572,Z1572⟩,⟨(R u113 Z2549 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R (R Z7626 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u72 Z808 72),Z5016,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R u36 Z1861 36) u44 44),(R (R Z5603 u29 29) u93 93),(R (R u36 Z1861 36) u44 44),(R (R u36 Z1861 36) u44 44)⟩,⟨Z2769,(R (R Z7036 u64 64) u128 128),Z2769,Z2769⟩,⟨Z3760,Z7821,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4210 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1133 88),(R Z5149 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5761,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2990,(R Z7325 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z315,(R (R Z4548 u29 29) u93 93),Z315,Z315⟩,⟨(R Z1355 u92 92),(R (R Z5267 u29 29) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2357 109),(R Z6198 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3207 u128 128),(R Z7457 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4933,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5417,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2612 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3569,(R (R Z7733 u30 30) u92 92),Z3569,Z3569⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5049,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1955,Z5633,Z1955,Z1955⟩,⟨Z2787,(R (R Z7169 u64 64) u128 128),Z2787,Z2787⟩,⟨Z3828,(R (R Z7850 u64 64) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4328 u29 29) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1168 23),(R Z5177 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2229 107),Z5785,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),(R (R Z7360 u16 16) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u72 Z386 72),Z4582,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1411 u92 92),Z5309,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2479,(R Z6550 u92 92),Z2479,Z2479⟩,⟨Z3263,(R Z7526 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z612 u92 92),Z4958,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5456 u29 29) u93 93),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2667,(R Z6937 u30 30),Z2667,Z2667⟩,⟨Z3656,(R Z7772 u30 30),Z3656,Z3656⟩⟩,⟨⟨Z936,(R Z5069 u78 78),Z936,Z936⟩,⟨Z1986,(R (R Z5658 u29 29) u93 93),Z1986,Z1986⟩,⟨Z2830,(R (R Z7201 u64 64) u128 128),Z2830,Z2830⟩,Z3875⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4464,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1279 u29 29),Z5206,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u45 Z2299 45),Z5843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3092,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z440 65),Z4705,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1428,Z5360,Z1428,Z1428⟩,⟨(R u113 Z2513 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,(R (R Z7587 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R Z693 u16 16),Z4992,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 (R u36 Z1792 36) 43),Z5500,(R u43 (R u36 Z1792 36) 43),(R u43 (R u36 Z1792 36) 43)⟩,⟨(R u113 Z2719 113),(R Z7004 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3712,(R Z7792 u30 30),Z3712,Z3712⟩⟩,⟨⟨Z1003,(R Z5090 u78 78),Z1003,Z1003⟩,⟨Z2022,Z5700,Z2022,Z2022⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7257 u30 30),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R (R Z4078 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4160 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5134 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2077,(R (R Z5736 u29 29) u93 93),Z2077,Z2077⟩,⟨Z2959,(R Z7299 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4528 u29 29) u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1333 u30 30),(R (R Z5247 u29 29) u93 93),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2328 109),Z6002,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7434 u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4918 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u23 Z1580 23),Z5396,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2553 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,(R Z7695 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u72 Z812 72),Z5020,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u45 Z1892 45),(R (R Z5607 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2775,Z7087,Z2775,Z2775⟩,⟨Z3764,(R (R Z7829 u64 64) u128 128),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4222,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1137 88),(R Z5154 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R u42 (R Z2178 u41 41) 42) u44 44),Z5766,(R (R u42 (R Z2178 u41 41) 42) u44 44),(R (R u42 (R Z2178 u41 41) 42) u44 44)⟩,⟨(R Z2997 u106 106),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4552 u29 29) u93 93),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1360,Z5273,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6258 u16 16) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,Z7464,Z3211,Z3211⟩⟩,⟨⟨Z559,Z4940,Z559,Z559⟩,⟨(R (R Z1624 u87 87) u93 93),Z5438,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2617 113),Z6915,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3581,(R (R Z7739 u30 30) u92 92),Z3581,Z3581⟩⟩,⟨⟨Z904,Z5053,Z904,Z904⟩,⟨Z1964,Z5643,Z1964,Z1964⟩,⟨(R u23 Z2796 23),(R (R Z7178 u16 16) u92 92),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4358,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1240 88),(R Z5187 u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u107 Z2234 107),Z5818,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),(R (R Z7364 u16 16) u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u72 Z390 72),Z4629,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1416,(R (R Z5316 u29 29) u93 93),Z1416,Z1416⟩,⟨(R Z2485 u128 128),(R Z6594 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3322,(R Z7536 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R Z616 u92 92),Z4965,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5461 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2676,Z6960,Z2676,Z2676⟩,⟨Z3674,(R Z7777 u30 30),Z3674,Z3674⟩⟩,⟨⟨Z971,(R Z5075 u78 78),Z971,Z971⟩,⟨Z1991,(R (R Z5662 u29 29) u93 93),Z1991,Z1991⟩,⟨(R Z2837 u87 87),Z7225,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3880⟩⟩,⟨⟨⟨Z181,(R (R Z4470 u29 29) u93 93),Z181,Z181⟩,⟨(R Z1302 u93 93),(R (R Z5211 u29 29) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 Z2310 45),Z5850,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3102 u92 92),(R Z7386 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z460,Z4716,Z460,Z460⟩,⟨Z1432,(R (R Z5366 u29 29) u93 93),Z1432,Z1432⟩,⟨(R u113 Z2517 113),(R Z6765 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3417,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5000,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),Z5507,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2731,Z7009,Z2731,Z2731⟩,⟨Z3718,Z7797,Z3718,Z3718⟩⟩,⟨⟨(R Z1014 u24 24),(R Z5098 u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2043,(R (R Z5709 u29 29) u93 93),Z2043,Z2043⟩,⟨Z2872,(R Z7261 u30 30),Z2872,Z2872⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4180 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1105,Z1105⟩,⟨(R u72 Z2084 72),(R (R Z5745 u29 29) u93 93),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u42 Z2965 42),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4536 u29 29) u93 93),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1341,Z5256,Z1341,Z1341⟩,⟨(R u45 Z2332 45),(R Z6062 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7443 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4922,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u23 Z1590 23),Z5409,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2557 113),(R Z6852 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R Z7702 u30 30),Z3495,Z3495⟩⟩,⟨⟨Z822,Z5033,Z822,Z822⟩,⟨(R u109 Z1924 109),Z5613,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,Z7120,Z2779,Z2779⟩,⟨Z3773,Z7837,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4284,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,(R Z5167 u78 78),Z1146,Z1146⟩,⟨(R u43 Z2221 43),Z5771,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3007 43),(R Z7348 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z341,Z4563,Z341,Z341⟩,⟨Z1383,Z5288,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6366 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3236 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z579,Z4945,Z579,Z579⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5442,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2646,(R (R Z6922 u16 16) u92 92),Z2646,Z2646⟩,⟨Z3616,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3616,Z3616⟩⟩,⟨⟨Z923,(R Z5057 u78 78),Z923,Z923⟩,⟨Z1968,Z5648,Z1968,Z1968⟩,⟨(R u23 Z2805 23),(R Z7184 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4427 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1245 88),(R Z5191 u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u107 Z2238 107),Z5828,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3054,(R (R Z7368 u16 16) u30 30),Z3054,Z3054⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4642,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1420,Z5348,Z1420,Z1420⟩,⟨(R u49 Z2505 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,Z7558,Z3328,Z3328⟩⟩,⟨⟨(R u45 Z625 45),Z4983,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u42 (R u36 Z1746 36) 42),Z5483,(R u42 (R u36 Z1746 36) 42),(R u42 (R u36 Z1746 36) 42)⟩,⟨(R Z2680 u100 100),(R Z6983 u30 30),(R Z2680 u100 100),(R Z2680 u100 100)⟩,⟨Z3682,(R Z7783 u30 30),Z3682,Z3682⟩⟩,⟨⟨(R Z988 u87 87),(R Z5080 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1995,Z5668,Z1995,Z1995⟩,⟨Z2843,Z7246,Z2843,Z2843⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4484,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5219,Z1307,Z1307⟩,⟨(R u109 Z2314 109),Z5865,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u42 Z475 42),Z4732,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1558,(R (R Z5371 u29 29) u93 93),Z1558,Z1558⟩,⟨(R u49 Z2523 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3437,(R Z7600 u30 30),Z3437,Z3437⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5005 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u36 Z1843 36),Z5591,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2749,Z7023,Z2749,Z2749⟩,⟨Z3724,Z7803,Z3724,Z3724⟩⟩,⟨⟨Z1025,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1025,Z1025⟩,⟨Z2048,(R (R Z5714 u29 29) u93 93),Z2048,Z2048⟩,⟨(R u88 Z2882 88),Z7272,(R u88 Z2882 88),(R u88 Z2882 88)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4128 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1039 u92 92),(R Z5124 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u36 Z2054 36),(R (R Z5728 u29 29) u93 93),(R u36 Z2054 36),(R u36 Z2054 36)⟩,⟨(R u113 Z2934 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4513 u29 29) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,Z5239,Z1316,Z1316⟩,⟨(R u109 Z2321 109),Z5872,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3134 109),(R Z7402 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z499,(R Z4909 u78 78),Z499,Z499⟩,⟨(R (R Z1569 u78 78) u93 93),Z5378,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,Z7608,Z3455,Z3455⟩⟩,⟨⟨Z774,(R (R Z5011 u29 29) u93 93),Z774,Z774⟩,⟨(R u36 Z1856 36),(R (R Z5598 u29 29) u93 93),(R u36 Z1856 36),(R u36 Z1856 36)⟩,⟨Z2762,Z7032,Z2762,Z2762⟩,⟨Z3756,Z7818,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4190,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1125 88),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u72 Z2095 72),(R (R Z5750 u29 29) u93 93),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2983,(R Z7315 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4542 u29 29) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1352,(R (R Z5264 u29 29) u93 93),Z1352,Z1352⟩,⟨(R u45 Z2337 45),Z6094,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3204,(R Z7454 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u107 Z547 107),Z4929,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1608,Z5414,Z1608,Z1608⟩,⟨(R u113 Z2603 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,Z7728,Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5040,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,Z5629,Z1943,Z1943⟩,⟨Z2784,(R Z7142 u30 30),Z2784,Z2784⟩,⟨Z3823,(R (R Z7845 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4308,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1163 23),(R Z5174 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2226 107),Z5782,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),(R (R Z7357 u16 16) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4575,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1408 u92 92),Z5306,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6514,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3260 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4953,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1654,Z5452,Z1654,Z1654⟩,⟨Z2661,(R Z6930 u16 16),Z2661,Z2661⟩,⟨Z3652,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3652,Z3652⟩⟩,⟨⟨Z932,(R Z5063 u78 78),Z932,Z932⟩,⟨Z1981,(R (R Z5653 u29 29) u93 93),Z1981,Z1981⟩,⟨Z2819,(R Z7192 u92 92),Z2819,Z2819⟩,Z3868⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4456,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1275 u29 29),Z5198,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2275 107),Z5835,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3076 u44 44),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u72 Z401 72),Z4696,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1425,Z5353,Z1425,Z1425⟩,⟨(R u113 Z2510 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,(R Z7579 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u109 Z659 109),Z4989,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1782 u106 106),Z5490,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2712 113),(R Z7001 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3707,(R Z7789 u30 30),Z3707,Z3707⟩⟩,⟨⟨Z997,(R Z5086 u78 78),Z997,Z997⟩,⟨Z2018,Z5685,Z2018,Z2018⟩,⟨(R Z2863 u24 24),(R Z7253 u92 92),(R Z2863 u24 24),(R Z2863 u24 24)⟩,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4150 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5128 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u36 Z2061 36),(R (R Z5733 u29 29) u93 93),(R u36 Z2061 36),(R u36 Z2061 36)⟩,⟨(R u42 Z2949 42),(R Z7296 u16 16),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨Z244,(R (R Z4522 u29 29) u93 93),Z244,Z244⟩,⟨Z1323,Z5244,Z1323,Z1323⟩,⟨(R u109 Z2325 109),Z5986,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),(R Z7414 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4914 u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u23 Z1577 23),Z5393,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2550 113),Z6803,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R (R Z7629 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z809,Z5017,Z809,Z809⟩,⟨(R (R u36 Z1862 36) u44 44),(R (R Z5604 u29 29) u93 93),(R (R u36 Z1862 36) u44 44),(R (R u36 Z1862 36) u44 44)⟩,⟨Z2770,(R Z7073 u30 30),Z2770,Z2770⟩,⟨Z3761,(R (R Z7822 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4211 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1134 88),(R Z5150 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u42 Z2175 42),Z5763,(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨(R Z2993 u106 106),(R Z7327 u16 16),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4549 u29 29) u93 93),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1356 u92 92),Z5269,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2358 109),Z6206,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3208 u128 128),(R Z7458 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4935,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1621 u93 93),Z5431,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2613 113),(R Z6901 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3570,(R (R Z7736 u30 30) u92 92),Z3570,Z3570⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5050,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,Z5635,Z1956,Z1956⟩,⟨Z2790,(R Z7173 u16 16),Z2790,Z2790⟩,⟨Z3829,(R (R Z7851 u64 64) u128 128),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4350,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5183 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u107 Z2230 107),Z5786,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z4584,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1412,Z5310,Z1412,Z1412⟩,⟨(R Z2482 u128 128),(R Z6574 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3317,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z613,Z4959,Z613,Z613⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5457 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2669,Z6938,Z2669,Z2669⟩,⟨Z3660,(R Z7773 u30 30),Z3660,Z3660⟩⟩,⟨⟨(R u23 Z941 23),(R Z5070 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1988,(R (R Z5659 u29 29) u93 93),Z1988,Z1988⟩,⟨Z2834,Z7216,Z2834,Z2834⟩,Z3876⟩⟩,⟨⟨⟨Z175,Z4466,Z175,Z175⟩,⟨Z1283,Z5207,Z1283,Z1283⟩,⟨(R u45 Z2300 45),Z5847,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3099 u128 128),(R Z7383 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4707,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1429,Z5361,Z1429,Z1429⟩,⟨(R u113 Z2514 113),(R Z6748 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3378,(R (R Z7588 u30 30) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4994,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),Z5502,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2720 113),(R Z7005 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3713,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3713,Z3713⟩⟩,⟨⟨Z1004,(R (R (R Z5091 u29 29) u78 78) u93 93),Z1004,Z1004⟩,⟨Z2028,Z5701,Z2028,Z2028⟩,⟨Z2867,(R Z7258 u30 30),Z2867,Z2867⟩,(R (R Z4079 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4172 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5135 u78 78),Z1095,Z1095⟩,⟨Z2078,(R (R Z5737 u29 29) u93 93),Z2078,Z2078⟩,⟨(R u42 Z2960 42),(R Z7302 u16 16),(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4533 u29 29) u93 93),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1338,Z5248,Z1338,Z1338⟩,⟨Z2329,Z6014,Z2329,Z2329⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7435 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4919 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u23 Z1581 23),Z5398,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2554 113),(R Z6849 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3467,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z813,Z5029,Z813,Z813⟩,⟨(R u45 Z1904 45),Z5609,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2776,(R Z7098 u30 30),Z2776,Z2776⟩,⟨Z3765,(R (R Z7831 u64 64) u128 128),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4226,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,(R Z5155 u78 78),Z1138,Z1138⟩,⟨(R (R u42 (R Z2179 u41 41) 42) u44 44),Z5767,(R (R u42 (R Z2179 u41 41) 42) u44 44),(R (R u42 (R Z2179 u41 41) 42) u44 44)⟩,⟨(R Z2998 u106 106),(R (R Z7344 u16 16) u30 30),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u72 Z331 72),Z4558,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1361,Z5274,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6306,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3232 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z565,(R (R Z4941 u29 29) u93 93),Z565,Z565⟩,⟨Z1625,Z5439,Z1625,Z1625⟩,⟨Z2626,(R (R Z6916 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3582,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3582,Z3582⟩⟩,⟨⟨Z906,Z5054,Z906,Z906⟩,⟨Z1965,Z5645,Z1965,Z1965⟩,⟨(R u23 Z2797 23),(R (R Z7179 u16 16) u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4360,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5188 u78 78),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u107 Z2235 107),Z5819,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),(R (R Z7365 u16 16) u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4631,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1417,Z5324,Z1417,Z1417⟩,⟨(R Z2486 u128 128),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3323,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R Z617 u92 92),Z4979,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1731,(R (R Z5462 u29 29) u93 93),Z1731,Z1731⟩,⟨(R Z2677 u100 100),(R Z6962 u30 30),(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3675,(R Z7778 u30 30),Z3675,Z3675⟩⟩,⟨⟨(R Z983 u87 87),(R Z5076 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1992,Z5664,Z1992,Z1992⟩,⟨(R Z2838 u87 87),(R Z7238 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3881⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z4471 u29 29) u93 93),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1304,Z5214,Z1304,Z1304⟩,⟨(R u45 Z2311 45),Z5852,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u42 Z466 42),Z4720,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1433,(R (R Z5368 u29 29) u93 93),Z1433,Z1433⟩,⟨(R u113 Z2518 113),(R Z6766 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3432,(R Z7597 u30 30),Z3432,Z3432⟩⟩,⟨⟨Z724,Z5001,Z724,Z724⟩,⟨(R Z1833 u100 100),(R (R Z5587 u29 29) u93 93),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨Z2734,Z7012,Z2734,Z2734⟩,⟨Z3719,Z7798,Z3719,Z3719⟩⟩,⟨⟨(R u88 Z1016 88),(R Z5099 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2044,(R (R Z5710 u29 29) u93 93),Z2044,Z2044⟩,⟨(R u88 Z2873 88),(R Z7263 u30 30),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4182 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R (R Z5140 u29 29) u78 78) u93 93),Z1114,Z1114⟩,⟨(R u72 Z2085 72),(R (R Z5746 u29 29) u93 93),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2968,(R (R Z7310 u16 16) u92 92),Z2968,Z2968⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4537 u29 29) u93 93),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1342,(R (R Z5258 u29 29) u93 93),Z1342,Z1342⟩,⟨(R u45 Z2333 45),(R Z6066 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3189,(R (R Z7444 u30 30) u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u43 Z530 43),Z4924,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1591,Z5410,Z1591,Z1591⟩,⟨(R u113 Z2558 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,(R Z7703 u30 30),Z3496,Z3496⟩⟩,⟨⟨(R u72 Z823 72),Z5034,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u109 Z1925 109),Z5614,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2780,(R (R Z7128 u30 30) u92 92),Z2780,Z2780⟩,⟨Z3793,Z7838,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4294,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1159 23),(R Z5168 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2222 43),Z5772,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3009 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z344,Z4570,Z344,Z344⟩,⟨Z1384,Z5289,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6374,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3237,(R (R Z7485 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4947,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5443 u29 29) u93 93),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u36 Z2647 36),(R (R Z6923 u16 16) u30 30),(R u36 Z2647 36),(R u36 Z2647 36)⟩,⟨Z3617,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3617,Z3617⟩⟩,⟨⟨Z924,(R Z5058 u78 78),Z924,Z924⟩,⟨Z1969,Z5649,Z1969,Z1969⟩,⟨(R u23 Z2807 23),(R Z7185 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3861⟩⟩,⟨⟨⟨Z139,(R (R Z4428 u29 29) u93 93),Z139,Z139⟩,⟨(R u88 (R u72 Z1246 72) 88),(R Z5192 u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u107 Z2239 107),Z5830,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3056,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4644,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1421,Z5349,Z1421,Z1421⟩,⟨(R u113 Z2506 113),Z6638,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R (R Z7560 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u45 Z627 45),Z4984,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1778 u100 100) u106 106),Z5484,(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,⟨(R u49 Z2682 49),Z6988,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3683,(R Z7784 u30 30),Z3683,Z3683⟩⟩,⟨⟨Z989,(R Z5081 u78 78),Z989,Z989⟩,⟨Z1996,Z5669,Z1996,Z1996⟩,⟨Z2846,(R (R Z7247 u64 64) u128 128),Z2846,Z2846⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4494,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1309,Z5221,Z1309,Z1309⟩,⟨(R u109 Z2315 109),Z5868,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3111 45),(R Z7392 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u42 Z477 42),(R Z4904 u78 78),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1560,(R (R Z5372 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u49 Z2524 49),(R Z6773 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,(R Z7601 u30 30),Z3439,Z3439⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5007 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u36 Z1847 36),Z5593,(R u36 Z1847 36),(R u36 Z1847 36)⟩,⟨Z2750,(R (R Z7026 u64 64) u128 128),Z2750,Z2750⟩,⟨Z3733,(R (R Z7807 u64 64) u128 128),Z3733,Z3733⟩⟩,⟨⟨(R u88 Z1027 88),(R Z5117 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2049,(R (R Z5715 u29 29) u93 93),Z2049,Z2049⟩,⟨(R u88 Z2885 88),(R (R Z7277 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4144 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1067 u29 29),(R Z5125 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u36 Z2055 36),(R (R Z5729 u29 29) u93 93),(R u36 Z2055 36),(R u36 Z2055 36)⟩,⟨(R u113 Z2937 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4514 u29 29) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,Z5240,Z1317,Z1317⟩,⟨(R u109 Z2322 109),Z5954,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3137 109),Z7408,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4910 u29 29) u78 78) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5379,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2531 49),(R Z6784 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,(R (R Z7611 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z775,Z5013,Z775,Z775⟩,⟨(R (R u36 Z1858 36) u44 44),(R (R Z5600 u29 29) u93 93),(R (R u36 Z1858 36) u44 44),(R (R u36 Z1858 36) u44 44)⟩,⟨Z2763,(R (R Z7033 u64 64) u128 128),Z2763,Z2763⟩,⟨Z3758,Z7819,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4194,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1131,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5751 u29 29) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2985,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z300,(R (R Z4544 u29 29) u93 93),Z300,Z300⟩,⟨Z1353,(R (R Z5265 u29 29) u93 93),Z1353,Z1353⟩,⟨(R u45 Z2338 45),Z6174,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3205 u128 128),(R Z7455 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4930,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1617,Z5415,Z1617,Z1617⟩,⟨(R u113 Z2604 113),Z6875,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3553,(R (R Z7729 u64 64) u128 128),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5041,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1949,Z5630,Z1949,Z1949⟩,⟨Z2785,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2785,Z2785⟩,⟨Z3826,(R (R Z7847 u64 64) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4324,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1164 23),(R Z5175 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2227 107),Z5783,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3031 107),(R (R Z7358 u16 16) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u72 Z384 72),Z4576,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1409 u92 92),Z5307,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6534 u30 30) u92 92),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3261 u128 128),(R Z7513 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z602,Z4954,Z602,Z602⟩,⟨(R u88 Z1659 88),Z5453,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨Z2663,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2663,Z2663⟩,⟨Z3653,(R Z7770 u30 30),Z3653,Z3653⟩⟩,⟨⟨Z933,(R Z5065 u78 78),Z933,Z933⟩,⟨Z1982,(R (R Z5655 u29 29) u93 93),Z1982,Z1982⟩,⟨Z2821,(R Z7193 u30 30),Z2821,Z2821⟩,Z3873⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4460,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1276 u29 29),Z5203,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u107 Z2278 107),Z5836,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7377 u16 16),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4700,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1426,Z5358,Z1426,Z1426⟩,⟨(R u113 Z2511 113),(R Z6715 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,Z7584,Z3372,Z3372⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4990,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1784,Z5491,Z1784,Z1784⟩,⟨(R u113 Z2714 113),(R Z7002 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3708,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3708,Z3708⟩⟩,⟨⟨Z998,(R Z5087 u78 78),Z998,Z998⟩,⟨Z2020,Z5688,Z2020,Z2020⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7255 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4152 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1091 u87 87),(R Z5130 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2063,(R (R Z5734 u29 29) u93 93),Z2063,Z2063⟩,⟨(R u42 Z2952 42),(R (R Z7297 u16 16) u92 92),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z247,(R (R Z4524 u29 29) u93 93),Z247,Z247⟩,⟨Z1327,Z5245,Z1327,Z1327⟩,⟨(R u109 Z2326 109),(R Z5990 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z7415,Z3158,Z3158⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4916 u78 78),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1578,Z5394,Z1578,Z1578⟩,⟨(R u113 Z2551 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,(R (R Z7631 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z810,Z5018,Z810,Z810⟩,⟨(R (R u36 Z1863 36) u44 44),(R (R Z5605 u29 29) u93 93),(R (R u36 Z1863 36) u44 44),(R (R u36 Z1863 36) u44 44)⟩,⟨Z2771,(R (R Z7081 u64 64) u128 128),Z2771,Z2771⟩,⟨Z3762,(R (R Z7826 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4212 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1135 88),(R Z5152 u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R u42 (R Z2176 u41 41) 42) u44 44),Z5764,(R (R u42 (R Z2176 u41 41) 42) u44 44),(R (R u42 (R Z2176 u41 41) 42) u44 44)⟩,⟨(R Z2995 u106 106),(R Z7328 u16 16),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4550 u29 29) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1357 u92 92),Z5270,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2363 109),Z6214,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,(R Z7459 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u107 Z557 107),Z4936,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5432 u29 29) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2614 113),Z6906,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,(R (R Z7737 u30 30) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5051,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1959,Z5636,Z1959,Z1959⟩,⟨Z2793,(R Z7175 u16 16),Z2793,Z2793⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4352,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1238 88),(R Z5185 u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u107 Z2232 107),Z5787,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),(R (R Z7362 u16 16) u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u72 Z388 72),Z4586,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1414,Z5311,Z1414,Z1414⟩,⟨Z2483,(R Z6582 u30 30),Z2483,Z2483⟩,⟨Z3319,(R Z7531 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R Z614 u92 92),Z4962,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5459 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2672,(R (R Z6945 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3671,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨Z960,(R Z5071 u78 78),Z960,Z960⟩,⟨Z1989,(R (R Z5660 u29 29) u93 93),Z1989,Z1989⟩,⟨(R Z2835 u87 87),(R Z7217 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3878⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4468,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1284,Z5209,Z1284,Z1284⟩,⟨(R u45 Z2301 45),Z5848,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7384 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z455,Z4708,Z455,Z455⟩,⟨Z1430,(R (R Z5363 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u113 Z2515 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3380,(R Z7592 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4997,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1802 43),Z5503,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2725 113),(R Z7007 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3715,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3715,Z3715⟩⟩,⟨⟨Z1005,(R Z5094 u78 78),Z1005,Z1005⟩,⟨Z2032,Z5705,Z2032,Z2032⟩,⟨Z2869,(R Z7259 u30 30),Z2869,Z2869⟩,(R (R Z4080 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4174 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,(R Z5136 u78 78),Z1101,Z1101⟩,⟨(R u72 Z2079 72),(R (R Z5743 u29 29) u93 93),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u42 Z2962 42),(R Z7303 u16 16),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4534 u29 29) u93 93),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1339,Z5250,Z1339,Z1339⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6034,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7440,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4920 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1582,Z5399,Z1582,Z1582⟩,⟨(R u113 Z2555 113),(R Z6850 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,(R Z7697 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R u72 Z820 72),Z5031,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u45 Z1905 45),Z5610,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2777,(R (R Z7106 u64 64) u128 128),Z2777,Z2777⟩,⟨Z3769,Z7833,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4270 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1139,(R Z5156 u78 78),Z1139,Z1139⟩,⟨(R u42 (R Z2180 u41 41) 42),Z5769,(R u42 (R Z2180 u41 41) 42),(R u42 (R Z2180 u41 41) 42)⟩,⟨Z2999,(R Z7345 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z333 72),Z4560,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1362,Z5275,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6310 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3234 u64 64),(R (R Z7478 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z568,Z4942,Z568,Z568⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5440,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨Z2628,(R Z6918 u16 16),Z2628,Z2628⟩,⟨Z3614,(R Z7741 u92 92),Z3614,Z3614⟩⟩,⟨⟨Z907,Z5055,Z907,Z907⟩,⟨Z1966,Z5646,Z1966,Z1966⟩,⟨Z2801,(R Z7182 u16 16),Z2801,Z2801⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4425 u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z5189 u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u107 Z2236 107),Z5820,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3047,(R (R Z7366 u16 16) u30 30),Z3047,Z3047⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4632,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1418,(R (R Z5341 u29 29) u93 93),Z1418,Z1418⟩,⟨(R u49 Z2496 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3324,Z7543,Z3324,Z3324⟩⟩,⟨⟨Z618,(R (R Z4980 u29 29) u93 93),Z618,Z618⟩,⟨(R u42 (R u36 Z1742 36) 42),(R (R Z5463 u29 29) u93 93),(R u42 (R u36 Z1742 36) 42),(R u42 (R u36 Z1742 36) 42)⟩,⟨(R Z2678 u100 100),Z6963,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3677,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5077 u29 29) u78 78) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1993,Z5665,Z1993,Z1993⟩,⟨Z2840,(R Z7239 u30 30),Z2840,Z2840⟩,Z3882⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4472 u29 29) u93 93),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1305 u93 93),Z5215,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 (R Z2312 u41 41) 45),Z5863,(R u45 (R Z2312 u41 41) 45),(R u45 (R Z2312 u41 41) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7389 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z471,Z4724,Z471,Z471⟩,⟨Z1437,(R (R Z5369 u29 29) u93 93),Z1437,Z1437⟩,⟨(R u113 Z2519 113),(R Z6768 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3433,(R Z7598 u30 30),Z3433,Z3433⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5002 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u36 Z1840 36),Z5588,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2736,Z7018,Z2736,Z2736⟩,⟨Z3721,Z7799,Z3721,Z3721⟩⟩,⟨⟨(R u88 Z1021 88),(R Z5101 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2046,(R (R Z5712 u29 29) u93 93),Z2046,Z2046⟩,⟨(R u88 Z2876 88),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4184 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1122 88),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2089,(R (R Z5747 u29 29) u93 93),Z2089,Z2089⟩,⟨Z2973,(R (R Z7311 u16 16) u30 30),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4538 u29 29) u93 93),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1343,(R (R Z5260 u29 29) u93 93),Z1343,Z1343⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6070,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3191,(R Z7451 u92 92),Z3191,Z3191⟩⟩,⟨⟨(R u43 Z531 43),Z4925,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u23 Z1592 23),Z5411,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2579 49),Z6856,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z826 u78 78),Z5035,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u109 Z1930 109),Z5615,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2781,(R Z7129 u92 92),Z2781,Z2781⟩,⟨Z3813,(R (R Z7839 u64 64) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4298,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1160 23),(R Z5169 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2223 43),Z5773,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3011 43),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z352 u87 87),Z4572,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1385,Z5290,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3248,(R (R Z7487 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4948,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5446,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u36 Z2648 36),(R Z6926 u16 16),(R u36 Z2648 36),(R u36 Z2648 36)⟩,⟨Z3618,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3618,Z3618⟩⟩,⟨⟨Z927,(R Z5060 u78 78),Z927,Z927⟩,⟨Z1975,Z5650,Z1975,Z1975⟩,⟨Z2815,(R Z7186 u16 16),Z2815,Z2815⟩,Z3863⟩⟩,⟨⟨⟨Z141,Z4432,Z141,Z141⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5195,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u107 Z2240 107),Z5832,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3067,(R Z7372 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u72 Z397 72),Z4648,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1422,Z5350,Z1422,Z1422⟩,⟨(R u113 Z2507 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R (R Z7563 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u45 Z631 45),Z4986,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1779 u100 100) u106 106),Z5485,(R (R Z1779 u100 100) u106 106),(R (R Z1779 u100 100) u106 106)⟩,⟨(R u49 Z2688 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3684,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨Z991,(R Z5083 u78 78),Z991,Z991⟩,⟨Z2006,Z5670,Z2006,Z2006⟩,⟨Z2852,(R (R Z7248 u30 30) u92 92),Z2852,Z2852⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4496,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1310,Z5235,Z1310,Z1310⟩,⟨(R u109 Z2316 109),Z5869,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3113 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4905 u78 78),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1563,Z5374,Z1563,Z1563⟩,⟨(R u49 Z2526 49),(R Z6774 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,(R Z7602 u30 30),Z3451,Z3451⟩⟩,⟨⟨Z750,(R (R Z5008 u29 29) u93 93),Z750,Z750⟩,⟨(R u36 Z1849 36),Z5595,(R u36 Z1849 36),(R u36 Z1849 36)⟩,⟨Z2754,Z7027,Z2754,Z2754⟩,⟨Z3735,(R (R Z7811 u64 64) u128 128),Z3735,Z3735⟩⟩,⟨⟨(R u88 Z1028 88),(R Z5119 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u36 Z2050 36),(R (R Z5716 u29 29) u93 93),(R u36 Z2050 36),(R u36 Z2050 36)⟩,⟨(R Z2887 u128 128),Z7279,(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37408 ok37408)
