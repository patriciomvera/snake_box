import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s24601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861717008) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 7084324430306089467934) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 97865662087176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 8707628904894762926116) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122371432581) (lf 878307491996762156) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 954855485617045544) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 114358605185036) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445818464107209818288) (lf 101166478753834) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 26939175854089) (lf 5829855753602429288464) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053122240674) (lf 8265006136212335362102) (lf 133053122240674) (lf 133053122240674)) (node (lf 1777863) (lf 97866467393556) (lf 1777863) (lf 1777863)) (node (lf 3252619) (lf 114361557975100) (lf 3252619) (lf 3252619))) (node (node (lf 119307280490633) (lf 8855391997673941401616) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 140752454795278) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 114361021104176) (lf 1925351) (lf 1925351)) (lf 3408201))) (node (node (node (lf 1335443) (lf 89620398587928) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 8264961087021922041886) (lf 97318121808009) (lf 97318121808009)) (node (lf 119311039013061) (lf 8707601867903835865096) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 936849888569327652) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 113262784528430) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 7822239236948668891180) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192777) (lf 8707628891700623392780) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023667) (lf 8707800044979138199594) (lf 2023667) (lf 2023667))) (node (node (lf 114910844559503) (lf 8264852992934283558928) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437260579116744491030) (lf 8855337980866691924032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510288921) (lf 801722101559345172) (lf 6510288921) (lf 6510288921)) (node (lf 3457297) (lf 1071971067906097212) (lf 3457297) (lf 3457297))) (node (node (lf 10403094669) (lf 8264898033328603856920) (lf 10403094669) (lf 10403094669)) (node (lf 4228309023) (lf 14161674320) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 13154844740) (lf 16443580645) (lf 16443580645)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 819744752982736926) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498123) (lf 8855446048566051340318) (lf 129204227498123) (lf 129204227498123)) (node (lf 7181279307) (lf 7674638242969750470664) (lf 7181279307) (lf 7181279307)) (node (lf 62129856946257) (lf 1153035864822644772) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731940491) (lf 1080971125167358006) (lf 9731940491) (lf 9731940491)) (node (lf 35737416605737) (lf 7822347323339725979692) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322158224) (lf 1153052355886694412) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 15638143161) (lf 1044931877553012784) (lf 15638143161) (lf 15638143161))) (node (node (lf 5704458261) (lf 7822194185559232315408) (lf 5704458261) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 8265069196502723313736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 97867541135396) (lf 1827019) (lf 1827019)) (node (lf 3309861) (lf 8781695128555888640080) (lf 3309861) (lf 3309861))) (node (node (lf 999903581552427150) (lf 1008889885857529880) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 175926223011888) (lf 1004407181648838694) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638257831) (lf 127556100358206) (lf 15638257831) (lf 15638257831)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 774711505823563816) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 7084369471799921393704) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920481182758551622) (lf 7674728314962298044424) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192074449) (lf 936839987327369254) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113809185431691) (lf 1008916280780783688) (lf 113809185431691) (lf 113809185431691)) (node (lf 106114751766673) (lf 1080969471201902638) (lf 106114751766673) (lf 106114751766673)) (node (lf 134704738771093) (lf 765690006005432334) (lf 134704738771093) (lf 134704738771093)) (node (lf 17181868268) (lf 101167015624754) (lf 17181868268) (lf 17181868268))) (node (node (lf 12282159251) (lf 7600923328666862616592) (lf 12282159251) (lf 12282159251)) (node (lf 4228358195) (lf 1004399483054063624) (lf 4228358195) (lf 4228358195)) (node (lf 1843297) (lf 134151559610406) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 8412490009117514285188) (lf 1080947480969445400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 122609505796156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145161) (lf 134156257230956) (lf 16175145161) (lf 16175145161)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 878307490117713936) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 8264916051025648255006) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 107761266884616) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 7010555471708161441828) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 92919001391241) (lf 927848737165393964) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577741) (lf 8855364989270316662824) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 6272631652368769122316) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880243) (lf 936842186350624810) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 7084234350616960499728) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094058517) (lf 8855337975369133785142) (lf 4094058517) (lf 4094058517)) (node (lf 1728663) (lf 127553281785876) (lf 1728663) (lf 1728663)) (node (lf 3547567) (lf 1071971072872398928) (lf 3547567) (lf 3547567))) (node (node (lf 972861642219094152) (lf 6715326495137909162008) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592311) (lf 14161313828) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 134152230699056) (lf 1925315) (lf 1925315)) (lf 3375437))) (node (node (node (lf 872488965) (lf 900827138058944536) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 7600923336363444011038) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 747672308961034248) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449731119) (lf 855774093315112996) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 123158389325870) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810447) (lf 864785691555921964) (lf 61026049810447) (lf 61026049810447)) (node (lf 101553901283135817486237712) (lf 1153018271025725452) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 8781713122063677227050) (lf 16577781943) (lf 16577781943))) (node (node (lf 114910844559497) (lf 6715371526736136437776) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015777091763) (lf 1080969471202000960) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777877) (lf 101165002358804) (lf 1777877) (lf 1777877)) (node (lf 3424537) (lf 140753058463804) (lf 3424537) (lf 3424537))) (node (node (lf 1261708) (lf 7379472332187444281368) (lf 1261708) (lf 1261708)) (node (lf 12886466742) (lf 950356289404665892) (lf 12886466742) (lf 12886466742)) (node (lf 15906676933) (lf 15973417070) (lf 15906676933) (lf 15906676933)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 900809546275553310) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 7379472340983537303592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246155) (lf 1044936277747367944) (lf 15772246155) (lf 15772246155)) (node (lf 62129856716849) (lf 8781713118765142343716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95117487743109) (lf 107215269232704) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446957) (lf 864791188308672558) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898621072) (lf 96766553096206) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1108019664322756792) (lf 7231979457584931782704) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14295441557) (lf 864770297587679248) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 954876376337989708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 114360215797796) (lf 2056403) (lf 2056403)) (node (lf 3227943) (lf 1153051262549065832) (lf 3227943) (lf 3227943))) (node (node (lf 352291) (lf 8264961083723387158552) (lf 352291) (lf 352291)) (node (lf 141300197695665) (lf 116010826203184) (lf 141300197695665) (lf 141300197695665)) (node (lf 15503777959) (lf 17181425726) (lf 15503777959) (lf 15503777959)) (lf 3244397))) (node (node (node (lf 1122313) (lf 819747502097350696) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 8264961092519480180776) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920480632667160590) (lf 8707908112678497615880) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507191877809) (lf 7231979452087373643814) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113810124955787) (lf 116561319460940) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607913) (lf 1008916274136809518) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098997070630109332) (lf 882783596854083598) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 210014640652350) (lf 140749837844530) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6715326495144419672198) (lf 900799095412162576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3422904347) (lf 1044957718224109576) (lf 3422904347) (lf 3422904347)) (node (lf 193520556802128) (lf 12349423658) (lf 193520556802128) (lf 193520556802128)) (lf 3391803)) (node (node (lf 88859811084653856798556166) (lf 8855446045267516456984) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276696404162) (lf 1071979320820219984) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8855486620552901755048) (lf 6494001601647080685604) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 954870333050617872) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 86866519244830) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135164195684672269221896) (lf 17180983304) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175177963) (lf 1153018272636338212) (lf 16175177963) (lf 16175177963))) (node (node (lf 6198790635083801870468) (lf 1008913530458210348) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062946280693907596) (lf 94563100639276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412305) (lf 8707601870102859120652) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007283) (lf 1098971775351881770) (lf 2007283) (lf 2007283))) (node (node (lf 10035389090457605750796) (lf 8264825971336519286800) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7852154901) (lf 8855364996966898057270) (lf 7852154901) (lf 7852154901)) (node (lf 1630359) (lf 828752501322055700) (lf 1630359) (lf 1630359)) (node (lf 3326217) (lf 1071961172301299772) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850651272) (lf 7822131139562495524888) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309039) (lf 14161412144) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 104465550524466) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408207))) (node (node (node (lf 2483134469) (lf 1008895936929988632) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 7600959365160463040542) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 765686707470549000) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080995317913796814) (lf 1071946878650122276) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7453250302387237781643) (lf 878307492667850806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 8855301941074556616748) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353743) (lf 1044912086343712780) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577798329) (lf 101166881407024) (lf 16577798329) (lf 16577798329))) (node (node (lf 936845489248256136) (lf 7822176171160722800656) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015777091751) (lf 8265096213702441074752) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 855765297222090772) (lf 15101272217) (lf 15101272217)) (node (lf 3408159) (lf 140753863868476) (lf 3408159) (lf 3408159))) (node (node (lf 1288046537603203086) (lf 8264916047727113371672) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12819284126) (lf 116009483075620) (lf 12819284126) (lf 12819284126)) (node (lf 15369543845) (lf 13153894460) (lf 15369543845) (lf 15369543845)) (lf 3408225))) (node (node (node (lf 2617368583) (lf 927848736225869854) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350187) (lf 819747494782418984) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928551661581) (lf 1044909887320457224) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454063665) (lf 792724797909237798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 1008911880586788928) (lf 1171471) (lf 1171471)) (node (lf 62125695639569) (lf 954863182198259758) (lf 62125695639569) (lf 62125695639569)) (node (lf 1990867) (lf 114358739402766) (lf 1990867) (lf 1990867)) (node (lf 2056427) (lf 8781587024572645507120) (lf 2056427) (lf 2056427))) (node (node (lf 2080579607) (lf 1008885487811018768) (lf 2080579607) (lf 2080579607)) (node (lf 101717107875993) (lf 1080980466318344268) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056347) (lf 17181212708) (lf 2056347) (lf 2056347)) (lf 3309867)) (node (node (lf 1466531) (lf 7600923333064909127704) (lf 1466531) (lf 1466531)) (node (lf 140750441873584) (lf 950373882396278832) (lf 140750441873584) (lf 140750441873584)) (node (lf 13282160193960349040680) (lf 127557308317776) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 900827139132686376) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723173) (lf 7822284270745919422504) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967695) (lf 639588116927201292) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347153) (lf 7010555475006696325162) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 927820697673220230) (lf 954876383787122766) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080969475564863656) (lf 123151745384494) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 729111) (lf 1071934784022216718) (lf 729111) (lf 729111)) (node (lf 2105537) (lf 1098976173398392882) (lf 2105537) (lf 2105537))) (node (node (lf 1261056275853262868) (lf 8855337954478412857360) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1414164371210584090) (lf 122604942229516) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 140752589668568) (lf 127554758180906) (lf 140752589668568) (lf 140752589668568)) (lf 3440961)) (node (node (lf 1035927981128999074) (lf 7084306415907579953182) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1026937276495052932) (lf 630578718649188360) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960491) (lf 8560036937906308562980) (lf 7449960491) (lf 7449960491)) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 734173610880778264) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 7084369466302363254814) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 828752500516749320) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 9002812838871671652388) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7379454317793767399556) (lf 109962102112302) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189349391) (lf 7084369473998944649260) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388905489) (lf 6494019602851450667020) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007253) (lf 7674728333653995716650) (lf 2007253) (lf 2007253))) (node (node (lf 97316511015053) (lf 6715326490739862650896) (lf 97316511015053) (lf 97316511015053)) (node (lf 7852040213) (lf 900825483691229248) (lf 7852040213) (lf 7852040213)) (node (lf 6510288981) (lf 1153011674492731412) (lf 6510288981) (lf 6510288981)) (node (lf 3293453) (lf 1071964470836232252) (lf 3293453) (lf 3293453))) (node (node (lf 1269907) (lf 756688303369289752) (lf 1269907) (lf 1269907)) (node (lf 516143) (lf 1827000) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 134152364916786) (lf 7315693637) (lf 7315693637)) (lf 3375445))) (node (node (node (lf 10000343173) (lf 878294296917508126) (lf 10000343173) (lf 10000343173)) (node (lf 8560118009301034123400) (lf 1080950779504328734) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 8707628889501600137224) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957436235982) (lf 8560172045895129923620) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000834017446539126980612) (lf 954870335600754742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688745) (lf 8265042159511796252716) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085524113) (lf 1153025967607234572) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443580601) (lf 140749837828144) (lf 16443580601) (lf 16443580601))) (node (node (lf 12013707411) (lf 7084324422609508073488) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 954873077803089992) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 1153025968144105492) (lf 761931) (lf 761931)) (node (lf 3522847) (lf 8707800059272789360708) (lf 3522847) (lf 3522847))) (node (node (lf 10551816850382935736334) (lf 900803493190025240) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702576) (lf 1044957720103157796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 15972810812) (lf 7449927719) (lf 7449927719)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 1008893184392585246) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 927833887449923624) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 7231979435594699227144) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192107241) (lf 101166210318374) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43433863553039) (lf 927851485340483656) (lf 43433863553039) (lf 43433863553039)) (node (lf 91882494649641645491159056) (lf 105558217064494) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 102762974726248130400632900) (lf 738668408241160206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248985325) (lf 1153049059767681072) (lf 17248985325) (lf 17248985325))) (node (node (lf 10671562903) (lf 8264961079325340647440) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 950349690455752712) (lf 12953526441) (lf 12953526441)) (node (lf 6241820749) (lf 11140562982) (lf 6241820749) (lf 6241820749)) (lf 3211569)) (node (node (lf 95119098552453) (lf 7600959361861928157208) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 140751649767472) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 17181573200) (lf 16175145189) (lf 16175145189)) (lf 3482023))) (node (node (node (lf 110510650499207) (lf 94568939110444) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292645) (lf 7600959370658021179432) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297806) (lf 96766418878476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419117745) (lf 1153018273038991402) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1187857) (lf 1008922877850550356) (lf 1187857) (lf 1187857)) (node (lf 8855301943827363070096) (lf 1080980466318344238) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 581655) (lf 1153049057485979662) (lf 581655) (lf 581655)) (node (lf 17248952513) (lf 8781587025672157134898) (lf 17248952513) (lf 17248952513))) (node (node (lf 84122774184073) (lf 1080943082922934288) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 140751649472524) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 97868346441776) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 1384489) (lf 8264898036627138740254) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 1152999579059339272) (lf 15503794375) (lf 15503794375)) (node (lf 15906726059) (lf 765702100633337892) (lf 15906726059) (lf 15906726059)) (lf 734173610343907344))))) (node (node (node (node (node (lf 90117) (lf 107212047761424) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 7379472335485979164702) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 12349145096) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 1153014974101405732) (lf 15772246187) (lf 15772246187))) (node (node (lf 92918464454789) (lf 94568939356204) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125901) (lf 1008898681950797864) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 127552744914956) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464106941382832) (lf 855785095679164458) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 44531361898505) (lf 6346364587667236257808) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089971177395601554) (lf 8855301946572114755638) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023641) (lf 12349243412) (lf 2023641) (lf 2023641)) (node (lf 3293443) (lf 134152767569980) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007061) (lf 8855446040869469945872) (lf 119309428007061) (lf 119309428007061)) (node (lf 532543) (lf 950349691261059092) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 127555160834096) (lf 1990887) (lf 1990887)) (lf 3424585))) (node (node (node (lf 1597587) (lf 107212584632344) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 8855256897381701435422) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035269) (lf 1153011673687425032) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584211023) (lf 1044936279626416164) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 116559171977262) (lf 10403029131) (lf 10403029131)) (node (lf 61026184060943) (lf 8264961094718503436332) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750363153) (lf 1153014972490792972) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 8781587021274110623786) (lf 2023655) (lf 2023655))) (node (node (lf 97316510998665) (lf 8855148803294062952464) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437512784544503578662) (lf 927847081589702720) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973286937) (lf 7010564470111323176980) (lf 5973286937) (lf 5973286937)) (node (lf 3522833) (lf 140751447654460) (lf 3522833) (lf 3522833))) (node (node (lf 10335977612) (lf 774702701878804504) (lf 10335977612) (lf 10335977612)) (node (lf 4228243487) (lf 14966980688) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 13960151120) (lf 15638241477) (lf 15638241477)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 878301993499017246) (lf 13221601413) (lf 13221601413)) (node (lf 94569476931722) (lf 774711497971826728) (lf 94569476931722) (lf 94569476931722)) (node (lf 5167996939) (lf 8560081958509419560968) (lf 5167996939) (lf 5167996939)) (node (lf 62129856946225) (lf 8707908128071660404772) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95117487743115) (lf 900825489529700416) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055115281) (lf 8265069181109560524844) (lf 26941055115281) (lf 26941055115281)) (node (lf 1080978823360086160) (lf 90169483231246) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153056760913527000) (lf 1062946276330930224) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10268876947) (lf 8264916043329066860560) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 8855365006862502707272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 12349374500) (lf 2056415) (lf 2056415)) (node (lf 3326245) (lf 1153049061915164752) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140077751713934) (lf 1080947480969199640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691389105) (lf 1044957720237375526) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911047) (lf 129755123646526) (lf 16040911047) (lf 16040911047)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 878296496611885096) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350181) (lf 7379517376979811090472) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322785372643846045710) (lf 8707745983091911983112) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507192074417) (lf 1044926379994873894) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87420906365063) (lf 1080973874818842696) (lf 87420906365063) (lf 87420906365063)) (node (lf 132504104607917) (lf 109956263641134) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470204565) (lf 792711603769704462) (lf 134704470204565) (lf 134704470204565)) (node (lf 25636552814) (lf 855785096216035378) (lf 25636552814) (lf 25636552814))) (node (node (lf 10671546503) (lf 7822284257551779889168) (lf 10671546503) (lf 10671546503)) (node (lf 4228358187) (lf 122607895642120) (lf 4228358187) (lf 4228358187)) (node (lf 1585320401323098192) (lf 17181229094) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424567)) (node (node (lf 1026913085091496068) (lf 8265069170114444247064) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377215173) (lf 129757338239036) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175145129) (lf 17181802604) (lf 16175145129) (lf 16175145129)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 900827137522073616) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 8855211861385427648542) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 114358336749576) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749317144620) (lf 7674638258362913259556) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 110511187435657) (lf 954857689941966892) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 8265096200508301541416) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 6493992581253686394892) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 1044928579018129450) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398541) (lf 7379382255796850196496) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852236851) (lf 954863182198439990) (lf 7852236851) (lf 7852236851)) (node (lf 1827015) (lf 134150351650836) (lf 1827015) (lf 1827015)) (node (lf 3178761) (lf 140753059119208) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667668) (lf 7084261376612771282968) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738356146207) (lf 14966620196) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925283) (lf 17181311024) (lf 1925283) (lf 1925283)) (lf 3391821))) (node (node (node (lf 1409359877) (lf 89620398833688) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222793) (lf 7822284265248361283614) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107668971721) (lf 8560036922513145774088) (lf 128107668971721) (lf 128107668971721)) (node (lf 110620845065368920025317422) (lf 936838887815741476) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624270987) (lf 131952334995502) (lf 13624270987) (lf 13624270987)) (node (lf 61026049777679) (lf 7600923344060025405484) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085573321) (lf 801717703512834060) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577896633) (lf 1153051258388316202) (lf 16577896633) (lf 16577896633))) (node (node (lf 792713258540826760) (lf 7084306408210998558736) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101717107957927) (lf 7822347334334842257472) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368537) (lf 936849887495585812) (lf 14564368537) (lf 14564368537)) (node (lf 3490073) (lf 1071986461069115452) (lf 3490073) (lf 3490073))) (node (node (lf 10335977612) (lf 774702703892070424) (lf 10335977612) (lf 10335977612)) (node (lf 105565935550622) (lf 1004399484933111844) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676901) (lf 16376070260) (lf 15906676901) (lf 15906676901)) (lf 3473755))) (node (node (node (lf 7231862348606289805445) (lf 900827138461597726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128654337392778) (lf 7822194198753371848744) (lf 128654337392778) (lf 128654337392778)) (node (lf 1053955576127045770) (lf 140749837500424) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695761) (lf 1153055656032239652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11611021453) (lf 927848738507571264) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672337) (lf 900819985864507438) (lf 62125695672337) (lf 62125695672337)) (node (lf 696403) (lf 97866064740366) (lf 696403) (lf 696403)) (node (lf 1153056760108089528) (lf 7674728336952530599984) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14295408773) (lf 900799095143514128) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 1008919572671742028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 127554355527716) (lf 1728667) (lf 1728667)) (node (lf 3326247) (lf 1153052362060709992) (lf 3326247) (lf 3326247))) (node (node (lf 1351843) (lf 8855256894083166552088) (lf 1351843) (lf 1351843)) (node (lf 106115624272048) (lf 122607895969840) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870068535266164902) (lf 114362363281476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 878301994170105896) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477755949) (lf 8855256902879259574312) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967755) (lf 1153049057083326472) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419347177) (lf 1153049059096592422) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113810124955783) (lf 123156241842252) (lf 113810124955783) (lf 113810124955783)) (node (lf 132503030800529) (lf 1080973869248479278) (lf 132503030800529) (lf 132503030800529)) (node (lf 729171) (lf 936826793187835918) (lf 729171) (lf 729171)) (node (lf 210014640652350) (lf 855781789896507442) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1253401) (lf 7600959357463881646096) (lf 1253401) (lf 1253401)) (node (lf 1414164371881738282) (lf 140751649439752) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 193520556769360) (lf 11408998442) (lf 193520556769360) (lf 193520556769360)) (lf 3506491)) (node (node (lf 100616656707719) (lf 6346436652957855711262) (lf 100616656707719) (lf 100616656707719)) (node (lf 954873085387358340) (lf 140753059340392) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925227) (lf 828753601907441700) (lf 1925227) (lf 1925227)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 1008895936393117712) (lf 1138823) (lf 1138823)) (node (lf 101716705222823) (lf 954849988058660894) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135754527527676485877768) (lf 6125057697579801018376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057873069) (lf 828760198977306660) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7379382255801213173892) (lf 100066497314862) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062944631225090188) (lf 954857684640055340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434513) (lf 1153011673955860492) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662549) (lf 140748897353770) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605750792) (lf 8855121781696298680336) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4093943829) (lf 8265096208204882935862) (lf 4093943829) (lf 4093943829)) (node (lf 2023575) (lf 738671706776043540) (lf 2023575) (lf 2023575)) (node (lf 3178765) (lf 140750239547452) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 8264852997332330070040) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 14966718512) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 114361155321906) (lf 7315726437) (lf 7315726437)) (lf 3457359))) (node (node (node (lf 4630618117) (lf 1008913529116033048) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 8265042151815214858270) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 7231889363602151653384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957436268774) (lf 1098968476816998436) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1155085) (lf 900827140072210486) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 900814488574951468) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573265) (lf 1062926485121630220) (lf 123709085573265) (lf 123709085573265)) (node (lf 17248985321) (lf 855785096081817648) (lf 17248985321) (lf 17248985321))) (node (node (lf 936845489248239752) (lf 8264898028930557345808) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015777091735) (lf 8855392024062220468288) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777865) (lf 936830091722719252) (lf 1777865) (lf 1777865)) (node (lf 3440927) (lf 7674728344649111994430) (lf 3440927) (lf 3440927))) (node (node (lf 1288063580369010710) (lf 8855211858086892765208) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1581121) (lf 122606552842276) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 13959299132) (lf 1892455) (lf 1892455)) (lf 3440993))) (node (node (node (lf 4764852231) (lf 954870333990141982) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131661) (lf 864783491727212584) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 1062924286098374664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510795824) (lf 7674638259462424887334) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43431850270731) (lf 1008913531800387648) (lf 43431850270731) (lf 43431850270731)) (node (lf 62126769446929) (lf 1008906378532012078) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728659) (lf 130851414065166) (lf 1728659) (lf 1728659)) (node (lf 17249034485) (lf 9002947953457562779696) (lf 17249034485) (lf 17249034485))) (node (node (lf 3691192343) (lf 1080943082922688528) (lf 3691192343) (lf 3691192343)) (node (lf 12416639145) (lf 1080987063388209228) (lf 12416639145) (lf 12416639145)) (node (lf 1126021966727823514) (lf 96768163708966) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3326251)) (node (node (lf 1351717) (lf 7822284261949826400280) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1004417077924724784) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 129756331606096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375473))) (node (node (node (lf 79791760605864921497911300) (lf 107213658619944) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 8265006128515753967656) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813078204559) (lf 1152999579327774732) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347121) (lf 7231916403891613597738) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 927828394321764490) (lf 1008919579315667022) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1080961228892078224) (lf 1008919572671741998) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 974931) (lf 140747018305550) (lf 974931) (lf 974931)) (node (lf 17248952545) (lf 140749434224690) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330573011789929414664) (lf 927820693310636048) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 532541) (lf 950363984375562252) (lf 532541) (lf 532541)) (node (lf 140752589668560) (lf 129753781469226) (lf 140752589668560) (lf 140752589668560)) (lf 3473729)) (node (node (lf 1035920284480454790) (lf 756691603917439006) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 1152998479547695112) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1153012775078117412) (lf 16040960235) (lf 16040960235)) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 878288798956634136) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 7379517371482252951582) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 738665109706276872) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175177901) (lf 1153019372147982372) (lf 16175177901) (lf 16175177901))) (node (node (lf 1006739467) (lf 109964249595950) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060971) (lf 7379517379178834346028) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192781) (lf 6567806579146423091212) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443547861) (lf 8560172049193664806954) (lf 16443547861) (lf 16443547861))) (node (node (lf 114908697059469) (lf 7084261372214724771856) (lf 114908697059469) (lf 114908697059469)) (node (lf 1387172460931465236) (lf 7600959383852160712768) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 5973385289) (lf 792714902304587796) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 140750642249788) (lf 3293455) (lf 3293455))) (node (node (lf 1269899) (lf 6715371531134182948888) (lf 1269899) (lf 1269899)) (node (lf 516127) (lf 1728572) (lf 516127) (lf 516127)) (node (lf 7315693605) (lf 17181327410) (lf 7315693605) (lf 7315693605)) (lf 3391829))) (node (node (node (lf 11074084997) (lf 774708756708950046) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 8265069173412979130398) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 1153014972222357512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407344877774) (lf 8707745998485074772004) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9887797121270329483274) (lf 1008906383028650038) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 35737416622097) (lf 927836086473424940) (lf 35737416622097) (lf 35737416622097)) (node (lf 132505178546321) (lf 8707800028486463782924) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443449529) (lf 855780690384879664) (lf 16443449529) (lf 16443449529))) (node (node (lf 12013723795) (lf 7379472327789397770256) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 1008916274136842312) (lf 105015642841255) (lf 105015642841255)) (node (lf 761883) (lf 91270471270436) (lf 761883) (lf 761883)) (node (lf 3178789) (lf 1153035866970128452) (lf 3178789) (lf 3178789))) (node (node (lf 999886538786652302) (lf 83567984361496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 175926223028284) (lf 1062972118612672548) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040927463) (lf 16375513148) (lf 16040927463) (lf 16040927463)) (lf 3539297))) (node (node (node (lf 13355786375) (lf 1008913529518686238) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 954855485616799784) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 7674701293364533772296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419363565) (lf 855785095410728998) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 43433863667727) (lf 927851487487967304) (lf 43433863667727) (lf 43433863667727)) (node (lf 106114751766697) (lf 927847081589604398) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762089264516544363790356) (lf 8560027918612425900046) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17181917428) (lf 8781713125362212110384) (lf 17181917428) (lf 17181917428))) (node (node (lf 10268893319) (lf 8855256889685120040976) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 1004392885984198664) (lf 12953526425) (lf 12953526425)) (node (lf 1843423) (lf 104464745218086) (lf 1843423) (lf 1843423)) (lf 3244337)) (node (node (lf 125905692598437) (lf 8265042148516679974936) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 116010422599730) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 134155988795496) (lf 132506789388457) (lf 132506789388457)) (lf 3506545))) (node (node (node (lf 92919001325703) (lf 819749701120606252) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318390292621) (lf 7822320299542938452008) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125265038) (lf 12349177868) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 801734196187250730) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9346855575561) (lf 1080980471888609364) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 1080987063388209198) (lf 1466419) (lf 1466419)) (node (lf 974871) (lf 1153051256509267982) (lf 974871) (lf 974871)) (node (lf 17248821441) (lf 1153035865762168882) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094462613) (lf 8265069165716397735952) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 14966439950) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 12349472816) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 26940786663461) (lf 8855193846986918133790) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 90169080578056) (lf 13490512007) (lf 13490512007)) (node (lf 16846282987) (lf 7231889378995314442276) (lf 16846282987) (lf 16846282987)) (lf 878288798419763216))))) (node (node (node (node (node (lf 90119) (lf 878301992559493136) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 774706002426953758) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 9127297032) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 828759099465662500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499205) (lf 107213927055404) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390243469) (lf 1080956277062467624) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 129751768203276) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818463007429755056) (lf 140749837778986) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 44533509398543) (lf 684626311284719632) (lf 44533509398543) (lf 44533509398543)) (node (lf 133052920774802) (lf 7600959378354602573878) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777815) (lf 9932603412) (lf 1777815) (lf 1777815)) (node (lf 3350935) (lf 17181376572) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007049) (lf 6346391613663047041048) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356211759) (lf 950357387842568212) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892547) (lf 129754184122416) (lf 1892547) (lf 1892547)) (lf 3457353))) (node (node (node (lf 7158066364012550996100) (lf 864780748853870616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 7379562407478526738462) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 6494001586253917896712) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584210991) (lf 1098979475154960420) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 116561319460910) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 8855256905078282829868) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 792710504258076684) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023607) (lf 1153035865225297962) (lf 2023607) (lf 2023607))) (node (node (lf 114908697043081) (lf 6346436645261274316816) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437512784544503578646) (lf 954868679756578880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272277) (lf 9002812830075578630164) (lf 15101272277) (lf 15101272277)) (node (lf 3375385) (lf 1062977062656868412) (lf 3375385) (lf 3375385))) (node (node (lf 10335977612) (lf 6715389545532692463640) (lf 10335977612) (lf 10335977612)) (node (lf 106115691372703) (lf 2097363) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241445) (lf 15570763880) (lf 15638241445) (lf 15638241445)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 864780749256523806) (lf 11074183301) (lf 11074183301)) (node (lf 128654404575394) (lf 6715389554328785485864) (lf 128654404575394) (lf 128654404575394)) (node (lf 15772278987) (lf 1153018270757289992) (lf 15772278987) (lf 15772278987)) (node (lf 62129856913489) (lf 8781695104366632828964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988683) (lf 900827140743299136) (lf 11610988683) (lf 11610988683)) (node (lf 62125695672361) (lf 8265096202707324796972) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670224) (lf 91268994875406) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153056760913526968) (lf 1098975073886765104) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14295408787) (lf 8855211853688846254096) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 8855392028460266979400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 11006345252) (lf 1826971) (lf 1826971)) (node (lf 3162407) (lf 8781713142954398154832) (lf 3162407) (lf 3162407))) (node (node (lf 303139) (lf 7084369463003828371480) (lf 303139) (lf 303139)) (node (lf 141300197744825) (lf 1004407181917274154) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911015) (lf 130854635290686) (lf 16040911015) (lf 16040911015)) (lf 3178861))) (node (node (node (lf 13356032135) (lf 92369915854888) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 819747496258879528) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758551566) (lf 8781532959386884407304) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419363537) (lf 1071947978161750054) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 113809185431687) (lf 113262784528460) (lf 113809185431687) (lf 113809185431687)) (node (lf 132503030833297) (lf 927851479636181038) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 1153018271159943182) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 25636552766) (lf 936849889508851762) (lf 25636552766) (lf 25636552766))) (node (node (lf 12282224791) (lf 8265006115321614434320) (lf 12282224791) (lf 12282224791)) (node (lf 4094058539) (lf 1004407179635572744) (lf 4094058539) (lf 4094058539)) (node (lf 1585320401323098192) (lf 96768432144426) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506487)) (node (node (lf 1026915284114751620) (lf 8855364980474223640600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 1044951124778221630) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789159081) (lf 17181818990) (lf 132506789159081) (lf 132506789159081)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 107212048007184) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 819741997224280094) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 127552476479496) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016382146554406048989228) (lf 8560081973902582349860) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 110512261177481) (lf 954870334929666092) (lf 110512261177481) (lf 110512261177481)) (node (lf 792728653582860428) (lf 819749693805674540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535523123217) (lf 6567779557548658819084) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 1062942977796046890) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398537) (lf 684626313297985552) (lf 44533509398537) (lf 44533509398537)) (node (lf 3422855189) (lf 1008906378532192310) (lf 3422855189) (lf 3422855189)) (node (lf 1826967) (lf 17181081620) (lf 1826967) (lf 1826967)) (node (lf 3227913) (lf 882809985133166652) (lf 3227913) (lf 3227913))) (node (node (lf 7969822186296669536392) (lf 711652309108768792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592303) (lf 14161362986) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 12349489202) (lf 1990851) (lf 1990851)) (lf 3457357))) (node (node (node (lf 2483101701) (lf 107212584878104) (lf 2483101701) (lf 2483101701)) (node (lf 128105521225897) (lf 8265006123018195828766) (lf 128105521225897) (lf 128105521225897)) (node (lf 119311039013001) (lf 1153012773199069192) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090831) (lf 1044925280483246116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476885643) (lf 131954482479150) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 7822284272944942678060) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 882782497342455820) (lf 132505178595529) (lf 132505178595529)) (node (lf 17249001705) (lf 801737494722134064) (lf 17249001705) (lf 17249001705))) (node (node (lf 936828446616682632) (lf 7379454313390888255504) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957911) (lf 8265069192104676802624) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 1098979474081218580) (lf 15101272265) (lf 15101272265)) (node (lf 3522841) (lf 140753326932028) (lf 3522841) (lf 3522841))) (node (node (lf 1212556) (lf 7600833261072361553944) (lf 1212556) (lf 1212556)) (node (lf 12886466718) (lf 950357388916310052) (lf 12886466718) (lf 12886466718)) (node (lf 16443547845) (lf 2097336) (lf 16443547845) (lf 16443547845)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 89620801486878) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 8264916056523206393896) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 882780298319200264) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695729) (lf 6494019617145101828134) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11610988677) (lf 954868685058244672) (lf 11610988677) (lf 11610988677)) (node (lf 35737416572945) (lf 100060658843694) (lf 35737416572945) (lf 35737416572945)) (node (lf 1745107) (lf 9529950222) (lf 1745107) (lf 1745107)) (node (lf 1153055660596461752) (lf 8560226095687728234544) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 954846693886673028) (lf 927820693310390288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719513) (lf 1080977167783411788) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 129753378816036) (lf 2056395) (lf 2056395)) (node (lf 3162411) (lf 1153052362329145452) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 7379562404179991855128) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 116010288382000) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908841) (lf 127556503011396) (lf 1908841) (lf 1908841)) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 864783498371137576) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416781) (lf 7379562412976084877352) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858300559) (lf 1153051256106614792) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856721) (lf 1153052357631524902) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 711647915559436422) (lf 123158389325900) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 132504104607889) (lf 113254932774958) (lf 132504104607889) (lf 132504104607889)) (node (lf 729159) (lf 1044913185855340558) (lf 729159) (lf 729159)) (node (lf 2105585) (lf 936846584397135922) (lf 2105585) (lf 2105585))) (node (node (lf 1261021641035644936) (lf 7822320286348798918672) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1414164371881738266) (lf 140752454746120) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 1153045214564909264) (lf 104465013653546) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3350935)) (node (node (lf 127005875314855) (lf 756691601904173086) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026930679425286276) (lf 140753059438696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 747687702123823140) (lf 7449976939) (lf 7449976939)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 1008913528579162128) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 1008893184392413214) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485861384) (lf 6272631650169745866760) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726061) (lf 801730897652367396) (lf 15906726061) (lf 15906726061))) (node (node (lf 7379454313395251101828) (lf 107214597963822) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062946280693858444) (lf 1008900880973807660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 747674507984289804) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662549) (lf 8707718980185845383210) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605734408) (lf 6346391609265000529936) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852236837) (lf 8855392018564662329398) (lf 7852236837) (lf 7852236837)) (node (lf 9076798002143725928598) (lf 7010501419716539875348) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3195149) (lf 936856480001851452) (lf 3195149) (lf 3195149))) (node (node (lf 253979) (lf 8855148807692109463576) (lf 253979) (lf 253979)) (node (lf 516151) (lf 14966734898) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 127555295051826) (lf 7047258181) (lf 7047258181)) (lf 3490127))) (node (node (node (lf 4630814725) (lf 1080971123154092056) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 954849988058906654) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 7674611221371986198536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080995317913796814) (lf 140748494700580) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 42334217707533) (lf 107214598144054) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622121) (lf 7600959372857044434988) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595473) (lf 1071933684510588940) (lf 132505178595473) (lf 132505178595473)) (node (lf 17248985305) (lf 936849889374634032) (lf 17248985305) (lf 17248985305))) (node (node (lf 1204243) (lf 8855193839290336739344) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 8855446067257749012544) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564270233) (lf 1098959680723976212) (lf 14564270233) (lf 14564270233)) (node (lf 3473695) (lf 8560172060188781084734) (lf 3473695) (lf 3473695))) (node (node (lf 1288063580369010702) (lf 819738698689396760) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 35738356260913) (lf 1004417077119418404) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449944167) (lf 15570108476) (lf 7449944167) (lf 7449944167)) (lf 3473761))) (node (node (node (lf 9597689991) (lf 1008893184392323102) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 900812289283047464) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 1071931485487333384) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312605488242360368) (lf 8560081975002093977638) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 25840603766799) (lf 1080971125838446656) (lf 25840603766799) (lf 25840603766799)) (node (lf 91882494649641645491191848) (lf 1080963973643681838) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1744981) (lf 134149948997646) (lf 1744981) (lf 1744981)) (node (lf 17249034477) (lf 8707908134668730171440) (lf 17249034477) (lf 17249034477))) (node (node (lf 3691241495) (lf 7084369458605781860368) (lf 3691241495) (lf 3691241495)) (node (lf 12416639129) (lf 8855446074954330406990) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 97867675353126) (lf 6510321749) (lf 6510321749)) (lf 3391789)) (node (node (lf 3020234789) (lf 8265006119719660945432) (lf 3020234789) (lf 3020234789)) (node (lf 1614019) (lf 1044951123838697520) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 130855843250256) (lf 16175145191) (lf 16175145191)) (lf 3408241))) (node (node (node (lf 84122371432583) (lf 1008898686447255592) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723149) (lf 8855301938875533361192) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297862) (lf 90169349013516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057660081) (lf 8560081977201117233194) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 927828394321764486) (lf 1080977173353726030) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1080969475564863632) (lf 1080977167783411758) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 679959) (lf 1153025967741452302) (lf 679959) (lf 679959)) (node (lf 17248952513) (lf 8707718984583891894322) (lf 17248952513) (lf 17248952513))) (node (node (lf 1261056275853262856) (lf 954842291477512208) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4362575917) (lf 1004407179904008204) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564909264) (lf 130853293113386) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3506497)) (node (node (lf 8486322021408760414342) (lf 7600815249972386922526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 78074452492296) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 6494019616045590200356) (lf 16846266603) (lf 16846266603)) (lf 734170311808974864)))) (node (node (node (node (lf 1335435) (lf 774708756306296856) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 819741998700740638) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 7231862342004387381256) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 101166076100644) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885787659) (lf 13086851118) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994343) (lf 819749695282135084) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750395921) (lf 765688906493804556) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 8707746001783609655338) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015049) (lf 7379409277394614468624) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 7822320312737077985344) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 7674638249566820237332) (lf 5973385241) (lf 5973385241)) (node (lf 3375377) (lf 1044949469739221052) (lf 3375377) (lf 3375377))) (node (node (lf 10671579283) (lf 7084306412609045069848) (lf 10671579283) (lf 10671579283)) (node (lf 34638307647519) (lf 1826876) (lf 34638307647519) (lf 34638307647519)) (node (lf 6778560549) (lf 1507388) (lf 6778560549) (lf 6778560549)) (lf 3473749))) (node (node (node (lf 13221568645) (lf 878296495940796446) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 8265096195010743402526) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 828759097586614280) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 8560226089090658467876) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270128132100) (lf 1008913531129298998) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 954857684640301100) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353681) (lf 1153049057351761932) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248886969) (lf 882802288551755824) (lf 17248886969) (lf 17248886969))) (node (node (lf 7748434236364146507923) (lf 774698305845559312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1080973869248512072) (lf 135801968418983) (lf 135801968418983)) (node (lf 614427) (lf 93469494558756) (lf 614427) (lf 614427)) (node (lf 3195173) (lf 8707908145663846449220) (lf 3195173) (lf 3195173))) (node (node (lf 999903581552459926) (lf 927825091356901400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702576) (lf 140751649669156) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577798375) (lf 2097212) (lf 16577798375) (lf 16577798375)) (lf 3178857))) (node (node (node (lf 10134610055) (lf 1080953531370700830) (lf 10134610055) (lf 10134610055)) (node (lf 33538124898317) (lf 1008898681950552104) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 8560145008904202862600) (lf 1695823) (lf 1695823)) (node (lf 132507192107217) (lf 1044936279760633894) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81605370723237347941498886) (lf 954873085252239432) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318390276241) (lf 954868679756480558) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726248130400632852) (lf 1153011674090078222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17181917420) (lf 1153051258790969392) (lf 17181917420) (lf 17181917420))) (node (node (lf 12282175639) (lf 7379562399781945344016) (lf 12282175639) (lf 12282175639)) (node (lf 12416524441) (lf 1004393985495842824) (lf 12416524441) (lf 12416524441)) (node (lf 1827023) (lf 114360350015526) (lf 1827023) (lf 1827023)) (lf 3506485)) (node (node (lf 774711505958748292) (lf 954846689524023320) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734412161093) (lf 116012436881488) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241481) (lf 17181769832) (lf 15638241481) (lf 15638241481)) (lf 3252619))) (node (node (node (lf 110511187370119) (lf 878301994438541356) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577771) (lf 8265042157312772997160) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092016033906830) (lf 9395732492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107210014896) (lf 8707664936990316838954) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 26939175854093) (lf 1080987066810892384) (lf 26939175854093) (lf 26939175854093)) (node (lf 450611) (lf 7379562420672666271798) (lf 450611) (lf 450611)) (node (lf 12618104419557378146326) (lf 90169885884436) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141303419248833) (lf 1153055656971763762) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 101715094462601) (lf 8855364976076177129488) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592311) (lf 1004417075643023374) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 11811651632) (lf 1876163) (lf 1876163)) (lf 3227973)) (node (node (lf 22542605918217) (lf 774706000413687838) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 91268592222216) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 7674611236765148987428) (lf 16040943819) (lf 16040943819)) (lf 774708755769425936))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864780748316999696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 7822194193255813709854) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 104462731952136) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 792723698397610020) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370117) (lf 927836092177694764) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 8265069178910537269288) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523155985) (lf 17181016076) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 882798990016872490) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175837705) (lf 6715299469142098378768) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058533) (lf 8265042165009354391606) (lf 4094058533) (lf 4094058533)) (node (lf 1728711) (lf 114359142055956) (lf 1728711) (lf 1728711)) (node (lf 3514795) (lf 140750643200068) (lf 3514795) (lf 3514795))) (node (node (lf 828746454143238280) (lf 711652307095502872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356211743) (lf 116008409333780) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 130853695766576) (lf 1990891) (lf 1990891)) (lf 3490121))) (node (node (node (lf 1089541) (lf 878307490654584856) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 864777994974527518) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 828753600028393480) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856700463) (lf 140749837729828) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13624254603) (lf 123156241842222) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 7379562415175108132908) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 8707655913298387664908) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880247) (lf 8707908131370195288106) (lf 16577880247) (lf 16577880247))) (node (node (lf 114910844559501) (lf 756683905322778640) (lf 114910844559501) (lf 114910844559501)) (node (lf 11437512784544503480342) (lf 1008911876090331200) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368585) (lf 1153019371074240532) (lf 14564368585) (lf 14564368585)) (node (lf 3408153) (lf 1071984262045827132) (lf 3408153) (lf 3408153))) (node (node (lf 1261716) (lf 7084324427007554584600) (lf 1261716) (lf 1261716)) (node (lf 105565935550622) (lf 1004393987374891044) (lf 105565935550622) (lf 105565935550622)) (node (lf 16443613413) (lf 15839199340) (lf 16443613413) (lf 16443613413)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 878307491057238046) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 7084324435803647606824) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 101164197052424) (lf 13893197963) (lf 13893197963)) (node (lf 62129856913457) (lf 1153049058962374692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940485) (lf 105564055633984) (lf 9731940485) (lf 9731940485)) (node (lf 35737416605713) (lf 8855446056262632734764) (lf 35737416605713) (lf 35737416605713)) (node (lf 8855446076609906933904) (lf 93468018163726) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1153056760913395896) (lf 140749300006960) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10268876933) (lf 819734300642885648) (lf 10268876933) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 8855446071655795523656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 104464611000356) (lf 1728715) (lf 1728715)) (node (lf 3211559) (lf 8781713156148537688168) (lf 3211559) (lf 3211559))) (node (node (lf 319523) (lf 819738700165857304) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 1004417077522071594) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781927) (lf 134153170223166) (lf 16577781927) (lf 16577781927)) (lf 3195245))) (node (node (node (lf 7305658333200028598407) (lf 107213658374184) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 7822239234749645635624) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322920481182758518798) (lf 8707800026287440527368) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 141303419363505) (lf 140748628918310) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113810124972175) (lf 116559171977292) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751733905) (lf 954873077803057198) (lf 106114751733905) (lf 106114751733905)) (node (lf 972894631594852500) (lf 855785093800116238) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 25636487230) (lf 1098979476094484530) (lf 25636487230) (lf 25636487230))) (node (node (lf 12282159239) (lf 8855301925681393827856) (lf 12282159239) (lf 12282159239)) (node (lf 4228276267) (lf 1044951121154342920) (lf 4228276267) (lf 4228276267)) (node (lf 193520556802136) (lf 97867943788586) (lf 193520556802136) (lf 193520556802136)) (lf 3522871)) (node (node (lf 30239724216359) (lf 8265096191712208519192) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907571875973) (lf 1044957721847988286) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638012073) (lf 17181868148) (lf 15638012073) (lf 15638012073)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 954852740864573456) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 864777994169073694) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 134149546344456) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13429720636300764741676) (lf 8707655926492527198244) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 110512261243017) (lf 1008900885470511148) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693907620) (lf 864785690750468140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 738667308729532428) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 1071950177185005610) (lf 2007157) (lf 2007157))) (node (node (lf 10035389073414974177288) (lf 7822104113566684741648) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7852154917) (lf 1080963973643862070) (lf 7852154917) (lf 7852154917)) (node (lf 2023623) (lf 6567779561946705330196) (lf 2023623) (lf 2023623)) (node (lf 3293449) (lf 1062953972912341052) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850667656) (lf 7600770210677578252312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592287) (lf 14966669354) (lf 4362592287) (lf 4362592287)) (node (lf 1597603) (lf 11945869362) (lf 1597603) (lf 1597603)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 954870333587488792) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 8855301933377975222302) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 6494019600652427411464) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192058063) (lf 1062939679261163556) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13624500363) (lf 864791194952532022) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858284177) (lf 936825693676208140) (lf 114912858284177) (lf 114912858284177)) (node (lf 17249001657) (lf 7674647272159237783600) (lf 17249001657) (lf 17249001657))) (node (node (lf 936845489248256140) (lf 756683907336044560) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 135802102669491) (lf 8855365002464456196160) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843417) (lf 140749837598740) (lf 1843417) (lf 1843417)) (node (lf 3359007) (lf 140753461166140) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 7822194189957278826520) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 122607895871524) (lf 105565935550622) (lf 105565935550622)) (node (lf 16443547813) (lf 12751192124) (lf 16443547813) (lf 16443547813)) (lf 3375457))) (node (node (node (lf 2617319431) (lf 107212987531294) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 8855211866882985787432) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 936823494652952584) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722499121) (lf 765703200144965670) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 774698310208405636) (lf 954870336271843392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446953) (lf 927841584031383598) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728707) (lf 104463134605326) (lf 1728707) (lf 1728707)) (node (lf 2056435) (lf 8707800048277673082928) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 954842291477266448) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1008922871206674508) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 134151425392676) (lf 1663131) (lf 1663131)) (lf 3244331)) (node (node (lf 1400995) (lf 864774696439644184) (lf 1400995) (lf 1400995)) (node (lf 140750441922736) (lf 1004407182319927344) (lf 140750441922736) (lf 140750441922736)) (node (lf 62129453998121) (lf 17181474884) (lf 62129453998121) (lf 62129453998121)) (lf 3162479))) (node (node (node (lf 40134926016521) (lf 878307491728326696) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124849165) (lf 864783492532666408) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858267791) (lf 78074720927756) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057856689) (lf 792726996932493354) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7600770206283894702214) (lf 131954482479180) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 864788446778294416) (lf 116553870311470) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 974937) (lf 1062927584633257998) (lf 974937) (lf 974937)) (node (lf 2105569) (lf 1062947375842558002) (lf 2105569) (lf 2105569))) (node (node (lf 10330573011789929414664) (lf 8265042144118633463824) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1414164371881672730) (lf 1004392886252634124) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 123709958062288) (lf 114360618450986) (lf 123709958062288) (lf 123709958062288)) (lf 3375425)) (node (node (lf 819747502366670982) (lf 6715371534432717832222) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670170696942895236) (lf 76974940848136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 7674593222366639472676) (lf 7315742763) (lf 7315742763)) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 1080971122617221136) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 1080950779504082974) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 6493992579054663139336) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175177957) (lf 7010564478907416199204) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379454317793767399558) (lf 107215269134382) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941189349415) (lf 1080958476085477420) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 1153012773467504652) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007269) (lf 1153025969620500522) (lf 2007269) (lf 2007269))) (node (node (lf 79724190736521) (lf 711647909048991760) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852236821) (lf 8855446061760190873654) (lf 7852236821) (lf 7852236821)) (node (lf 1777753) (lf 9002749779680795328532) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 1044942872669356092) (lf 3244301) (lf 3244301))) (node (node (lf 1302683) (lf 6346436649659320827928) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 1728696) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 129754318340146) (lf 7047258149) (lf 7047258149)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 756694358199435294) (lf 9463472261) (lf 9463472261)) (node (lf 8560118005452542083208) (lf 1008893184392658974) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 8560054936911655288840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131957436268750) (lf 7674728330355460833316) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 9887652990688889487364) (lf 927848737836482614) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189333009) (lf 7822320301741961707564) (lf 26941189333009) (lf 26941189333009)) (node (lf 132506252353737) (lf 140746884087820) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248985273) (lf 1044936280431722544) (lf 17248985273) (lf 17248985273))) (node (node (lf 10134659219) (lf 6715389541134645952528) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 927851479636213832) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777817) (lf 140747420958740) (lf 1777817) (lf 1777817)) (node (lf 3490079) (lf 8560226103384309628990) (lf 3490079) (lf 3490079))) (node (node (lf 1288063580368977934) (lf 864774695634190360) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702576) (lf 1044951123033391140) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047274535) (lf 15838576700) (lf 7047274535) (lf 7047274535)) (lf 3490145))) (node (node (node (lf 10134560903) (lf 1008895937332641822) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 92364077383720) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827885064449117683724) (lf 140746615652360) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312604388730732592) (lf 1153018272770555942) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 43432789811215) (lf 109964249628744) (lf 43432789811215) (lf 43432789811215)) (node (lf 91882494582086001678942224) (lf 900825483422728238) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 64327135043605) (lf 17181032462) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332141) (lf 8781695110963702595632) (lf 16846332141) (lf 16846332141))) (node (node (lf 10268893331) (lf 7822239221555506102288) (lf 10268893331) (lf 10268893331)) (node (lf 106115288604825) (lf 8855446078252865290324) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321741) (lf 12349390886) (lf 6510321741) (lf 6510321741)) (lf 3178801)) (node (node (lf 88255274378863047984037892) (lf 8855301930079440338968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1044957720908464176) (lf 1630403) (lf 1630403)) (node (lf 15638257865) (lf 134154378182736) (lf 15638257865) (lf 15638257865)) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 1008913530189774888) (lf 92918464454791) (lf 92918464454791)) (node (lf 90673421238059478307602444) (lf 900812289551695912) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8191291231262545068174) (lf 93467883945996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419314353) (lf 8707655929791062081578) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 927828394254614662) (lf 1008922875703066708) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080969475564830864) (lf 1008922871206674478) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 974919) (lf 8781587005880947834894) (lf 974919) (lf 974919)) (node (lf 17248952545) (lf 1153025970157371442) (lf 17248952545) (lf 17248952545))) (node (node (lf 1261056275853246472) (lf 1008885487811264528) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 499757) (lf 1062972117002059788) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 17181261866) (lf 1892581) (lf 1892581)) (lf 3522881)) (node (node (lf 1035927981061849222) (lf 7822176178857304195102) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 639585917903945736) (lf 13893181639) (lf 13893181639)) (node (lf 15906726091) (lf 6567806592340562624548) (lf 15906726091) (lf 15906726091)) (lf 878285499884830736)))) (node (node (node (node (lf 1597579) (lf 878296495538143256) (lf 1597579) (lf 1597579)) (node (lf 101716705222821) (lf 7822239229252087496734) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147913) (lf 8560027915313891016712) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080994218402152620) (lf 855785095276511268) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2885804043) (lf 113260637044782) (lf 2885804043) (lf 2885804043)) (node (lf 26941189316623) (lf 7600878308063751618604) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 7674611223571009454092) (lf 62127843418129) (lf 62127843418129)) (node (lf 974903) (lf 8560226092389193351210) (lf 974903) (lf 974903))) (node (node (lf 114908697059465) (lf 7822131135164449013776) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638307680295) (lf 8265042170506912530496) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288969) (lf 828760197903564820) (lf 6510288969) (lf 6510288969)) (node (lf 3408145) (lf 1062963868517138492) (lf 3408145) (lf 3408145))) (node (node (lf 10671579275) (lf 7379454317788934766616) (lf 10671579275) (lf 10671579275)) (node (lf 4228309039) (lf 14966833214) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 12752191550) (lf 15906709733) (lf 15906709733)) (lf 3490133))) (node (node (node (lf 10000375941) (lf 107212987285534) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8855392005370522796062) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 792708305234821128) (lf 5302231115) (lf 5302231115)) (node (lf 62129856946281) (lf 8707800041680603316260) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797121270329483268) (lf 1080963977066709046) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695688721) (lf 1008900880974053420) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080987069898670280) (lf 1153051256375050252) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17248755897) (lf 936845484885508144) (lf 17248755897) (lf 17248755897))) (node (node (lf 1220629) (lf 7600833256674315042832) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 7822347338732888768584) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558296054108602394) (lf 96768029491236) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3227941) (lf 8707908152260916215888) (lf 3227941) (lf 3227941))) (node (node (lf 999903581552459918) (lf 954846689523777560) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223028272) (lf 140752454975524) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257863) (lf 114361960628286) (lf 15638257863) (lf 15638257863)) (lf 3211625))) (node (node (node (lf 11208351879) (lf 1080971123556745246) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 1080956277062221864) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806735) (lf 1153025967338799112) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192107185) (lf 882796790993616934) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87420906365067) (lf 1008916278633300040) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030833321) (lf 1008911876090232878) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704738771141) (lf 747675607495917582) (lf 134704738771141) (lf 134704738771141)) (node (lf 16779215084) (lf 1153052358302613552) (lf 16779215084) (lf 16779215084))) (node (node (lf 10671546515) (lf 864770298393133072) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495894168) (lf 950356287525617672) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826975) (lf 127554489745446) (lf 1826975) (lf 1826975)) (lf 3359031)) (node (node (lf 1026915284316102818) (lf 1008889885857775640) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681079912863791333380) (lf 17181696184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241449) (lf 130857722298476) (lf 15638241449) (lf 15638241449)) (lf 3449251))) (node (node (node (lf 110512261111943) (lf 864785697394393132) (lf 110512261111943) (lf 110512261111943)) (node (lf 95119232770189) (lf 927833887450169384) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 104463000387596) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 1153019372550635562) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 44531361898509) (lf 1080987068958376032) (lf 44531361898509) (lf 44531361898509)) (node (lf 100067571941522) (lf 864791189114060854) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777875) (lf 91269397528596) (lf 1777875) (lf 1777875)) (node (lf 3187075) (lf 104465953177660) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 8265096187314162008080) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 140751649488910) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 104465416306736) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 57727112241189) (lf 6715389548831227346974) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 96766150443016) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 8560054952304818077732) (lf 16040943787) (lf 16040943787)) (lf 878296495001272336))))))
set_option maxRecDepth 524288 in
private def p24601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6cc29d8566924b0e3c1aa8a4508de3daa28bc7e90ebe0c920d1ca4701be27ac1c78dc90346405c6f388610652366c188830f1a1a354402281dc83470d7c80b8de710c236f418a83171aa234340a381dc81bf291c28b81a301be1bbc52645178abe141428b85290a5e3d745258a4d06f615542b387b70f721dd47b54863871240ec8244571a0221f9a06fc55f148e037c4cb85711eba05941af45718a42405c1bd837307761dbc3b887e90fbe1f9c3948f7b210205c206fca470346157c430886302b20d547ae8a4506f6037c492905908df1dbc3f487e72091068e2af81a30ae229320d1c197148e068c4cb8a49148a059480786a5174a157c80b86c30a2a16fc2f0846e949314840a990490fce1fa4392904702e111be5248ba50abe218c0dd851500c21004073846f124a128c6ec41a3948e21844318a4301be249417782bb1b15037e0cb855f02b206ec07180df2072062408b81a2a10304fc0a09080a0c7418c39750838a4206547bacf750365414e23886348e6f1cdc82983bca103292c83fc4cd09d141f60aa9024a0f704fc0b85079899a139283bc7b90f6d403e52783b3201e290a83ac13905fd3dd67ba8170a0e70544812507182c602661fd8514812f025c0048098a0df01b4208506d82821372835c2bd077d419617e8eeaa06f14dc0c550178d32292c81b901713d60e6c0ca902f20ca2932834c6250dcd405e34c8a4b0d1e40dc2af8197202d419e2af853706b605647bc818f0142015481c50658a32417a831c7e90f5d41862af83a502ca06f282fc5670f5e1fa439787e7204141760408f84a03b14dc80e40e382c6038a82dc19f01be06ea82cc3bf0dda0b4c52747678ef21d9a82bc3bb20ab1edc829c7b90ee9414629985e10d95413e2ad852f0df541363d7904b8fd21f9a824c69f07121b9280bd017149a409c823c13f034d41163d78f5ea08705240d350418d3e0e843725035a06a293a81fc5210acd40f6372903b8fce1fa43b783baa073051c0a18024a06f15548185035857a290a819c55b0ae140c6526902f8ab6405a816c3f708711e6e28e84cb0aaa1e6a812c381032a06ca3cdc14120490c6e17e831a8df71bec2b847818f361f943c0502b8a6e40a61ad901ea04f132c28c902589ba3e047af50238f361f9439350219ef606ca80bc52f202d407e0ac818aa03b05740c5501b8d221a5c2c850198f721cda80bc6ef0ae140561dd90138e5e40463f4876ea01f0bc415e8d8a889311242a94fa38ab63e8a0ebc03503ad403629384e68e8b01cc3a287e10e153f6e2ff86328b9307342e48fda9feb073480683390a2a17247fa500d839a07c47c6c6a31f193e762c3858b1f39402e2c5858100b207ca395c7b90e5540262cf861e849317e405282830491401e0568552a00b17e412247cd83a21f32801c5f10552027c11f50018b82085c7e84fff80ba14527fec5bb0c653fee04f82a5047d3fe60e8833b03e13fde35285330bce1b227fac06503e53fce05482469fe31d3439d4fef8f8a1cea7f6c3f908713fae10981f49fd309ec05282429fcf09ec1244fdf8c7e3f7a7f2c3fb00493f8e04e80bc9fc3074400a83029fbf17b43054fdd8a4e14527edc06503e93e362e485148f93011c7c646c58d8a140c366474f8e9e1c047d047578fba1f2216cc75705b13d4e0e58f528e5b05d4384c7090e59078e0e585a503c53f662d58fd78396078a1f8c3d507e13f5603285149fa716ec2f44fd180be07ca38ac7150fc61d627e7c5af03bf072c0ef4fa583963e923e6c1391f651c1638287cc8f8b1f843a24749839601242d881e28dff1d1437f87c50c151c0638087489f9b17d42fb85529f971a2c36f4fc985aa1d5e3a287e10ead3f1e3ab82d69f7b083c0e58fc703c215dc2bc8fbc9f8f002400581f30b02091a7e2c5f9048d07960e5800b03c93f0e0e581e49f830f5402485b107d93efe0e585a503bd1d363f0874c9f7b07cc00982469f773e140d5460f8c1e02f43e5c7cb0e331eb438c4fb98a4e13a27dbc7171f6b1f743be4fb38d0e0c127d8c21f1f5f072c0ee4fad839601242d881e09f571f2439fc7dd0e7d3ea630180af04913e9e2ff82469f4b0bfc180800d0af607927d1c5250add3e860e48051054a07a2630c3dd18c103d63f4872e81e703cc00980f49f3f07447cec19906093e6e02785b703d13e660cd8f97815e154a7cac0a90bf2092a0b9c4f902e51e163ec87848973156c29684b90add038e0718f789f270afc1588ab09f23080c0fd8c1e9f1f156c29786f70ae13de60cb81ba96eb15747bc4b7396e62dd428a443b8c02091a21ac43b0a0210d27c6c3d509c616b41f84f8b839616c40f245fb8bfa17ec2a94f89888a154c2fd847c9f0f14d40c64f858332066c0124f838a6a063a7c0c7b11eff1f943cd40b1833e02c27bec43f08a91e56223847c8e0f1fc423087070f293dee27d86e49ef30fdc23d46398bfe092a31bc6390b0218da7bbc1751eeb1cbc3f487249ee70d547b8c537031d3dbe37281918e6e1ee43f84187832214140c34f6d8b6a17c43154f6b86e60eea7b4c0cb0c3d3d9e30a861d0b213d9617e83249ec7054c0a081729ec3023c21b4f5f8a3215542b34f5d832e06f27adc15503653d662538f578a4215aa7aac557093a029e29085628147028c05385529ea701140f24f5182720c0a7a7c1c503ad) (q (ReplayFast.packedGroup 6 0xaec7c9423f840a3e6a0f4c1c703d107260e4823e87a70f4c1ef43e187a60f8226ec4cb09b9136626584d88f4b1ee43d247878f721e1a386c7dd0e191dee3f1877a8e7b1f8c39e47ad8fc61f1a3c6c7d90f191c863ec872089fb1f7c27e47a38fca1e8a3c5c7e50f151d563f287548f4f1fa43d3476d8eda1f423d5c76d0f851dfe3b6877e8e371eb438d470f8f5a1c3a3d4c7e10f9d14fe3d5853e8f4f1e9c29f47a38f5214fa27ec7a309f91e963d284fca143065485050b1832e06f60ac81bca0eb14dc86350718a6a433280ec355203940360e89074a007133480646fb8ab61bea800c1c920053fce0e78ff29fef0d4c7fb4fd1839a3f42071c55f01c53de62af8f789f2b073c7ca4fb383a23eca21dc1cf08751e562ae87948c73073c31c43e987aa0fa21f7c3d507dd1a36268868c827b134c09e41e1839607820fac1cd03e907de0e681f68487073c12145738ab615ca2b7c55b0add07ce0e681f283e307340f841ef839a07ba273c4cd09cd112e1ec844a87d70f541f54feb87aa0fb223bc55d08ed15d62ad857488030f5c200424b839e092a122c1cf0489091e0e7824688f3157423c44758aba11d223dc55d08f511f62ae847c860b0744182430383a20c0a17fc1d105fd0c060e883009ea307447a84f7382ba3dca0e0c55f038106ee2af81ba837b157c0de41bf8abe06fa124c1cf04913ef60e690009f53073c7d44def84f23ef23c1c0c701821cb6012903902ae0622394c5370b9a0814105820d086a10e47d6851107f60fe47108e0b1bde3dcc7f544e9a05e13a2366c13f034913a683889a709d21b320e1c55f03851b364d380df127201ac55787290f06312c04b85330bc21b2c36686a51532054c396869915591e0e55786ed0e53269c06f893900d6148455882f91eb20b4425387b3179642c475a8c3d17921f7c299841d0e5205d40a781530a2a1a9454c44e9955e037c2748aa70f062ac43768dac9ebb157c7ae478380e2148425085cf0ad61ecc3ef87830e52104c27c81748fcf437c0b844e9955e1f9c55685330a4243bc27487bb0e124302880c6230dcd1f9e3f38aaea1ff05040b850fd87f2145287dc55f01c6030408b802502be3de2838d071155d430643f8881027e052c0a28171029e0544500855f01c6430287cc53d08c543de1fb84af08711e863d787e90f42132c34f84fca1eb054c876c52102ea27ac053472d8a421cb47af5071a1ea269c06f9071154e01c4862852102da1ca43ef87b321d943d629490f3955a1f9c4d3472d8e5a1eea841c1512105431609f8141218943c629986ed0bc21b0a836c5210d1e1a6455684cb0aaa41b2838c533134e148406f887f11020d7c35287e7155a1334274813f0296051455485570ace1ecc3ef872902e205b40a7815100d6280449c855f20e2430682d80248fcf14847af81410f5e1ecc3f487df0fce1ca40b884fb218143be29090ed8ace155c55450eb818e052c0d250e9834e06a40a5814521cf030401250e58aba0fdc28a50e389222aaa870c3191c39416e2af905a883f107c28a50df82a62a623bec60d0eaf1d5c3be478182ba0632207c781081d43760a881b2a1b715c41df50d98ede0ef286bc6d10d9e164286ac5510dbd434e3ef8782a1a327ac0b650cf8c2e433a49dc0711275433e3088590a19b056404581889ca7120455f4bd197a2394c2e4851486871a9429b8d8117220d0c7b950cb872a1a7c372505fa0be432627884ef1edd431e35283550d9543162748aac856f0adc0f38d52a18702cc22c44db8996136a860c6e507322a3a272c4e507c6187a85fc13f217b14a427450bb859e0efa85cc3dd081d1c0e24d8aa8800f001c3d687029f4f073c7d350b782a205c285ac1fb1af542ce03581748f3f0b446c547798f721e7a391c7790e451e3e3f4878e928b0b3c1668944a163037c04b8c3d1f8b01ac03789a882ef073c7e2416d82ee13c40b6456d8de615b2857c39f214542b60b890ab932e1dc2274c4cd09d142a627884ef064d1f5e3ec87d6a14f1a8c2ea86c289d31a642744a97859e0ad454b50a58ede0efa851c1e7064d404e1c081510776404c8124343883a14521a0c3410a260d0a850c39b1edf3dbc0d9509f8ede3daa84ed013077d1c1e38386e8a13715c41de509981163e0a84bc08100ea009284ac6f521270bb41e85091832a42427dcc4cd1f714246192836d0ec21da63f28768a11f00dc067475f8fd21d7a846d055077d422e3f487e72081422626681490a5613a22b6c55b096e14b42b65087860e350a842c7e90fce1b923bbc7790eed42061bd86e4a0fb1fbc3c9c7d90f25416605080ce948741342b340df81be1bc4521503b874641a281ac19720c1158e28f84a10ac540c60368c0aa02f028c012501585a60efa808c03900ea3e1481c900f818206a2521c0df0dda290a5d2c6cf0db5037e06f8dac949f1a943634a4780da05ba522c51f09461592521ca4f01be291c52182f1057a35ea39cc7bb036607763bc873881bf037c37880df069e405c0ee88618aa21b6a0eeca4510c2069c0d49075007e0bf47798efd03ba293618a8e1a94970c943b1c7df0ec529260b889eb8f66265e3ef8728924b1a8c35085908f6f41f40c89040834740540d940df948e037c4f581a320620e3c492899702a2148439783bf0dda40d2397c76f0eea1fa43dc872f0f6e) (ReplayFast.packedGroup 6 0x5be817816e8e07055488341b18e0606c286fc149217942be7c29042a0db41dc2b34e0b829214ac88542f98a1e10e20b7c16f05f205247054f9b82ba063a769c3151a853abe1fb84749c1742f417c4d1da0ee15a2557c04307d52ab602185ad07dd2aa606b81b4954f0fd47fd4a018a6e178c1ae86ca85f30be45538aaf155a280409f8aa91563155428c849507ba444254cc0e50049280655682f9154e2aa455785550a3212542b287af209605bc80e9130934f3e140d34881a0c6159243fc15920b6038c81c43df8b620fc217cc2f9155e0f7c0b7808700fa022c43f817f134d21fe2f0816f0dda41d454c888110fe3e140d282fd019e006c05082ff14022aae0ac8f7894032a641ca83ab1b21269e43f88810bc21bb436290510d221a5c35190d70b22184436e49399ba235740ff8d488f43144c0c746b18f261ed2224c159031d0f7e55683df0d6211fc0b7813f0a6a155428c887f11021784224843707b64442381c4f908c511260a3850f0a0e142c1fd83f921e240e47c286972036435c22446b182de14d42f08439086a143c3e490f087bf2ab4554816f0a6a06240ac8a010d6212ec1ef89388d6314d40c485110bc210e21efc49d0a3215542b287af0f1e03d41ef84ad155610fc06b846309f206540d843df82de14d42aa85190bc20f7c21c856507ee438a1efc7b11efe05bc29a85e1134e10e41aa83f3153205543d042f985f22ab21a1c393032a3d6a17ccaaf15621c0c49c84a702de21fc44083df010e023c03e8f8501be0be41688343140205640dd86b1098a03a481c80cf03491ac643f88811f0a05bc3589039152f02840d4434395621c0c49c84a702de2a5c5c9834315310f7e5578ab10e0624e4253816f0a6a21fc4408f7315322a5c500819702b206ec7c1818906ba051c7d783df098a03a40759038952f2ac425385550a321594394d08b0f5d1ac60b7901d1a3a2a647d782fd1c163abc18c83010d223b4a1efcab1127205bc7c1835d01be0b4417c8f730a6a21fc1ef8e0b0e5207f476686b1152d3e460ad872c9f130fdc26249a79f363e1a381c16f01163dcc54c8ab10e0615543f3c5190aca145e3d7904b219513a62f9861e82df40bc7c889a71f1205bc27486ed0bc642f434c85290d8a1b0c09f83530fce1a7454c872502a60e5417e85169f2343cc5574f89934e14848178aae951f1e4c3f786e882df40bc557816f15623e4449c89a7221e42f434c813f151e2a9c03690af21a6265c8904a8f934e13a47fb8aa91532155c0a98a490ac905be55689a71f2224e40b78533154e01b45578ab1221e15542b287bb0e461ecc4cb8f89151d05be5578f911272269c558910f0aaa15943d9899721a61ec47bf9133154e01b483690df1f1205ba0b9c39b21b905be26e816f02e6054c2e68f93153144ce5588aaf221e15542b287af20961ec47bf9132a26b1a3c26e5133934e13a48368ff72263432c54c512f80863faa366c0b30d99443e23f8f911272129c2528aaf08262a9a547c16f151e443a896c0eb1ef1104e296856e82e7105420984d702e53e6e29985110a2610dc7cd86c8a25700f404945df8bce177c7f55107832a441a894c7930e69026602e8098a047408c0b651278146033a2bac5250ae91eb62f685930ba618343d687bea24b00e4049512381523e9a890c529217a1a6409f907902de0f6c88fc4f90821447601b80cf0026024a88dc3f708ed33de06c8cf6a233429c86b86da9f371a3c7cd511782a605d288ac3f508c5310601e83ea951f034408982bf151d0f7e49c8a8f05ea0f7c6204f9b87b613627c8cf9b08fe3e4455484b90ae62a9c3798497156105860b381609f233e6c5578aa9092a2a9c23f84e9011a44542f284831556269c290843507b643dc2938aad1552155c2b387b11efe3e427c0cf8109b144565578f9b0e062ac2229c3dd09b6114c3c6879ca183038c08d80c1018e4302889c46720fa1b9a888c4db1efe1ec42b2440f8ab20f7420784daa18b031c0d64f9ba05e3e6a860cf791fcf057c0124f9b955e444c4d390c51eae1ecc4cb85211f3601a408f910f02dd3e6e7f389a70a423e6c8608aac9fcf4314274887f11023f9c03b8083024a3eea7f3d1111f373e6c4d3852109d215542b287b11efe137426d868f07b63f9c55383dd15513f9e29985e71fce10da7cdc9a709d2437c1a98aad1532054c7cd5113827e3e24888d0bd1559443e0a781511ef22802886c40b1b41442e273907f0b5a3faa862d0c5221314bc2b7510787263dba882c5971e9d440e2b28f8109b943168628aaea1df057c09e50e18b8a07da862c9a70a42368c86f8aad217a430686290c0a1bf269c2908555028215944f587e6a19b168c7f550c782a243fa7c5c0491f1543164cb90af8f6615aa813c0f5200b1ebc2b54ffb887e11827f3c50f0d911f9e27489a706a61f9a1cfc625073e1ba27efc69920f13e6e4d38aa90aae029c3d989970a4214a44d390c502e13e4e35286c89f23050426d4f898282269a7b1c3f708612f4e01c803d09cd2f460b3805b80b614520b0c16100492a5e5e98bd0868705741a144e5899a13924a2c69f215d1fa62aa90268fcb15747c447e380823e2a3f0c51d1ec51f7e18b90e08fbb0b044a247d985822a5a0ebc59d03ad1f462c98fde8f9f073c80247c7839e3f9a3e1c1c71ff51ee61008f9087bf))) (q (ReplayFast.packedGroup 6 0x491602c81f2a48701640f7524180b217040f949f58a86469a4f6c9ed0aba157c06c80d513e91c0e34f8702a47f100c25f52398a3e2c723a0d2390e8148f62af83aea47707cc00c8590a4731c6405b52378aaa417a91ac55f0736283a919c3ad068948c6027921ea45f15e4125522d842a0164915c5c503e5488e2ae855f244503ce07c80f2a453191c913c5b50ba5489602882ab243d488e08b80f2a4430164012521f8b7207a290ec55f2309485e2ff9216a43702a431c51458ad215ac29c9144a4331ebc52c514589da118a52cc519228927b62ae855f13da035c52c52178b8a18ea90ac5d324271eac3a552118c7a18da907c5c51fa13fc67f881c8a41b02a402f80f6a31b14c481943238a6e1b2a190c32309f60c8261ec209041630f20bcc1792319482e0168f4ea41317e413e8ff2a40f166c9028fab0c1946d62da8597236a4812829c5f30b8a1974829520580623d3a38ac4251f8102e616b87150171347e9028d1f0626384a902c309060e3442901c6290dcd4806298818aa3ff47fc59e848916992cde24d8b36891712142458b3a966f123c2508b36a3ff120c24a8b429fbf14a47ef40b181d202c28fec51f091215928fdc51f0ad51ce627684f90e721592230c48f0c4647e437184ef09ee15943588460a3f31fbc3f8879320ee11842768564a3ef052429584e720fe16b487581a501823fac04591f59f22062273acca51c0e09cc7614e5d848a092c0528294885300f42d184291fd537de0a484e69bd3388c62481fd1cb930963eb87b4982f16a42d686e09827305c1048203041a304a60bcc17041607fc6124cab995637dc7634c179bd2305a6fbce1104de32a2655ccab1c6a099465b4cab84c609a46494c9b99363a2c716824f1d81326e64d825104c637fa64dce0d04ae39d2646cc8d195639ec1378c9a9957095c12c8caa991b37dc70a825d191947a68f48e03194609bc74951e9a3d2097412b8c92a3d347a471a51e3a3ea478c64e825b191d478e13091e2a3eb32cc71782591d1947ce8f9825d04de38028f9cca104ae32428f8ce1706c637da75dc2611e3d39c608c812708ed38267388e0904ae3aea8f7c5ab03c13a5e1b28e96a3db23fc470848b11e5440e28c9102a3d71c8c3dd515d8a3245728f4ccb704b23a4a8f3cc7704ae31d28f2c23d1d25478e1398df8a3c301047d751df847a35da6f4c2051bd147761108fae9ea716ac7a941df8b56077a8edc525206547668ec849d094e27828ecc913093624328ebc5390ac947562ab8564a3a7155c24d8564a3a303ac0748024a39f040466b51cd8d0a11c433e51cb808a01242734efd9dfa1ca63948566a2cb149c8b251c99ece1b728e3cf8d03ed471622380248547149c21c429985320a8c6ba51c3807e010c27351c182964312383c62907ea10fc38351bf832e06a28decf8521d145f6020917ca377028407851b99f1608d28dbc57b060143ee073812f0262031c87d51b58ba646763d58742a32b123c8af40e587fe039423b4fef8b2e3d3c7f781e89ddb0ddc7765063811a46526a0c0cb03593406680919d061a0c246a24d019a02363c1898d40814f418c05351b386860e4c39987632361439e06390e6a3631a7c19250ef833a43ba8d7c24f1d591d760af8f5c863713743ae831aa35b174c8d5c0730e1e1f028d4c4710989119621f8464a34f186c36e4fe782c63f9a8d2c06d02d9468e25985729a470c1c69151a18332069a8cfc197034d4676682830719f9466e0808cd4a33308f474b51978486463a7cac28d1f2a0a528cac5e5097610d28c7d18f232e4654737826f1931465e127826504c632728cac25704b232928c7d18f1c0e322c12e8df4a31f463c64482691bf1464e127826704c63a328c8c25704b63b0a8c7c25304a2323a8c6c13702d1462e02291898b5e3f0a8c3c5870c3d46161ca8399073628328c1c00b003605328c0c61b051d3dd60a88f74a2db011c1f8504d8dd241342b251578856106c28a45bf8b7e16f428a4f318aaa137218dc377063516862d091569c9706a40cb83b0949b095c1318e788ef31de47258a4d1de5392e185830f1c691de672587791e6136668b68d98a2ff186c06751718d3e457e8af8564a2db45b41859170a2fb16ac1458fc2a2f729247aa517382a605c26cccdbb22e636628bcc14d007e06a226dc3dd09b545de3448f50a2eb1a1c7a85173860e353a8b8c3151a8145b68b68d8ea2df12c42b9516d861e351277ec53b1edd1de61838efc8ecf1d9c3f9475d8ef21d728b5c40b1b9d45a686583951497054c17e869f14961fb28b3cc6f17ea041c664516587ee12b421c5163894e15a28b0c08f06a205747c1500387ca052c8015147869e1a948a3515fa10a1eba8aed0632289456e035816c9277037c035893a886314cc2f08430a2b3002c0494a4f869e293a229c51b08a5455e2cf86e0a2ab0e6437251539eee05ca8a8c0a5048d453e17e8171064a1d7c392514da0ee3d7a8a5c06f022545263dd87230225451e37c9050a27b0e8c89e51458aaa15928a1c3dd1e2945064fe9069873241a289fc39d227b03540db513b872e06d2820c7630fda410282fc1950736417a89cc0411f8544de0c88172a267179c3654173832a05ca898c1e1001207ca87ac06b21e9443e3bf8742a20f178c36250f38b523faa871c19f01d206ea200c4010a29) (q (ReplayFast.packedGroup 6 0x4c9e1fb84af25394c962b892769f0f057404783511f0d4c8e1608932a643017c11a531f9f0a47da98ec3ab1b914c6e37984b10ae94c6621e87a2a173125c85c50c3851e0a3430390c29efb121c7be432d865a145298bc4f71ff53f961eb8fe4a62b1c74089531387462522988c771077d4c3e0628160a61b093c71a4f979f2e090a985c43f252d1d160e3804f0e894c2698482bd05922a52984cafb055e2b1a983ca5d055e037a84ec2bb21394c1634d861d0dbd189e24280db037244a4313453f8f2614fa981c041259d347e68f8e1d1dc20c3469453019f1a07d297fc19b0a96057495192a917a240e293dc58507ae16241ec927aa5fb11f43328476a5f3028497c52fb850a477297cc05501d90d5e0a48df706ae061c047803d1c150f7e02483dea5ef0fac557804703594bd60228fd697c308f43048be0a5e7028407646a982720c12353c6a90d4e3d9a978c57f0b16187a977c3ff0a294bb60f781f100c63e32975c42517a63faa974c1a10aa502be057824aa5cf0fec7ee51878af6461a712c1cb039e0a3222dc3071c49115e22b853908b54b5e96b86daa5cb0f1c6d650cd884643328e7cc11239e362a971c0d708c54b8602a8090a5bf3c0c1898e24a5bb09ec54c52db8b5a4b6602183f0a5af3ecc68052d5887e120c31491f90dd14b4e1fd8438a5a316ac7e14a99814a033a070c0e1153144d67bf9134a59f16bc7eb4e039d2639e41318e02a59b0ddc6de52cb8aba0fdc7ee52c98aae159a1e5c3b107954b1e1bb92c6a5870bb437a92c2a58f075471a52ada55a4b163d780f502e54b0e1d883cea0e321fc83852c189062cba95fc15322f54aee0cb92bb1eb94af60738f78a57706fc05081629f1310dc7c48434a57316a48b64bb987ee2ee27c0c49507ba3e042b252b788f211f41fb84c8a56b12748ea52b3892a25c2958c3fb25390dbe1bb823d06dd4abe03c843889cb149c27252ad8aae40fa4f5c9eb207d189e3138464a13b03541c5909d036d4aae3ee82c701bd45e616782c901bd42161b990129e1f05140a580249deb42143b74eefa2f2069a74ac19b018a06a273ece7d1d2a3bd41b28f0e9cfb3bbc74683611cf93bbe1b383631ddd4aa61eb84cf0a293e462828f90a54f0ffc25f413d82ae04f2952c55103494a8e0e881cd068d4a861828346a53f15440d4529d887210cc94dc5a307e14a6602a803701293bee7528efb06ca3c8a4bdc49f093612144bd436d8fd61da41b65297899615643d152958c461ba483e8464a52705740448351031d4a46420884300494a3e0ad807d03114a36430924ca4ef0dd416483b889b7156426d416382c604dc012523b839a48ea903c273240d103e28d840e84730d6411c4f638bf23d8a91ac399246947fe59b91fe8917123c245439f8d3e0e7a881c555220546461279190a27f055489f43ef8b5a0fba0bcc05702f102c622380b0a3bb00ec8ee41d78152090a0e2c1c503ad3fa60e78fe8a22314642aa911089cf149427346fb8a621bea8e2c36d0ed61da480c87eb24ed11ee23d847907fe47127eec4cd1fb94a2e9458897072222c2945c37f06fa22526cfcd9f076a35ea933c39322630e5c44a4e4b8a42147447c458fa12a16242c6858f0b0a15f429b86f124ce0f441e691311c96048c0c7815907614a2637c83d0a50f039c23e52858a5241e2941c43f08c14a062929078a4ff0f642c483d70b0a12cc93e4f419e7e3b343218f40a4fb18cc23a527b8c6611f2939c22103c13da62c4857d1ed1499e2c4857d24e6499c36e4df18196186c621c1a90aa21b72615c55522bd304e25d8e548f73304c62187b91be2081c615527987aa0f5c29a8436a4ef0654810c39b204108e617485e3047149d617083d0a1db01ac87652738aa2069a938c2e907a149be0e991e304e247ca936ce5d051d46be8d78e149ec314d41ea83d70bca3d82554c39b155149ae23f843111b749ac241849511b549ae472848911ad37de2958df6a2870f6426781970aa539561ea83d7011614d42194e0d8902450a621cc13188638340fe8e5488630f541eb8430a4d3088c92e52679a82187a898c53706b61a94898815d20ea3dcc3e68347043a48ea932c537099e0f5c352815d0a2945761ad9036a2630d3c36341b3a2ba06ca7b1c27d0c3d0b6e7e182db1fad2f861598e76978723241ee88ce8f8f02943e34bb981c2111c23b4bb5895a3d8a1f7c4e307dd2ece0048013019d2ebe0218ba78b520fc25bbc965164e126458f4b71976a2f1c12b8be096df15742ad84c496d3170410785a522612d76121824500162e3a11fcbb316e22dbc1388b76838f071c11f4b5b96ba2e9c5dc820516b52d765d78b5d03fe2da25d7c1fd04162f0a5b0cbaf16c1498e0e782470b120092930c55720bd47be02091ee971f15e40f04b8b971e2e2a92fc0a504852e3e5c9824f171d49762d2804103c1496e2e081f0a4b3170419881f090eb21dc43a9096a4af065486e52518b4a08a45f1c03b03c12f5e10e925697672ecc139826f17c52eee2c0861e97672ecc13a8bba975f2ebc5b4820717712ebe104925096c72f2c5d7820716c52eae217809496c32eac5b0820b17ad2dee06b8b7aa4af170492ac05903e9494e2f781c8a4a308345ad524f8b8a07c2926c0cb0351492e02f81ee92a715742af8953142e035c57a52498bda1832923c0390129) (ReplayFast.packedGroup 6 0x436239bc7371eb5367e1c6894e97a72f4c88547c39b3e36723a7c74f0f8538ce2e08fd09c33367468183171b5524c6498807100d625b269ac44d08120f4a692c24d0c3d348619581f08953190422f84a89a2f343c6d7836106ce35aa689c3371fe9343e1b083651ad917262e085c903ea018c28a431186223bc46908315060e3492188cd0f1a2638cc1888e149a270c2418b8e189a1f343c689830b1a2d34867788d21061e34d2778c31906260c3477851e381fe31e238dd1e323e609d412f8c8881bb1904924409f813e400406e871b0ea11d2e3a58753039307a400281c8a2df1bf48b753e18f5e4f7e8259068a37701548dd44558f163dfc22a419d833a06ea923c055248d4a56379916ea047408c26d50a5871e44f415d90a49c37121494a4d3786520bfa693d3d51f12132268ccd371a4e34641848e1a9a4f0c4c1838d269a6f38d469b830d1de54f7662b840b1e354f6e1fc8436a7b3007c00880ce803b007400780cea7af16b489753d58a6614bc26453d3888a11f29e8c015003603c29e7c6470c9a3d329e6c2ff201a04ec0c453cba3d604429d6d3ad1a854c1e98382b505822a529e4cfd905223eba8bcc1cb22f23f5a343c687060111561ee84db0d9a11527cbc1970abe4ea4121860120b614247cb53c782b2416c0dd8131033a425a9e2c19502aa0e4c0dc4a8fa162065c8cf875d151d4f0e026802901f601ca9e0c5930b6e103432585d28e8f16540e383d30ef61d1a9dfcd45049e35aa99bcf95008a3f647eb82910af23c0e054824a9ceb4cdc56a4c8f9cea323a773c3a91eb9116e773845b1e054ef61ad939f87a24e7c1e653bba33e05640a393b49ddb0bf47764635830e063c0a385090a1a056c31a4a7b97422e8c2a942db839629ec16d51438abe450a0eac37705fa075470a539fa73e0ec29dcc87f233d43160a390c49deb13ec77a53b78f1e412c29e53b5832e46fc82c81ba8bb31a8c35085912036176298bd04b0f1e18a498b86e2a7673e9c00981f2a76314dc36353af8076078a028c051053e07a20dfc197037d39d69d78e7504c609946594e75a75e329c1378e74a75f09c413982671949323e9d78c8f191609d473a4c8f84d6323a9d7ce0f192209a471753ad9af608246d244019f1a10029d5c69f064d18063008244a753065c92653a7a54a1b729b1c557093a15a289fc4a326c541ae1c2906a91031274440913e951f3bbc8df814b257514f623381b789ee1b8a0dac1b7036a13e427d853d151e11a289dc7af227534b61988d2ca74b102c1e953a385024b42696c21103dd34a61ac92709a2334a469683151a214e861ad8322a73f0d6c29b815d1ee640743529075149e1f341179241068d4e762fc8ff2a2c3458406f5299871e4a629ccc15d26ef1a941aa92a2a1930654864856aa533412c07a9398a51f1bb4828513b836e06d4278913aa2970b348a54539a6ee1ebc29c5027a04e495a798c5191e61136e28d84daa46b045c94c51d78a6a4a3a301c383246902be30180ae90eb022443a470789021c1a8ded1c123791ce61cd819501ae124439c4aa98bae1b0a39ccaa90e72475a9c6c51f27194e5627b86eaa71b128c06b939ca25314a489452e380d2179c21b51298de21a645275021832a412c07a90208a73035c24893950ad614ec29c84ed036a44a4971508ba1164e329cec3f523ad4e6e2489376a7333dec0db5397894647ea9cac4910ad24ddc3d751038282440a524ca490ad54e4e82586e68e5f0e3c3b7872f20963dea9c8c3530d914e3e1488fd9051944f682580f507463dec89e4c8f84da323a9c6c7af0ad14e2e0118011029929ee0088590926324c40368a7aa713175c3655387a3163d4c36f538589a6134418153838d7e14529c0c3a326ff189437387f11dfb41dc80c903f0a7643721d0c52102a20e8434f8efca6fb14a483f537b8bc210d268ecd1d0fe148ce28c9232a6f3006400f83d701da11da2ecc5d90d894dde3c780f501ae43e60db81b509f243e29bac151036d4dce15d895aa6e3439c7dd531789064c5a9b7d0550ad53c1e783840b1e152ee62578bb8a65b01049964c5f81f6317a9b5c37526d54db612e8e78a6d70abc1de43fd87fa435a9b4c4a70ad548ce3478f308c6b3e142a945c38b8618d21a8c15d06a248ca9b3c2c7059a037a9b2c19501a94d8e0368112a3af1cd407a87930f5e475c23141b18922155c2b287af01ea1e3c0d8513b8a7615920d8c43f01ae06c206ac0d522754d8635891fca02f14240ad9016a6bf18a4570535d832206e296ac55725a94b0624d92c08f43140c3d0535b84b635aa9accd5103f6358a1f7c04707dd07ae0f58066a6af12842b5510da21a36929aac76d0e954d4e8368774a6a301147d7534f982235440fe8d62a69b41547af4c25984a19529a5c20124614d267878fb8a68f01149675345871641aa208c3f509021042851c155073a428a9a1c54f03513ffe0308ffea55f3f94957534180aa00925c7c041014a09fc5c78246a5570aec08951798afa00923eec7dd255645e449a533f832a2aa299ec0a308952a9e2408aa6a67712ec34253399b1630441038d50a66f0b4c4a3533587023daa999c2cd077d4cc61d18adc99cb32a462280fb19c94cbe1698afaa65b09fc54c532b85760b3452e5127849a449a994c5a907d14c7e29a814920064a3c6fb83d5263d)))) (q (q (ReplayFast.packedGroup 6 0x477612691dca5ef015c0be8090a34f049c17a4c77a34e31f463b825f19094b7e69e8d4d04be351294ec4d71b9d49ce0218feb1f720fc26b9cd7324af09c49ad4d739ae6095c6db50098cde40222e8c5b70ba148ce01d9272a3fb00f4879450f8a1e1b0a8f5d1eb1a7a09bc6b551eb84ba09646a24d719ae209746da51a7a34e35cc12e8db6a34f09d41308d6aa26744cc8bdd17b234e09a41298d6aa34f31f41288c76a2f744cc6b28c7904ba35f2899d13322f6495c12893be97132e441278b88a2f744cc6b28d3d2297098c6b55133a2fa444e88991331ae609446db513384d609546b551258d160c12889cd651b0a097c6be510f84c235927b7c0e321cd382e1c793928a7b382c1f544f589ea13cc7b7419183ba1fcc39a879301ae188c29e40d581aa064481d50258fd61cc47bd9024a1f31e4439890f88b3b14cc352835322650f862ce83e1221e0712855c6991ddd41f68928093006e0692814cf0f21792abe55784da9eeb1bd48d34f5b9fce145258bc537162d3be61fa848d08cd3a8e31491129a274f8c52c4bd38dc23dfc9194b1786ba063a58ad1eb22950ef615d83bc962348d40d24b0f832e410a584cf790032007c0784b03a25a03a481c919e95ab01e404293708dc747f431487af20961b8a557c7990f1e2a9a552d07d1ff5288e855816c93970b3408943b788060f7424c8c81155e372a15ac2b5076d16fe2df85e88fbb4f2c2b4453f871a4b52295c7dd0a56288c29f93248fbb272c3ee8b1491834d3456a47dd8a7e2c0c8178b170a56288c7af87bb0eee230429f8b0307760efc1bc8aa527521f7256ac37327dd272e29f8b03139640bc58b8a6b8a4242f409f8373070625d681e8f5b077514ae817852b162d256e0a08f7491830e3456a444b8bfa112a45fc997262114fe96f8357144614ae9308b0e86af0d5c45f88c1151d0d5e1ab89cb209e2c5c290837b161e155c295895b093a457c27d853f233d18d629990e48a7f2c5c587895b0a4204fc8bd452b917e038c460904f162e2c3c56a837b06d22c440738f7902be439c8df43698aae120c4ba4357a5be0d5c58a8b0f06d22c241ee86350ac213244ad849d25ee372a1b4c3570c6a14d42958a2320522b540ac8f7901a22c3c4ad849d0ac22c542ac84cb117e23048068a6b01d202a458884c50c6e10fc3148ea308ca3be41b4853e94d7050c0a3853520723f94896807d098a4a72295c35726822c521abcb0f0c6a256c45f88c102920d5c2958a6b25be158424e8bd323ae344a5e9c95b161213245e9806f18154d0637d9237162d4cf673783c71d2518d645f88c106b618d481bc5370182031c9728075212e40e40ab9036a5cb3e440c752dfa09e2c5a31ac1a9117e23042a785510332066c84b835b0a6e18d295dd31f1c153ace1cc86290dd5396e29984389c3f387c72d81fb1d653a661cc8a5e8be316549d241c98b7217c415381c88ba307a490985d0986b3a642058c349c6f102c71b52579aca35f412b8d3ea40b18949f69344a3f3023c7c1512d82b644b28f9c37f26d543468688566a38b3ea42fc9007048d464e1cc89fc9ceb1344182492b82b206ea3eed3731ce90b1617e8a2285830b0452f42c38fba05bc1618a75059624aa161c2c3058a259a055c0ab01e13ede63c80fb17fd02f67db80bca323065c42388451f0942be0ad805aa02f4cf42a94df584c237d2564ca0f07262b222e1c5150bf6170a7dfc157202d3dde33c82f4952b40bc54a46f78dee4632774c119037538be7179193232239ba717ce071c5e09546fc45bd8a5216f2709c2fd1dd1367e035851d1eee495a689d003215d067e0cf81ba9a230e94181498187864b923efcd110fbe4b7a4b6c3151c25258e185845a92af38741878ee0929f088c7df494182fe00e4115811d25c124c668992ec923f166c1399204921f0a8431541b78f1e412c0db8ffa90230d3c3528344901f00fc95d436f893615a2193c6f1079908e60ca839b238907b66cf81ed12ae26044a7832712c64f941cc890f064e258c83487f1206a3bf448f41ed92ae0c9c4b191f3129e255c1938963072e451c4b686f90d4a0d3c408880f06de250430d82e30dc247e448781510a46495c399899702ea01a4498823903da178c80d86cb0cfa1a14297862d098147e619389630ed71be40d793bc86df0c9c4b18397032a06bc37c836f0ed6406492b93bd121d0db61ca836c92af367c4ab9169121d0db617e836d2195367e193896306b61bc49cf832712c614dc1ad81590316063c01c81591022203c9dd8f7902863a549a0497f8fd61fb43f987690ec61ddc1b593eb064125d6314843f23f2480a193d02f12ea255c1c4832692eb25d43dd87771b3e3daa4bad3f1205e25fc2b386a50a42243c1aa851f12da4a3c4c08569093625d29f8d02f12fe155c4ba5353a6a60ef2836c4ef20d9415e29090570acd4fbe1c183baa7db4e4c3b753eb852e0ee29f4c06503e54f9e15e837f07794f96827897ea7c74edc3d7472f8ede1cbc825936f89de1b92193c97f12ea155c4ab869f26de243c29081530ace1ebc3dd875f20961ddc19386e9077e0a844a7536f92ea155c1d9905f123e4c961d490b08d8f0e0c99290ca8b7b1b6c36286c70b7a435a924c6f106b63c128f9d035123d442e2b890caa193432481087ae9feb14849b783ba9eb713ec8564ef1a726) (q (ReplayFast.packedGroup 6 0x4922343c6f906b6384a18dc6f91a52058c1d28687136a20848cf8883237e04fc8c189bf007e45fc2aa85190dc21b7434793470da20c6c12589a305c60a3a343c37b074a058c37c8727100620044a386870d3e467c0cb81ed1dde3d948df813f230600343b0917f17a51c9e29083a502c61be46948885112622545288687233e065c0358ad11dde46fc09f91830aaa00348bf816d0dc244d439348858a421a7c0a9888520f6467a442c37b0e4b1c943af8f6491071a1c43cc3d51fbd07564c086f903aa11964e0835b07a107561d28ad30d3e058c4a889811152229c37c837b1eca1d94395928906b2297403587e10d0e2bda0b1c1d502c60e941bd904f14962b4a0eac16308ca40bc4e0416388ca21e4410882303aa0e940cb81632752467c0d48463201a43044dd8eed21f6120c4de487983aa0dec52546878a5244620b1c2e705c2058a0eac3a5112a224c23286f110f2065c071919f1f2e07548de86871dde3bec566813709064af45674879874a21e41ac93a914a21bc4546935b258d21e637892750d8a0f445d2894f0df70c043bc446582b211941ad915d0b1e21fa232c3a5112607440ac835b0a6e1194772818f023e3de2232c1592132220c37d846515d22bcc2408af088cb220c0ac909908ca0bb443c8ae5091e2baa43cc4a109122bd2232c1592132220c232888508fe0e949e3888710f204cc04488990912058c5674899874a058c5654887822e3dc2442c8990912227a441c159257921e623f815921320b84099812f0112039c43c88831c4a221444d84811139221629b815910fe062a441c2e101ce05645799337240121e684c887915ca12545764879a132120c2448ae288d346dc7eb44659136122445041d5874a224c44a93f682c7118c232816303a2072c0ea886488cb118c2be801110ce0784011858d1a2207520b1d3b9032e058c00690eb1ddd058e8cf819701c643a47d7831d08c6460c806816304860ddc17e8e151cf632341278ee91d59118e232846302de40bc0cb9035233e06a406380c1135a2f6434f88790a2205642348163111e220c40e8557093614848af44698c7a40bc2c2858907b22244319928708d121e634f902f1ef24af4068902902d6221c43c8e1b110a4ee243cc88f11064b5443c5029a05e11a482d8e1b15852f668178aa310f621f49dc8fe7257a11a24d6c37b072a3d7443d887d02c5118e1c1846508c62f62234d05b0aae11a494189ac88d3126c290916923aa2a7c3d781b78c4606da231d02908d20ecc1d481bf01a2039c231905b9356292c54e446982ca3de495e80d108c62aec4d58373091e3fd2231c49b08c611a44d65029876642c41d481590abe4ddc80e926510fd2f6681783730c7a2a54984909b20d12a4615e8ef092eb14844ba48899ef605c2232c465152240bc34f839521961fb43b18889111e22449dc8bd8911345a44439029110622149dc89aa910f221c44493b9135940a62ab90cb0fe241dc24185689523119407381bf06f62a425eccf6513610fb637683ec95234af40af815901c646fc525881f103a439a525ca4b2195167634f8f6488cb40bc2328aa310fa21ec2958a9d2772269429092c90f5e167454f84b501ce43ec0df82ed0751167698b8a8c88d30dcc7fa44658abe40bc0b290351ef23d7495e816f01a20dec5488ac7157e2a5456186ed0c521a949a692030fde1e4c92b846508d22ae423f83f30a6617842ce851508724c1c08e8bd8952305947ae837b257a416c071936f110622145488abb2052480c55e914d0fe14dbe0b28f5d06f63de4068903502de4af482d80e308c6221c444902911822b02231c48308c61e3c3c987af0fde4dbc8ea4463887e120c2ab846309da13dc8af53f7a18246fa553c7ef0f262a9a45fc8bf02e942760a8909ca04701b481153f588fe44229f9c7ed0ec63d960a98f64a08b382c82250d98a621bf4819506f87ba41ba0dad02121b10646311819101ae06d28e5cf79037e05941d44a478a46291a7ead1cb231110067ea8400a7371aa48ba86a127614e360ae87cd068d44ee06b938d273644ea9f8c6a30baa1b2a9f5d3eb0ec1421e6c690871b394fbe18283449103155c44045f1805e17c20b4c019004605a495453eb9efe3cc2772c2fd1dc934ee69d82091abd4f961038d3aa7c7134c266854b1ddd4efe198924ea1e300e40a650238282408a588c1591ef2065c588818887db14a47ef8699217a1b0c2d190f102960fb29dac521274b054c859539f80d61f8288ccfdf0d32305c88c4183830605ec28a5373895a3aba9b8c9a502aa26129b5c197237e4ed401f81a6a1eb127487a52d7834e15440cc92d6a6b7077c7e786e0a69b10fc55f5257954e2afa848c44f240d41961be90649f630bf48484e539f6212247294fb19572120c559465f8be6197c30f4747a4ae1d1c30392de8fc7168c89747478e8e3ec412f8607049a31dc3f18db0a683145419c93009f4316dc7d052138b6a174c3de87c5054e071a7d0c5d324263e82304c2050c11485633c8d508e8f3ec412a825f24ae181c12692df18ee35f4020934103f20884111820f180a36d46ac8609054a33340508119019d18262db840b005e16643a381c70c1248529a0c60724ae4d0496f5345849a3eba7d8d2570c0e093469e8d6918ee35ac020826b1f6235929a0c24d23c231da988c24d1f15) (ReplayFast.packedGroup 6 0x13d429b837d074a007c00c811f101222c4932879f108e03bc5bd411f89ea14dc81783a50b12007c2c28019023e064429c92650d4a1e7c0c680ef049618ec31884c70b1e47b42448491091e25c2318c08f0bce49e22c7cbe916fa2f1c31182a912a514e61bd835b074a00442c48023003e161400c88bd100a1244275852b0a724a440ac81630c6247e40788623110913ae37c8d288323047c27a902f074a0044011801f003213ac45e88050922163c7b0819111664a441cd913a8b1f0e9481784f5023e13ac45e880509220d6c00885890046007c2c280190a56228494881590c6247e431184c71ba913ae1ad858d004613aa0c6c6f91401047e1ad84f50b1a008c08f8191031a13ae0ae86a527dd064600f801902b21c9a0c6c805074a0044011801f003203bc948926701ae339a08fc1910df20d6c27a902f074a0044011801f00320dec0c688bd100a124408f851302b24144948913b1165047e27a8191031a201481788bd06f60d6c29b83a50022008c00f80190b1e025421888b509d64a440cb811e89d7155c21f8491032a035c87c81b109d61e8a2c7c35b1ee1063637c835b0a6e00442c2801902ba1a948a38a4f012a07cc9c6818c832313d429b902f074a163c47f8815117a124c3cf889f10b60dec0c8458f86b613d429b83a50022008c00f80190b1e227c295886b100a124c16888a12522056422481c100d2034431193b7262922868988538913f0d6c2c4858d0b0a15f40ae86a524760d222c7c37b074a00442c48023003e161400c858f0a56201424985392522058c31880f10c460364669458f86b6163401185850032057435281f3254113d6817837d074a163c27a473587aa3f7c42944f587aa234c7ef88cf0aaa13d44628c13119214be94188d489eb234c1ea8fdf119e155427a904b0a5e417c423452f8a6e1e7c86588b089eb234c2449219119d047e00f801902b211240dd811f01e1119e0ee87f30e6a1e4c311839b272a119a1bed02f0a5e0df445083a5113e204421f81950ab213d244fc8a111d914be450852f113e40bc41946f7859e0ee21bec3a51142216c297881b0dee217c00c801f0022008c2ad926525220df41d985890b0a18c41d586231b8922861d288a311420f544558fdf10a63d7c3d7904b116e217c465c383220122de0088023003e006437690cb252249941aa8bde91570e041d290c920be123c93585550f09228629788a310360e0445090c8914714bc1d283d51fbe227c4178383114229643d7904b2406208a450c3a5091e49ac41a489f8abe0ecc449d26526491e161ea8fdf11f510463c284108e130f547ef88ef0e1223a2443c3d51fbe205c0f68709a4d606ca27ac383204a13d43d14707897610c2297c383210a0e941ea8fdf0e0e214c297885b1ebe1ebc8259203107d14be1c180110046007c00c852f14964a42297c6ef07aa3f7c429816b0022008c297814d028234e41998d2e8e0f0f547ef8383074a40bc72587070fe61eec90190cb22021c2442888bd11c214cc3cf485187aa3f7c7af88510ad51c261ea8fdf205e392c1d28709091215aa384d02f11511c1e38483a507aa3f7c1c188870e0e224c46e8f5f0f5e412c901889a91270f547ef83a5205e392c8a18383091215ac3d7904b0dce480c8808f7b0c42224c45686ed02ea01c4036886710060d4c17585e3220e1b5c33e489387060f547ef902f1c9612242b587af20963dec86588930dda05d41ea807110d6178c44cd16b1bb91c1e4438777074a40bc4708899113e13ec45483830e0e23b244fc70907aa3f7c8178e4b02e92266817806d102a4ea444891f31151221e38483d51fbe40bc72583830a661e7c4438a4b1179221e1ea8fdf07060e9444388930fe241dc7af856b091e23ea449d0cb220214aa443c53307aa0f5c93585e10ad610dc3d7806920963dec0ba4885898e33da428d26b11f520461ea8fdf11f10e9681783a48a5f1a9429743a5874a232c4798879118223c2393c0f1038114be2ad852f25510e9639388b70b1a008c182888510a20e940b28810910b21e4478902f246e23ca410c229275d1c9e393904f11e51c9e43c85611042145c3934821a4d623d424d88e4900335cc96f479f8d4a157c0b292a88b1f0d6c2c7472791e2296447946fd8a92150c28a460b8bda166c3058fab2415119611292ce83ab188495b416382c60e9437885290d3242f47ef83d5008e1b6c60b86e10d9e3d440ea90d70d461b0c2eb90f283ab072c3bc4163a09e07540b18afb15f214640ea83a50a561a7c45688ab06f6065c8cf81a9027e419c4e18153229d058e2328163074a1c9c1e283c306b21bf44a3879f14a11bf60b1837b1002432c3f89077032e467c37e81a89003292c1ad89048e4f0e940b1837b0e4e200c4008947149624140cb919f20ce06a2395c6f11b791c9e1d28197233e06a409f900d0dfa1ebc3d8904b1efe432c5688f310d1e1bc41e887790d8a1b84143894e8dfb129c7ac8a59114a228c83389be88cb413c0b183a506f62b4c4c0895115ee1a7c37884650de22b4c7b283d10eca0d64395939f14b90c6e6b88c8283ab07548b7819706351a1e07e8bee8637075437e831b03761414819431b82c64f440ea86fd21b2476c777406f80de26640368a5480df01ac03789b883ab075418d86f906b60f44171902b074a4e6c3438a8d06ee))) (q (q (ReplayFast.packedGroup 6 0x1452199c3330a2929562d282230bd11c6e38d8c808e9f16dc3a74a4f8fbe1aa422d4a4b9a2e363a522cf131de60d9c74948bba73222ea4e5c3011de5085610a82f6937f1adc6de49bd80be471a4dac4d31ce926b61c183bb207a41b43ba497d884a31024bac5811fa125c64b88209040e2d9a4b8cb59041a2eda4b1c54b035113fe28484ff031d255e11381e280a316dc02848db807a2e9a456c59703fe16dc2e948a98806025a452c2a1269522760bf90f091370cc492148978a9606aa44ac671099112a6081844d0951219e2dc92250c574d54315483f84a232ca41ec83d221e326412f8ca4907b329c73b825d1d85208e411826504da094c7004823904632441278ca0904709541338c8890074d8c9cb8b388f2f15dc2bc86328e3b128c2538b3c8de713342a946d38032007c0764531a5321eba27ac4f5093e126c4b744f592d2129c59d44738aba141c239855289574fb41df445b8956255c22d44ab92c613d2254c8f308123ed43cb84a88913122415d932e8913254415e898288630e3c90241b181ae06c421884ad113622741ea8fdf114a0f743768dce886312ac45481b10a6206c444e83d51fbe1bb421888a509123cea298c89d092a10c444d44b1a52a035a255c0d7036212c41ea931b0de615b444e88a511360f7479d84992346200a0d8c1b10956413c44b44ab81ae06c41eb83d90b12161431984750956226c44e88db1006006400f88e501da0f5400885311046024c0369143181230441ee88a50da64a02298c83d0e3a412c0d888db0032007c47280ed01ae15740ac853125521a7484090b0907b06c446d88ad12e2035c1eb83d90b121614319847508fe200c00c801f11ca03b40688111016646fa318c40b18cd06c60d8883f1152498444e41b18362035c07388e48363035c1ec858907ae16140d884c924f906fe00f8019037d06c600f8019036206fe07688e48363200c45481b126c622720d8c8ad100606fc168886711520f541eb87b3132e14cc2f386310f3e10dc411889500d206c20dfc803107a22b400f801911ca03b429988a9094e0f541eb8163206a06fc858889501a2208c7ac87b30f76265c39193b502264b8c433487982c642c241ec8a9100622b425383d5107a21e47ac8a59104637dc45248798a66205c44b8803115a0f541eb801f00321eec3bb872311ca034407681130f3e01a494584372176179c433483d9152200c44b8817115a129c44d886b0f761c8c43c88a50aaa2394401801f003203440768113107a44fc03488671046056458b41c181a2070240bc81711aa225c15f8808902f25c445682bb102d25c615e82d3100525b633491a88e5f0e3c397409f8552027a4a9c3831591251e1c090c891071bb444148f58aae43d21f0c03507c123ce2cc8d3481ef155c07b431d8aae0c72478c11725f1086e10d9258910b0f6444248e5a4f6035a46dd27f01ad119601d8464916f0a1493448b5851647ba459c2bb056205ba455cfd10b023fca451c523224122862a292fe913f148495f488782aa46ca229c55908a522169bc80d690d7147c9ab48518a4242da191c6a30b820c8a41ecb1514891e8e24c84a50c190a8e0218baf054643ca3acc59b1e9d1ce671182051bd5120e241897c8e4f476448889e9093e277a38dcdd308a2372a384c59b24151ac629a808703110b563ac82d48c7735646be82a11b71163e6f28dd90c82378a224c35b0a6e112229cc629071a1ba2297c4830aae13bc27b85650d623fea263d1fb1c161eba244c3dd1135119e29984368797407c1ae8b10874b01ac4e5437d82a2367a1abc463064f0ddc71742db86e60a661c189748363148488b411fa06a0d5a07bc5191f01036e6d78d0f1b21035e011902f023e004406b881109aa053408f902f106614748cf885b032a0e6c4ad40d7874a036c08f83d50022008c7ef814d01ae20bc28c85550e72467c40d40d78a42036c08f802300220f547ef814d074a12441be80f7233e214c0ca839b267e054406b81b108ce1c2207bc5210922155439c910301ee1a3c8a188470de21b6a07bc4910aaa440c34780230b1a0c1407b92a5062245f437088c90dda14ba07bc6f10dc24a948be831081b7047c817837d074a036c46988271012148407b8847053222c434f839511a60e944648557232a235438388db064d0a6646981650f3e14cc46283f509123d747bc837b01a23a8c44b40f7823e0df406d8827205e0a6446940db81b60b6c07b883f206a225207bd16901ed0c9e2ab915e863b156440842db81ee036c81788a905330e6c0ca852121ba03d40ee87af0fe60e94880885081ef036c08f882281b70b6c2c285890c76007c1d2811f00320c7407b8629063a162400f824b1aea334c11e80db053220f41708d86863b065c1ea80231fbe3bba16dc31d05b61fea18ed02f102a047c3fb8399032a4dfc0a8888685b740d408f87f707320e94402869f27e63aca0c8d26f0e35047e0c8811f064e131c1ad80230b1a0c7418182db10420bf427a42db8b1216140c8811f064e131c1ad80230b1a0c7418185370afa112417e84f505b60f2a27ac45b12da255a263c35b0046163418e83030d66384a193c191064e144c37893a0864f064427a811f06b60c7458483b1064d064608f84f5205e0df41d283d511a62024248869f072a37dc46785191855063668e90ca823f) (ReplayFast.packedGroup 6 0xaec57c478387121e0a2b8c39f0ae241aa1a2c6a50a521334498834489df40f41dd84fb09de42b229fc629154e480a297c6290a5e14fa498c34b06a624c2609c47701ad06d61c781b486932eec1a4447981a211e2139c27318f91cde0ac855f21c603ac39b8024976b17845da4c098bc214cc5da4bf586a6441a5ebc38324ed063e0ad8075031d1cde39b90ae977714547c693e8974b103c4824a9193ba270a37bd10b0ded145e28b8f5e881f18941c68a9087eb0fd4240840e8bb70b7c2ed4b7d8b5210d25a8cd051b62135c6dd4b4f9aa6360c1028bfe96930a3c3418290964b0a3c98182908803455c2004b0b8576285a18fcee11cb20c7c77f47378a9606ea1c3c3870e6d19562e7865481d7438c07580248bb718642ed86848c0b036477c4445888a1812045c53501164c9a0eac0d103a92bd66f18289190d2bbe0ad818e95d719346e84abd932e4e9251ac19507362bd2278d0210f5e4da427884ef214127761bf83bc8ebf0d5435293b0870b0e140f393330ede1dd43af90772152159a160c2af0581267e6558249149923a623e80d691cf123c9db44eda7c23d620bac52120921e0c0a987ed0fe2265c83b8175021a15aa224c44909da2c92224c99f146a2af44ee8aab02b223a4473919f27724dac74a903900aa112255ec99f146a40d4585919f027e054c1ca869f205e2d3c290914e933f267c3818b0b15030d3429b86f10d4a3dcc36583d1045e292a531d0111ee5267e8178b4f13ba05cc399899702a214844cf8b51044e13ac0f690b31501267e0b981dd0fe6298a401c3a30c4a4e4a2a3d055202913b61b9854716922af40f68863161640bc5a78491133e28d40b2838315d63de42b58aef01a213b47514547a05e2d3c4318b0b157a07b41c18aeb1006267c51a816515de0aec77886210c4a14cc3528b5121ca151c9b94aeb8f761ddc1de8aee957b267c51a838310c62c2c9d48165157a4af457782af169218a42554a63a0762bba4cfc38f0f13408484f4783a1b64122283c1ff184d11ce1cd910081570184283855308e602aa341c04103c5098665b8f2d04c23a4a25ed01b0dc111660e581d106210bb629090d0844f089c16cc35b21290a7e063808b0a6a1e0c98f92b0844f2eec37a8bd7044e0104128d2d123121b82113c22708b20bb469f4051853e0142113c227174a116469e42278dea089c5eb8b7d1812304c22c82511a89014616c805088b3089c5d286f516fa2f5c6048c1308b2093c8a54459844e0bb45d286f516fa2f5c6048c131936165c19386170c0e02cc31e80f9185e2fd4615802d0d0611fc25e84bb096a44bc1e7837b0f12102c62084588f133af412b8e7288b329f453c899f14ee298c21f855702a611643c4875f27551a0e1768ba50dea2df41138bd71812304c5fa8c2b005a326c6178597064e185c31e80f90d06319c620924f15d5319e201840d081644bc7654c41809e16dc8d64bf58dea2df45d282ed193630bc19386170c7a049408b83d1079e1a0c9df8aeb1aca165c12b8ce317ea3e842018407225e3af2617c2ed03fe082c5759243185730fc12b8c2e98270bb406f8c2b18823b640ff820b1cae304c6224c4185da082410381fb18d6304c7354c2b85da391c708820d0406308c6f98c13824a0164870868298131bd41ac909297af2df48df92c2907f140428185ca84a7094c763936d19510d5e1ec883e84a7094c74982691945089e37a82ed06ae2f5c92883d1044e04ca5ebcbd721292fd6744824f1d7d2f5e1768ba50dea29345eb4be997d22fd412b82631ac92fd669f82511a792fa66a28d6b049e35f2526ce03149a4c347634a4d949a09447084bd78dea2df4176835901be2dec5eb933897bf0f5c1ec847501ad0d5e5ef82ed0dea0f4411383cf0cda2e945be83570761089e113925c97bf19b437a8c4297b302941248bd388761b725d2cbbb0dea2f4c5d2450f8a02143a5e9cbbb0c2209245e3c247015a06a25ddc6f51be12ede00592ce974f1f3c5d2c6010db91a0634085bb0d091a5636786950db52ad67298ac31576125455a4aeb95d6393c1278e5095d7098c12b8e4c907f0f5c57580d684a7094c1288cb6907b20f45d28ba704a620fa5d3cba51d1a09a46504ba584d609b412a8c9c96fb0d3c84a4b7ba6b2362a575c4b508ed176629b93f1203617649d8482390462baa122cf8b16f5079612282430af207925bdcfd520f119662f986591ff92bae5758b7b04e637d25bdcc8b04b632625b3c5d5203516be2d7913888a710fc2294b599b5e0c546e34b3d9aae36940ff8d429677129c8a48f589673129c9e58f588caf129c32b4b15a3b646340a64a4b9672292c54287cd1629292e5258b399b3a363484383090616340c9a38daa8f2b03a43ca4b159b3a350c1898d02950b36747698daa926b2a1449a849b125d2a16253849d1509292e5258e191f6600349674a4b808a1aa42bd8fd681b7036c68b8a4b06c6359a588c3071b352c2675b82071c452bd623a84770c4203449ae86ea95db1ebc9b141bd82c606f2160c2c905812bae4118e0f1cee09646534ae38c8219246c2495387060e5e4a98391072e28621e5c53707952b4e2cc803307a51eb631f87ac95a32b44082810d17e92b465ff810319912b3e6c08c0b020e3202566c59704163d3a565c57717751a36348868c8e8b00a43a24ac98a52)) (q (ReplayFast.packedGroup 6 0x36d2234ced308d10e4e34f8392976f2c941258bb71cb93a5e74b8ef686e31d843b48370957b432c55e87ec9a133d847e98bfb041a352a67fccff040634227f1c51d09b9160e0f881ef0b063f827edc5571fb527ae4f5885095db44f45764fdb893a43b27eac20317f93f4e7b08209040e3032775ce29061a3baa588cdbd25ae35447a88b109f93027c3754c9b99361eca612cc250acd326664c8f049f630b447d84fc786ba17627dfc5850b1218cc5ef4fb786aa1a949474fb1857e294a20fc6ad083d3eae8be93030dc13b4631f8ed09eb74cdc0954cab8d4643f25ecca4d17b232aa317c06b05a22cea316c069167512f6317862d09793b962f0933a836f12140db4e5587063d6a1e9c64507a5229610088a4883b086420e4d9183fe364268bc2eb1a2d367e1278d9e9ae7146c85c4175871205d24bed2eb12f9122e2458ee489eb03e427a455389a6154a67bc5931ae507ae0b381ea822f045c67b468d8d9e1a32174c0df05d205ba37bc3830ded31061028c40853f395414f45d98dda1762055c50b01551d1610287449f430dcc8324d29a0d22a32521ca4321950d461ca839b144108e611c82fb06a234a24a2c94513453e5e2488b229f1709348cb4a0f8706283a358c519247103ae0ac90ef0d6203aa5fcc4a3093a2c623a3c7471bc52fce5fc8bf2985b07fc6164f819a1a4a746f340bba546488405d4ee1832e3b8400c907c9dc3065c83e8ee10012005c02a8df488e706542394f6197fe360c1058d3e941f0e6c5074f5ba626246a7a7d331145532461cd898a97732ee4648478186aa1e02798cf7307513cb63ca8e2286670cd41994f258ab23df2507c399141d39661578904966f44f43b789dc925b127449643399cb22cda19bc33706713c7e0a091109df7120c4c14ef9890e12745964ef1822e46ea776c2831d953b968ff8b4716a612045aa45538332154a09dc13b05fd2cde78e8c4f08163c52245cb37091506760af819c98270f5c1ec8c129dc3004c8ac4ed3801a0bfa765c0a5211d3b0e14b81c68a0314042e54ebba3d631f2725c49d14dd37c66f88e07187e082c7604dc59b8a392c61f4eb78b8a4eca677ccef04aa3382725ce4b1d7d02fe05f8d7c9d673a2475d8cae99171c248ce8c8a9d47100c264405b80ae016a0f4c00103d13a360278e189cef301463e81091b6517f62dd86370c661e5c2fe911b1fa539d67308e89054e3c8227ac4a509e939ce17880cb05ed01c6718825b1d1d01be03780711209396672c8f17081a313272cc40708123142727c499093a29f2629ce4f1e49306e60d8c5304b630c20bdc13702f605325d9cbb301424bcc0678e53807e467a726ce4d1e3d393e716825b1d152b262668ac89c9b3a2412d8e2a9c97040c6714e2f8b763f6a70dc5331c36012429993db0076386a711c55f1eb5386e96790a69beb3f9c7bc41c39fce070a6e2cdc5189e04145fb40bf9bea333205dc161068d000e05d8003017d0e4e0aa83929c3300a40394e0f8216302a705c1990299380e04a80970a6e42ba700c5ed10cd1d363808dea8d8704346d945018a021b0a0e4c74d0391229645282a11f9137d60808c04883b016401b8125083937c66f88c1b041a38b26f8c209040e3142261c45d0806130a6f5c2a1243d16e62da85b91cc5371e2018fea9b8b04340808cea8c5703e407642598b7218ac91840dd84b203723abc5ff0f8d0f4e2068c8881bb00c47f1403581ba00d43ab83d29b5f1ef43df87c50ef607a400083d2843b08740f9497980b208744bc4741805a1d0456640518ca201426cfc209052e36462cb85b7115a1ef43df87c50e7a07a40008f4e9757197427443398672145220ed2f7012a1074216934092f300dc0928baa92d325a438ec49d0e39120e24189789b1f0a5c2db85d30f561d2a6c6c6ff114935d64529355121d35ce31f92269ae307fc456919d123d359e2d58287246502f601980bd07a534f612692d092d325a424d92b29a7305fc0d64d3590c206a24b4c979094225a2697c5a9225d34b60fc8e329a534d9c99189429a3b14748634d17811a418c2f291b89a231f147e34d0f849a033a67bc03725c1252e9ee8f288917122c5a084971695249e24b89768ecf18943b34071929601c44934ce79482334e381852a996717e40579007049532a61cd8383145d174632685930ba1329e3a38e7c88e74c2c3f58472993701b429190d3132e326a650c7471b6d09961328d4484e736dc1398d4495e7093417a47678c462bca154c2a90dcd0e7e34f839f0ece428a64ed0f70c6d2b6e64e86250c462b6a64ed35f165d326e88f8a4693971a544e54c99878a0f1c7584c9182c24b2a646c0d701ce0d5c4724aa5899a4b9c953851491cf188c4734479887a11e229cc5390c522a92487c5b9121d06060bf818088f72f7c23d44a9805e12a24b6c12112d9322e10293c0959b00b45664ad388a22b4a346c6a10d1923ce01788f292ff017c69644558ab211521c9c3931f610ede26a83b687230e444bf45bd8d3216f2644c2052425256e28e895a98cf14347df48a18dda4ef20c0c18111411eb62da87ac8d0f459c7db81010d0d2c2e1698b0a985f3f9421c486788be0aac4334bf981fa2fe2302c6290c0930ae9b08aa7887e2a9a613c2d3036923a61eb83d911d12be606b84b517bd068e0a881a2954f120488a493185a6) (ReplayFast.packedGroup 6 0x15542a38566831705048d2408b8472022a04bc555207e1ecc4cb814110a1022e0459035012e039c28c855514060eec48a83fd1416129c2b287b11efe062c4c280e70aaa14642b287b3132e0504881915b0d1e3fdc06f418b81ce14642aa834d02ba14d47c1818b010e04fc12843fd811640d404b914714050eee045903507761fc483b80e70a32089c50591d314090eee0459035044e4504505437d8d3e0eea045c37d01150eee0aa8195263228d21bec51701cd094612884dc8117022c073852b1ebe025c54d84d50f5e412c546839924061b9c54f8621095a1be429985e1176a19ec46d902c8117039c28c855501160df449b84a70aca1ebc8258d2886fb022c11c846313fd022e34f809701ce14642aa90cb072a1fc48af9077094e126c247893d1576039c2aa84d5156640fc4d590c50115025e1be80e70aaa025c2b187af2096432c694437da06a039c2aa80970ac61ebc9ef89fd047348dc0734097880608e41be83bb0df213ac06f809707fa240c7e28c1087fb24ec60843bb844e08e21bec2390ed6039c2aa837d0776065c8308aab10f2118c3fe87ff126e1a7c371893f225a03a481c902a8777089c48a437d914203e49dd42e9976646fa128c35b0d1e1bc4540825107f908e607385190aaa08e45058a43023d08e682f80e7a05e039c4d8823922d22a8a11cc37d01cf08e44a1888f11220ba40cb9071155647dc55f8ab901a2039c0758ac3156a10fc55384550f210ba617482391286223c4488a6305d208e44a1888f11224044551853708624f340b783a71f410ba611c8943111e22440d680c1018e14dc8fa888f112208e44a181ad0182468484b423984722a8c174816f056b0dcc431423984722824174816f06fa0dcc352901d1ee6050c0a385370706223c4488737152a2b0c90187ef0fe61e4c3bb8605056a458455c437d85d205bc1be83bb141108e6174816f06fa06bc07c86a506e608e40da42e9886216f481a82e9141116f6551843122d226c2218c35b15021bc477b8e1315450eee81a816f077626c41e8c38306e613bc09f8141077b42f407543bb86aa36b454a83730dda103c563437da10a26c2174c9b107760d3c0758a9507360ecc37883d1226e40ec563909505d20df44a143bb877644a40b743bb8d4a22441f68ac708622a52190c3d50de2305c2de42b7892214849db900481c7038c8de40eb81d640bc56240eb8fb2281c075846303d903ae07589af0fb2281c15b816f206a45a455042b7856e0dfc54942b781d626bc15b877520ee3d5422442b786e60ef454940eb8fb2281c55590b101a20dec190816f103207b441b8ab701d62b0424882b707760c841b9816e856f1dbc3ba878f20ee4512075c535103207b43ec8a0702b242c4555888d111644b40748a932072062c0c480eb011e0ca406f82ef24960adc5504837864205bc40c81ed0fb2281c858837b272e1eec3bb8a9311660efa40cc7d9140e2aac068888d111641c40738ab7089207546158ac086431f6450390b106f6056481a88791542432c17e87ed0fde1d8c3c98819156e20dc06f81e7064120de1ac91f89033222c44687d9140e118c0f68879155618145818ac08fb3075482f4765855a1d9432442c18fb20b0406f406580ca0cda3fccc6b03fa39aa3f3cbbf17da082c5b647e182fe069a322c6451d9a3b543208ed68c8b1f8432586451db51f867688ece8c933d04324864f1e8d1d9632386511e891d863b0827104de32123b0cc7504ea353239ac73504c609c46c247359a7e09ac6a6472798f231f41318c748e4b35ec1068c028cab47ac8f38eba85730ae432a44f589ea25a44b7892713051c7686b91c880a7014c37883d113020f3227ac71d09e91b4e0a8915289eb13d45a3849916a516fe066930e8b3b2724821443d99ca2fcc080810718e5107e3258ec087fb116c80687de86e301fc969407b80f62bba1a8c3d707b2035c36992fc85c714cc65542e18d4614cc9c4416997962f245dd40ab883e16fa029c05305c2032c6a0924d03320d6c1ac86f1251a1a648788f5a80a7014c8df8e95019a0d6c9f1816906b6065c8cf86990d761aac34b8eef271600846fa8e2327a20ff4055416986b2014c81a86f1237e3bdc7d5877880a70d6c02982e30dea186c7ba89f50dc21b441a78359209e1ae435d86ab164a1a1433e8169039e12f480d926d1c3613020eac5570aaa1122029c35b069e0d6482786f100a6075426a85290d323f7c85e86950e6a1b8460b80471fd605cc42b8819106e1fe442688f5108107560ea899313f224845108a3d06a201ac34f87250fc107560ea8f6106e227bc50e8a1f00d6155c176c14105d90dc62908a43157a15544fb41d5931a1c9c4ca89911312155c3f3405386b21bc4827834f06b6093402986991fbe42f43a4900d0ef105ce30a8f67124a2aa2029c05306e20e6c0ca81d502e61ccc3b1895b0b3a2c4a0eac195073627a44ef89e71312055434f82fd064a1d843b2876326164a5c80c87ed13c610f49e281d50dd50dc62788cd280a707b41cd84cb1fa625dc4888959032a054428e869f06e23d943b087650ec64c2c80c87a50fda4f140298fc89fa70e6c28c8555032a256c393891322e226227b0d169123127260a490031ec10dc617e869f06e23d924c4c9c9131213c44834f61a3ae3e1277bd00d23420bfa769cdb30ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x14840ea85670f761c8c3d7904b019e004400c808b05ea024c2c4801f093a0c8446e806d0dda092c0d88c3b07060aa49554321918203b217ac0d707aa3022076c2f5031a148404580ed019e0f542c4801f1012211c7ef81b1119e232424e92b504961ebc3d983992096434c19086210dd613dc34f88b10f3e14cc83788c48643202429092b50f761c8c06b83d500220f6400c88e926e6034404988c500da0f7489f8c330536319217ac18d0a4203b4149880911924b1495a42938a420e3c77e87f10dce18845ef88e908fe0344298856a831b033c3fb80ed104e06c415d83d51fbe40bc41788330706044e28c855506e64d4a045c0cf07aa022c41a8fdf205e20bc4198f5f01bf1ebc82590690361022e817808a817b101c62e408b811602f447f80df093a23ba06fc0bd0f0a02f447f80ed11aa0bd42aa8a590f5e03d4839885f0f3e063429540bd81da205c045834f064214749b487bb0e4615542538293049a0d441d08621184a164c06f81150226034404d8c130992100c1dd80bd1e3d0eee2288f1e81bf022c1a784a7064214742aa83a10c4230942e6835126d21eec39182f507aa01a40368f891a4e235c60980d1022202cc06f43a186a2022c1a783210a3a4da43dd8723094e0bd41ea8bdf11d213240688b3b0c5e044403480b31f12179c43980df88a2037c888435181160d3c190851d26d21ed43eb84a707aa195c32985cd0c422f7c4748d2701a218b21a7c08b01da234c169834f0f0622f21a7c0ed11a60bd43cf908510b50c86408808b05ea03b429093690f5e412c07a83d51fbe233c83988530f3e412445c408b85ea0f5440a83210a423d7c3d989971a3a022c3fd879f10090c867ef81ec85eb14a429982f502a707b40a0815285eb033c00880190a66024c29483d505ea23fc47d88e3094601b49ea8c6111dd0bd60678011003214cc049852905ea237403684a50992302a17ac2f50d6a1aec6d642f5819e14a49c583d51f021afc6818dab09ae3682149c5890afa187c07693d905ea0044011801f0032498c0c84233848e014c02b80110afa3f0c41140ed80a64f6406783d51fbe4e2c0d640cf802216242be80cf01da014c02b8fc30de22f1c8f440ed81ae15749329325019e035c1ec858907ae007c2c2801901da2214125847d0c6619a432e8190837f162400f824701d5064641e829100ad05c66a382571ad905be34f88bc82a307542b440cf82a2033c1a881be819f004400f80cf00a6035c2ae889282a720340f688151562202a0a8c01f0022033c29b80d70aba49941ea84cf00460f5c00c8151176a05c48bc809502de054c442417181ae14dc1ea801f0022033c0a88bb5231a37dc029855d24ca161400c81f703620d742f182df046645f48e683a915561f0c40488d3108e22c446486b1110105be06b853707aa007c00880cf02a22ed48c680530b0a00642ae926503ee133c01183d722f202540b7815382b2054c28a86ab0f4105be00c8011012a11fc06b83d907ae007c076847d0c4219a433087b910de21dc41c84c710e1054e2c68023060636620a8c05301ae15749329325037d03ae149819100ad039e9eb81ac81bf04fc0d6408b82a643fa02bc16f011603ac894805702de05c41dd80e706b60d644d2937101be41044a240e781161594075405782de022c075817100ae039c1d08151225224da0a8c17101ce0e840a8834f0642037c7ed8a9c864305c407383a110f605bc04580eb06b20c847ef434f82de022c89480ea82df05c4073816f071e18120b8c08b01d60eec0b890df130905c61dd8057122a022c07580e702e2280c03684a3272e1ecc8698997114505c61dd8a050776039c02b89151eaa1ecc4cb8171027e456c06f889f13fe151c7fb42fb8d523662122d1c12575015e02b817181160ef202bc08b01d6052409f83bb01ce09140a780570a420bec0b889970f6611542b342fb811603ac0a4824507da015e28883bb011603ac0738985103e20748de816700ae26944d585570e52422c28f847f093626a44d985e11cb5091623183fd011603ac0a484eb07a20d3c4d2888705f614a41228d990d6e1a4c588434f81ce0d3c302c16f0b7b1cbc7b543d1811603ac1e8814909d6207c8de84631b3a16f44d28dad1732022c0758149099a14a4352824517a24b9c5428c031352138c359910c8b7b022c0758887060e14a41228d428acb14a41228699150913ae23183ed87fa0fb2231c3fd011603ac0a483bb01ce261429084630ace1ebc3d9904b132e13aa2b1cd9906522d646a3454781161a6407544eb81ce0eec04580eb02922614290813f1111118e1dd80e708ab155c50243fd87760e6c8c943d1877620ec1cd83d087db04fc84180e687a3022c0758149027e0eec073881d210620ea1ddc46307fa05bc1e884550776022c075881f13460dcc20786a507da26ca22ac3fd02de0f441d490b1056a26921fec3d1011603ac0738b0f206a240c4d2869f134645543f8907726c626aa1e8c3d1206a11541fe80e70a4205ac8b48937151a0e64276811f09d62a6c770806d0df23042275c08b01d61334293900309d61ebc82592030dca1b9c54f869d0c420fdc79644eb81ce4ad454e4455a2d221f21e8c3d102dd10c62518c9b272d0ff68b4887a8777022c58780ea869b04e46cc425186e62772045c0e7011623040b742398a32) (q (ReplayFast.packedGroup 6 0x2b6c689408b9556014c04582e88583044c3788a2e82d3005c18740e7a11237dc0a4846f01cd044e1d982c502ba135c50b838d0dde437c29b83550d4a3dcc80e8a41147e06040898923252649344fd935105e20b040b483ad1c3d044e5858112858b135c50b852b0d3e0b148aa83730721135e1d990b10752005c267caab032e3dcc80e8055152e0c3a149c0170525067e0cf8024898f0f3c36441b586ea06d225ecb891719033e12680ce896b014c5e344b398f209ac64244b182ee2f4a0efc0531f9e077c8f08487a1aa06a20e4c7c50391120e39a8db71a8a099c6be401180223dba071c01101c511be008859c88c700442df445980221c720b9c01102e5115600891d0880b00447e343fd802212f205dc01101750fb60088bb887b3004471143d7802237d20e1c01103850f560088b6687a300442ec43cf802224921e2c011219d0ef600892e481c3004407043bb80222b521dcc0111fcd0ebe00893488747004463343a1802241c21cec011151d0e4e00890e686db0044353436b8022203a1b3c0111f210d5e0088f0e82c300440b04351802246f21a7c01110fd0c9e00889a6864b004439643218022435a18ec011212d0c3e008903885eb00447dd42d980223e12154c0111ecd063e0088590804b0044012408b8022005c049853706b6063c81c808a852700449dc42918522390c12b8ea6852309c412f8dfe851f3c2c713820b189509ce0299150819f2d74067424f80a6200402b4247880617a2119c5370d91089e6e483671b35079e0088fe71eb90786029805703a336f46a882571aed06fe3b082728363102c3a240238362008c0df848709222d4a0dfcefb036325ec0d8848f092625da0d8c97b12e6062e2538b4a80472d54241849d1699008635283a8802f008c0d880170042211499280230362005c4129169115d046e30d8056804306c401180170236008446690df031500864578393004222bc0aa839b035e0bf40e781cb03a20eac34f91f1062a4fac1924021835e22bc17e81cf039607440108313074e47c2010c393115d005e0d880232732003c00b81bf2322072c01081d1215636620dfc11b0362008c9cc818b904a0e6c0ca908312b604fc0c541bda302015a0d8c373039607446cc89bf1b3906969d48056831b19d4075418ba17a233208dd02f0235061e1b981b48237008c468811b071a229a08dc02311a2046c1568373030e11bc1dc4187804623441b988bb106213bc09f8141217a23da08dc11b039e072c0c380ed004623440a981a106e6069436c818d0316015c15788a68317073c0e5818a834b073c0e58a4d1d8e015c0c5d181249a23f416988128237072c0e780ed02a6061c0d0811b031506360e581d11d5a381c1878ec48317072c0e88d98830f072c0e780ed030e1b6422c41878396074468c4153839e072c712918f00ad046e010800f034e1b6458a40ed851e0c9c02b402381da073c0e5811b055a0f1c1e180228237014c02b81cf03960c9c52681cb03a20f140b740ed80a6015c0e781cb03a20ddc076811b02a6385412d8e7d148a0f240b7c6d908b5054e08d805300ae0ddc1b38eff07923c4a08dc05300ae0ddc0e781d11d020f2452240ed80a6015c1bb81cf0396074419380ed1cf637e41878e910db20f3a076c1cf039603b41b38e09049e38a2076c1cb03a246ba06fce9500ad032e065805681af350402b40cf83be3ebc0208190814f1f347e586a88127066c807408b802214dc81b818f030e41740d2402380a6015c7138c9904ae3a1200fd0cb0fd61da41ca805300ae0ddc17e801f06d6064c11e81bc803f0ddc1b640198dea49c2008c011003216242c28632802300440458bdf024223a2008c0930046022c00c85890afa187c9d483d51fbe3da4008801f04960a341d681ad014e1f0a011c01907aa3f7c008802311aa234c46488cf0936037c52c40938116024c06582910b12007c12540a78afa4bd41ae938a8127162400f82472226015a008c019011616242be80530c3e035c00883d907ae024c73882e703c206fa049c0190116024c472811b1f7d024e00c85890afa014c30f801f0465008e04580d70966442200cc0d7252a024c0118019011606c41ab80d1191a033c469884711920e8c18e8495014e4dd2067c2270115024e00c808b012620cc16c88d28127008c00c80d7011606c464684b50aba0f5404992651bee0b641d788b111922f0c24a8f33073a211a049c08b0032089c41340238032022c3838227118900660458af90c42323438383d5003223844258293208a20a46fb88dc8033024c1d9808b03620e3400c80cf15f218846468022819f0ecc04980d7011606c41c680190a3e2be43108c8d0aba0c7424a84c7209a206c34f92651085008e1ea882d109e37dc82284488033035c04581b115f2188464684b50aba0f54011801f0b0a0064419885b24ca37dc45e816f03ee0ebc47c88ed02aa1bac26583dd0a361fc47348f330f4a079c202887518b1024e04581b106ae034457c8621191a148c1c6809310b64dd40ee87f30dcd024e04581b1071a2be43108c8d0526213c18e856727261eba045c08b05ea024c07688e1019e23b40c69023102103b6258808a819f024c04580d7252a2052049c3d51fbe158404582f5031a054c0c6852103aa159c3d9899701160bd404988d703161122049c0ed031a) (ReplayFast.packedGroup 6 0x14c17381a110021b643ef40bb87920d0424880530dea0b9c05d816f100102ee05d81a68923187402943c78caa014a1a0c05305ce0d0432a407b861e14dc03d43418f3e014a182cc6918a2097c61b42e785ce011469e805285cf1e741e3805305ce124465342e783be0b9c3ce8053060a006c0068d0f18ed0c1602981df041e0f241e383410f3a0c142bd85d918ed1e76029879d0f3f06a40cd82428f3b1f1c2bc85d88f2324d400f8a83093e24ca3c7cd6f1b66095c6a44045808a01040d6478d9c7a09c479f47899a92374c1388db2885f10bc3568e028f0b39343c2825f04e237f23c2cea104ae38fa3c1cc1504be30823baccbb04ba3a823b5c1ad035200e416c4769804629ea3b2cea91e56095c724476385b206a2148c29118a506360c687268ec3097c65f458d8b1a167480382428ebf154430fc6550c3e06fa314c19b0c511cde0bb800b27451cd62ce86dc847b08f499e4629819e3e2a15bc629056d0abe2c082ae8e67082c5de473186aa0f42362c6db0d8a1b82324cdbd1bc609c46a843d18a6e1bb41e893f10af20abe2c3864883cb0abc1ba823d03c915a60d381a9007e15a22f1c11b05be178c376867c86df155c1b7472d94460efa2e8c2030ba114063518500898f005c263405184060142395d3c90e4d120672e80ec843b00bc10e44538902114a394c053247911ae0e6846a8e4f463c1464393865e45da040c08100ea0b640d381a902860e4a377c2031b1d10463ce84110f3a1e343cc878f07ba15647be80fb154d1b1636783c48d3f0e0c0a0837309dd19261e283210db90a5664782948b0b06442c2918e8c8b101c2068c3304ae307207ec0fd0c8a31bc0858cc88c8b04148f1460395a236046688101181509be06681d905290996137872704d20992137c7271afa09bc69f458397fa2ffc0fd8bfa845f08bc08e82f688d7028402f802484671a94119444b88d6112a2becdb3190209bc6a4451397ca2f9c28a44fd8c062e7a265c537029912c61cc894887e70cac2c14227844e35da1becb0906fa082c702439583921cea1bec20d161103f66c08c8101fa33421adc01f25822ca21a3c521204d01860a584cd06ae0f5c03083d88043144c0108f5c86870ee40dd43238c8a1d94326864885830f3c56442a98cde19cc362421d8b2a102c6204215a05e278410a899524c2007a10ac21d13ae0aa42958ee721960bf40a787ed0ec60852154c2a9122608744eb82e913c20e0c0b289c3257a0da44f242a9843a275c4f082e906e64d8c3dd877715210876378805306ee270c31791e482ab044c10e908502a90876045905f0aae2782089c05306ee1caa05dc0a70afa1aa2045c0bb0de20d6c54083cd01160ec205dd02f003e044c0aa82c10175055682f85571651044e0aa8113035e32a43c441b38d421a8c0b9c32105521b7a0aad18d0177007c86f80bb02e60554599417381760ad429540bb8d4a41d41aa815d0ebe40747b9814702861f3405d834700260c8c10e41558a562ca49928a2f032a05541ca869f0aaa1464265834303661cc4399847f258213f41f9837c823f1bbc0b94057823e015a126c24d09611c7612691508e0f09348d346f9a60a015a231c46300ad1bae5db80568dc73e5402b405380a6015a35fc24d20b11aee1268bd88d6b093475b46b1849a2d72353c24d0f9d1a761268eca8d3709345f14693849a2f1a330c24d1a2d197e1268baa8caf2bd402b46339692015a2edc5db00ad18be1268ba68c5b093456545af849a16ba30fc24d23891876126925e8c37093445542c3849a0b0a0bbc24d02ed186612693508c2b09349ce4613849a4d6a302c24d201113a612684e88c03093432f45e9a186015a2f0c24d129d176612691388b7f09347bb459d849a18022c8d38f00ad16361268fa8803b093400e4589849a4e1a2c2c24d1ea515f612691868ad709349784569849a2a621b6c36d00ad159692680568a8f09345b4453f849a4972298c24d24c514964fa80568a4709348914511849a3e9a0ebc24d03ad13ae126918a89cb093488e44d7849a3eb2248c24d1f4910ee126843a85530aa402b44898c2a015a145c28b00ad0a1e143805683b3076402b447b849a3f0a13fc27f00ad0a16142805685130a2402b42838506015a066c0cd00ad0a06140805684f309e402b427d84fa015a13dc27b00ad09061208056818b031402b42ef849a0bba178c24d05e10bce12682f288df184c02b42e585ca015a16fc2df00ad0a5614a805688b3187402b41db83b6015a1c8c61900ad0a3614680568487093412142dd85ba015a061c0c300ad03260648056823f1b3c36b811e82e7149485e86991fbe1a541c886db0dc2011c36890f302e613921d0c45900ad0e4660b869b25010ba6817801e81c3038423d42c5a17a07b200fc2c50de2007a162c01f00a64b3402b411f8c3a05ca00fc01f13d22cd41b9838309de050408f8b56803f0b140d7801e858b339c59a837306aa367210ac389236107961268e6f24be1f3c0f28c8e823f42f409f84ee803f290400f8b350226007c85883a902b22cd457d811f09120d543528f730ebe40743e68eb9042a0d1a08fd0b106f6056447e92bd07422d545a9853f168d007e08f82c5003e27a2162d169023d0b0637882c1233e044c3778b350582005c55580d1028e050c0a4834f08aa2ccc4b38b2f0922))) (q (q (ReplayFast.packedGroup 6 0xe0c11c837314ce3fd4587899a8e330b4c1c6862509551c061bc8eb08db7044c1af4637a35633da2fbc5270f99074633981d08beb0dcc77f45d9802e004c005918305e9165619086da874f044c1d3458b8f3e47a22a9c8b5222513ae65f8cfb01f631b2130c6df09d606aa12ec25d04c113d678e8e9f04ae38f225fc4bf1d3a095c71d44bf84e2097c6fd44918a66175c7f6430986123bac6984309892234541848e1689230c4c691448b8cce18da22fce2106263c021f7c6b90d7a1b820f4c5b70e7e1c040f4910480a3041402842f99bda399473082f919290eee7188f211e4e322c62a42f98bda4242173c30f0279027e2ca87ce800340043a887190136117c07f80b70002027a16bc40307dd0a7e29f827e81733f041ef82f91fb9001615080b905ae00143a6875a831f005c0c7416f891203840b7861115e617e4899848881c317e42448023024e0b9a011d1090bee12242f985f90c2215e40708eaf0bb2008c24485790bb217e45f4848901c215e42ec858b053e06640d083bb0922161c7cf848b045a347a245c61102de39ca14fc611091203842bc85d90b160a7c9f1816f0bf23f345c581230922179c73940e1a2fa162c30885f30bea17dc2bc84890bf212fc2a9878f01c2031c27a40e18916038427a44bf8ab6157425f848b0bb22dc21bace411e46095c752430d86ea0c3449784a315051f7e6778ce28f9f16dc6d785d288f7010423d85790e3a44ca3e6c351028a004c957475d8eba18744004761a24a0c423aec0eb0b3a1b7a39cc54b0b19097612e8eab04ea328a12ec25d0ec1125624a81ec8d9f33243ae8cc686fb0df436745079bd21ce42838c188e73082c39c47cb893e127400f47c3806e02843e147c182460bba2dfc7c11e963d243218ed8815b02b42df47c1a79e3b7431f864d1dbd186630c82868a0722fc77a83be85f3140c17c47a181be0d5c1d9479d835a382c0d447838cea19cc2ba47759d661dd413a825f193d1a6e71b8c0a896702f462d8f3308163cda05ec0bd18b2103479a40bd881202f220fc2250d3509b6136864f083d09b678e864d1d7d09a61368db71b0a09a4642426d84da09d4259426d9afa09b463e477b963a05044e64765807634f22c2c953074e37046bf8d6d1ab6370c2c28c068ebb0a5c662474f83fe1d3a387c52114911bd60a2937c8de317bc37746d19df22c9a15bc0d9056d1b3e6248c3d18311b2e3528fdf0a524e443a4423386aa08ca363c38307322b7a307c22b05dd08be331822e8c1b11541eb45f18b32114430687cb000517464ea837f138116fe7ce824a896300cc2cc84510c1d12560a0801880af1b8402b86da879b0a346598294858b072c0e780ec80371abc3d0400d858a04fc8178965079a0064290801b03da201c441896712be0dbc2ab87b3132e45cc4aa89eb001a246a162c01b05890f3600d90df03d9006e817801a878700240a583b2803725942aa8965100e417c48d839d07520036006819712ca201c0b284b1129206ec1e1845512c20da44af400d80361d741bd800d032e25940d3895f100e0f5c1dc813f12920da44b0845509a605140f68ab112ba008431a43c39ca646fa1d9c1ad034e470c16c43759c9e0c3424a893286b3010435f430d94fa24b453b42fd98361e0c138825718710bce66b80ff190d0bb602192dc859338ac33c8e3480e301c43b242b3893a045439087b526c509ce2aa82ec849f2fe45bb423d9c8e37cc1028c2283c3392c53941df8282456a05dc0bb0b7d02d620587bf0f821dec38785f1016a3a320dac25d1aed014e02981b5170a0c4c5d641b586120c1c5c1416390421194365405397b62ec41868b86803306d448481631202014c11e86f5073600643ce86bb07862414317919880331bd400c81df0c5e47a40f0824e847b09cc0da890900a61bc411e81df05e61aea11ec1b512121bc40298359079a0ddc482862f047909ce0298215056624120dac1631202014c13989111f1e085416481b482c70bf4139890902de014c13989090fea0e748df861d02c6467c127879d03be13ac00c86e1042a02ec5f0890c84e7014c1c1837504e607b42aa85190ba109ce3fa88830f9d014e3fa80531f1e046c376888312221b7437081ed0d1e15543f4905f027e240413981ac80a7014c3ef42fda05e2442139d02f032e1fd436886cf0fda1b1c0d3813f06d600fc35483d7077209cc48483b3028a0bf40f6427380a6058c13991de85fb152448883731de60bf448386a50f9a4f423f6c6f10dda1f7e48487cf842a0dcc5d247cd8c6a242c558890c8d8f065c0d480df0036065c0508f7902ca241c1bb83b305fa3bbc48486f113950ece1d98197034e46fc3fa8eef110608543e680c501421b1c7bc8165120d1f36294802100c11f0e02a80248f4b04fc16245d19cb24d4a27fc6ed032e1a94500892b1ee640747db9246878f258c14291dd12c601042e884cd09a613fc0a683c68c33088c17845d192c60a1410f854b0c32069a2c2c297009e174225ac0c500490f1e2a581a682df0f1c2fc816f09690f1e02983c702de16140b781ac878f02ec0b78053035a0f1c2758d34878f05bc1e3479d86b2077a248c435175e0a8c1fd83508793307c12b8c3686830cac92a42e7a2fa2fa20b7c24902de0786124917d03c105be05d913300a5008e011878e817702ec1e483410922) (ReplayFast.packedGroup 6 0x158a18ec017099e40bc0068353081e0c741b980191e0a1bb400f829991821e9414c440f899e103c2de80811fee1a3c34c81ed0fd204fc7c384948b7b103c0068383002e21ac25087af128e412c8809069122e25341b98ff509de0062207d02f001a0dcc20789508a2f1c0c28b89208ac740bc48c923712b1133e2b1800d099e0e0c81785f5123216f44ac45f5856a00322b1c4cf06d2133c40e86db001a0e0c2fa44cf802e158c2678563104620640f6482382ca005c3528061832e01840dd4819904a00322b1c8231032158c41381ec8ac73f7c3a485631495209e0068a4b06aa209634f80189047005c41180190a6e0d544128197155613bc0d48ef11f3520960068819075a17d2411c69903da1a7c0064061832e14a40d381a90142018240fc3f7010118d631a80808a5b14b4040481d86d242c20e1c1cd0012004c02f81c2845f03b409180ea8227044c117460f8226183a3e0c1130f81093e089824e8d8f044c3634619822618622c2c1130b09174608985d09037044c7d841e18226078240cc1131ca90036089800c86b7044c1ad402182260082161c11305851c1e0898706902f044c8e5439782260e5a40ac1131921204e0898a0e9023044c7a7480f822639ca406c1131951202e0898a729013044c4224807822621b2402c11311a10bbe08982ee85ef044c17b4803822620923ffc11314dd1ff60898b228ff7044c51347f782262bfa3fac113164d1fc608988c68fdb044c59547cf82262cba3e6c11313a11ede0898a288f3f044c596477b8226274a3aec11316611d3608988cc8e63044c53a472f822627c2396c11314e11c7608989ce8d17044c4ea463f8226271230fc11313390eb608983ac8b0f044c56c45678226294a2b0c11315b915560898ade8a33044c57044ff822626da27ec113145913760898a2e8993044c50c447b822628aa229c11313150fd60898b3287db044c58041b5836a321a1e8c83f1fd90bfe26683de85f70f449888d99150a0f2c17d83f50352044c023839302724c4400b86a905fe34dc4da85870d161c744008baf09fa449c1f6901687eb152c2a2855107e90bee98883cb1b320bec268868b08a606a4697875c85f74c4417d83ca88a715141fac1a10c3d0f4698887c9034e34040cc8fb287970f2c6dd8d45063234121e5c3cb1a9e0c5c67e43cb862a0c4c68543c1890611ec1344265849209921d5c11b0dda310a1d4c453155e18fc1fa439d82260bbc13c438f886a02021c2cddd1bb2101c6e7408f811e02021a8ceaf01010d3e4a5867106710a4e0d580b3018a033459c81e581a20d3a0ead08d1ead06061b983c081cb0e041a34081810240bc0f2408181020604149838f1ebe3d640728a6b03d903961498181071e3d5c247838508fe14842b3801703aa1a647ef835101ca15349a18d2f0dbd0e3e3dd87770f66265c3d7904b052618f4040856107062f5c7bd838f12d213241ccc3731b650e3e0c0852120f6035a149c08103020a4c34f8373168a42fc14c4293871e02020c0c08103020a4c10a838f8dda0dcc6de429383020204045829307320e3c08986ed002e1cc498e43998526020442483830dda1cc43a64293822642c400b8731075106061cc818101020dcc20789b88303044c00b808121be0f2c0c0839d1dee0a4c1d58fa114350f2e0408373070608e42078ae6873b044c48e818107520e721ccc72f01010da608983a8863b0f4404540e382821cb2040c113205e0da40f2808111860c7458e80e312ba2c3c4e6852116424da43d7904b20d22b5a1b4c11311860c744418b1c863b044c81781e50a32155426a80811ebe1ec47bf831d0d1e137409f83cb0ef50c76089902f03ca3d7c3d989970f5e412c28c85550102290c57e816515ae41a41cc831d1642257427f86ed17ea27340ef8a6c8103044c040895d144a40bc0f28b1915da2b5a040c113144a2b5c089902f03ca230c82f87030aaa2bf40408b1d139a220c9c08b20863b044c81781e5257a2c641b483848303005c7b9901d0d4a06040a1831d15561f0c0d4431d923a024c18e472f8e5e4cd2277caab225a467c074830e83cb044c58f88df09de25bc3cf8a33032e15948df8093018e0ee477481e515d11e7e0898b1f0f9a044c58f84ef12de237c3db8081160d13be0898b1f06e613bc3cf8a3289df044c27788df155642c48df919f02861f0c79844ef82262c7c4ed83830f9e28cc0cb8373208e13ba3e7c113210a2c7a3e6d08513b512d606684b48f3f2cdc574478f82262bca040c0811ee50e161c2902f16810e16089878f1462236458d879f167e15543e689d915560a4c0ac919f237e25ac0a187c31ee62c5c5728b05070a29e23e6c1130f3e2cfc34f8b1a8f3f044c3c78a3111b22c6c44180e3168625ac38c8ae48f1f044c58d908513b248dc86f8b3e8eb7005c44146d18cd619b43684451989a11445f84701806e00ec14a41f586563f840fa46d19e36315c2048f2286bf01140f1434f832e070a178c1130da212747cb425182260bc20d2d02f14d21d6c0d289ef14a214ac532836f10061eba0d2c11314c21d6c2958a51057a09444948869237e467c0d28e73069e0d7c380475b82262944530838d0dda1d36089837307523c4a128c113205e29a453088690e9a220c5338f5f0f761ddc1288a508e9b14ac089902f14d213c44f784a714c2)) (q (ReplayFast.packedGroup 6 0x1d1418d40a185f6028212cc0b504a31864019421d816a16ac7b18032816b301410782fb043a00cc6db819f016a36f40508251195a397c78b878f040a013c014808101f212bc31b848b1e310946040878f01f20484257825915a61dfc388825119da337c1028e8c84a32b4c3bf8711278607e41284259805e31c46588c95009a081431b848b196902d617d821d033e00cc33486791b6e083c60282f909863c6c7948cb71cce3cbc05a8cf6843b00cc1f0821d0065083e0198def194200cc10782fb04a2151c33a819e843b088c128400583f2083c10f8223000a3c12081c103021231c20ebcc4f19d6040c07d8cae820f1e3c0194099a57206b2019c1d7078200cc2d482551a5e2ebc29384cd002e45f44cf866b013219c436a86d905460dc428580a3075d01be21b808080670f040eb803300de16f42d5824917d101be01983c1069e020425d937a806700cc0068c050d8635f2019c00d0782075c10e8259020e01bc0eb83c11c0e05bc69285a71d8a00cc687803f0632346a019c3c103ae2f3400580331d8d09662cf866d04ab05bc692421d878245f40eb406f8ce201ba0ebc26922f61854095410785960ac41638519033e041c62b86711b6e095430e8c30820f03e40cf81011b7a19c46db8267020e0d640eb80ec820f1f7c9968cd880df00347638c570d7604041ac8cf280672dbc36a9126805b0b4c40d400580de001401686790976031c0838234805b01bc33886650cf200cc2418d451ab2301431d8db5005a0a6a019c06f006612dc083c0811f8202866028db5081636c2019c06f0cf2003405f8005008219c46db86650c7a4cb435f8033080602846ac863b1b6a041c6dc41c784aa0b22050cc3f18523144618859304aa1bc2019c0811f82130419c849508ba17b42dc8033187e30c4150890f0eda09543a5403384b235d41538e6e800b01bc3388db70cca19e431e8295061a001400680a1180a00cc6be41078bda164c37f81c68067041c6588cb50b2617b46c640058c7a03e425d8fc101020ce424a821d187e2fc462684510066001210ec04f07763b0410e8ebc87770a846888dea873b32b410e8cb0861b01bc338867904d102866148e51020e3252037c06f014204cc0cf80c7046a3f0433080ca8593164c37740a180de067c0068dc50592010c050830d03963f041ef91650a4e4f44617430d80de00341648235013219fc11a800d05920264076921b1b890b26164830d1d7e0424652430d821a041c65742c9987e313c0858bf080df199c339842f0aa20bbc6db806f0806145c2a882ef001a36dc1648d5902120c3465a828507750c36084830d074638b4658802d0eb209ec39d81c91d150c3664583d285930bbc31e8e611e423c742c98cf719121efc744873d073a1c2416442f99e52315c1028e6680df16dc2a8819f07d601bc2ba856280df067c2db83eb0aa214f4177866705f209ec7d1830d189e39d403742f98cce067c7e08551082636dc177863d05f20eec7c782ef0c7a0c342258c4e8b6f067c0218e770019104e33984130ac70c347914551833e0bec16f45179852314462a8c4f19ee1eb43de844f03922fc413d8c3087a739dc2c9828504f60eec1e98df889870bec4a5444b8c160b22217c2eb05ca067c26b80c7085719cc0df423f847e1ce40d4441b985231546278e0117ed104e3c1932887c319dc6de43cd980a30041858c0e81fb04bc07e800c858706b40d48551058601149a38fd90dbd0b0e0d486290aa215142a583cc825704ac343800c8537013c2db81ff1fdd02ae36c92728133031c2b188b5001a35f46a280ab017e1e9460286c3005a19c416182831ad602646da8597220a1cec3a187c50f521eac7618d5920a636e4323829b2452130c7b64099818e158c6be800d015630143618671058603343d280bf116a35148668db10896100c215841b07c22e745cd86b30d5a2d4400b80990a2a04dc25a40ab818e158c6be8b9d1736003401b841301563334082842f1b6502ae335803701564b82209c413018e1b4404084cf089740bc44a4413818e1b446d888b51a8a36d42cb85631afa145c201877d018a0f840e287430f5648a46dc84130db22d42209c65b173a2e6c063841308961b5497444139b66104c3c8477d8ac61a742a946d19b6a00dc45a8d450ac635f40068d2f11b63bb420184251ad636cc7698d9f020a356466681cd01ce4b82063c6d10196154c06382490905031e06580c72689154e2a98be88b9314140b085c88b331664226877d11e51fa674384a919c11e9645a8df10d7a311c70e82071d611b4606080cb101e19cc1218ca0833b004c050819c8beb1af47b845bd8196038469240ab8b3e48d429a92230156005c0ab87c28ac70bbc14440238b52032c0118d248a2f35141048db4899f36cc6d884071b690d3e368834e892b315478c840b1e4d0ce66148e5f0816398a0cfc43506720202008c0c1018e032c2af819f07ae004408c84d30b1a44ca0cfc1cf0396032c0cf8be8881f12ec040419f8232205a0cec19d033d0e8e1d182ef09ae320c0938123086a020420784950812373224ac3a305de320c0938dd0881f0e8c1778c83024630321d1c28519050c7666780fb18fd0a66205808083db1a9c393401982b60b641d181a8801b40bc006831d03da00641b99169053225620f6c31d205e437c40e81ed0a2e) (ReplayFast.packedGroup 6 0x8c11f83c704c215142c64023816a007603881270046029421d803f0dbe16bc00e878880e3008c052803f049a01c4002801d1a1e4cb40218085042e19dc3c740858142008a038c1230d3900fe01180a502ed008e00e80710176031c091803f02de18142de80230b5602f201fc0bb024601c400e8785007e021405c40bd800a13d421a8081186a095c34d40bb85de01c400e80bd0f0a00fc05c8221010b02140408fc1017502f61778071003a02f41ba86730f1d02f60b78605003a088404285ab181602047e082550ce63d0c2058f3a8177083c002407180e219d438340718e0e19e403886e081733a7c79f825f1e3900fe3ba88b70f09007601f80810172003424c84a327ea093c57880bb166e007451b40bb8172003401f93f504e102e605c8171017602e401f8081017a167c2d480e102461952070c00501c206742048e3904ae3a6a0cec3c9000903863228004817b02ec06380b90b7a195205dc0b9018e18b401f8a551ace3f04040801110260eb405e40b9807e020404980bb1f82178405c812318ed02ee04080eb045e001417e8409081a0a443f184be817300140df830503a6102412f8e9a8127024c121403f88fe02e400680c7007e048c05d80e1033902ee23f803f017200340918085000a046406084b9018e02ec5ba85111001021645b81d0807f02e4006847f007e02142f081d1a62210d2042c08503510676692860516f902ee05d837906b6123c24287f481770de41ad87fd09361e7a042c54b0a8a1d7a01fc0c7010a01e404981a903320b6429881cb0ad603aa00ec197237e069c00e803f06d6343c05d819c817303e43c7847f0536157405c829903a2200214dc0f905de1e3c2f2856d08fe0bc417d8379086a183c6ce42998e7215a205cc3f70aba0bbc14c8221044602e4282902c85330bbc1108223086909de21a8298837303d482586e70dca188427d84f3037211e43d342679506136c545425d8d1645a41f642138272084c3648f9322ed094e69f8bfb0202330a128cc0f23363622109c5290995058e29b836725de0c92019c6ed04ce1a6434b8691002e00cc10983ab0a4a094c12e83ef0d0a19f41fe82510dba0e8496d84c10a92058a128c25300661bb412e83ef0d0a084c1d582670d323b940928081155a094212ec21304ba032c1d5425d84a6084c01986ed04ce005c3488697055e0e84375868105c2178c1fe84c084a71bb41098525075600cc13380170d221a5c34c80c705be4b6c06686dd055e0e842a483cf07aa058c0408e0304a1084e01986ed04ce01c439a825c80e316bc32440338dda046c01982530066099c36b861102361bb400b8699018e0bbc20281ad0bb216240bb91e88067099c00b861107aa1a5c1e78691078a046c376869922fa4b6c124899f018e0bbc3008675080a0dd4019928f010213940384033818e0bbc00682130c1e1544019827186f2093a133c6ed0dc2046c30b826704e200748be86c5133e175417786010552084c280427184ce1bb43708617023609c41778601055219bc10980170a021b12138c6ed0dc2046c129c2530d75099e37686e10236031c35d917d04a71cdc12941798492154a0b1c6a3019a031400b853305c64f6c23183b9027605e40b18369230a0c2212dc5350101096610c889a84a3226460842059b1637643288ddc820f374c6ea86431b01031e17281070ce6031c63b82e505d61ac417280c70856041a063cfe9020e19cc17282eb0cce19dc33c8119018e081426b8800843b07c4198833b08b508163e080b3086a020410e8205171e06fc1d1421d8f8210d404080b3042e2e3c1d1820f986a097c1074217886a02043c6820f04e21a6a107c6311e710816102840d080e30741388c62840b074c1388e391c8a307c2548cda83a731a42048f3c837f10342038c6304be30ca0d8c4b3071d05c60498176820f004440982e50c5e041c1d682eb0c2605c2083c005024609746b391e8817705941b44011802246fa039c467010101c67838c4a8067175c1e8402f9afa30141068db4800b0bec019802f00e222dc0cf81270f1e00cc038802f05f622dc0cf8127000a0bba038c033005e01c43ab80730cc632842cf84e880e700cc017807105f6067c09386690f1d01c6019802f05f601cc0cf812700e2028612480bb0e6901ce019807307c21e3a039c033005e04640938071014207e410b82491b6e01cc20d8c550c82313a039c071006600bc09380a10f8e17ac1248db7042e07e408c82fb1b7201cc78a8ce91cbe190443340a1818e36f2039cdb70232049c6d984a9199901c60388073006602843c782fb033e167c03985bd005d02860388073005e1c1c01940719a8a00bc0198db700e2096c74980a1024e02ea050cdb704b600cc17d802f05fa3a4c0cf8e890cee1fa408c878e805f028401780b58bf21a4a017cc7d005e47aa050c02f037d01ce17d8073006500be17d8033016a00bc039c6750cde067a017c2fb0066041c01785e1033d00be23f8033055a074c05a8607014209dc3aa87d5180a083c64a804f05f632b401780f9024231c41288cb1073a102c10280730e161f149128652814300cc602820f016a028430c82fb0066067c2d5878f01f204846748ced19be3d8c32f81b119c20a9c67840a1980a02d42d5820f05f6087412c819f0142197c6ac826705560a94747426781f6)))) (q (q (ReplayFast.packedGroup 6 0x357c1008c0c80ff1a3c038809503f201fc1a08cff062e07fe6ac82031b6901fe09c9285113901c604a8d8300e22d3c6a981ff1a7e119403f81f9059635946be846906c60ca46bf407197222e4c04a81f904aa01c419880db0596342402c922b059a099414182c2859b0a5420e82b685972e3c161407184aa35e46be81f9248607bc6848009259e01c212ac09503f20cac12a92431a1102566bd93ad03f20254092c8b5058502569d681f91b3a369c6d2826b040619343928d5700b2025491582b71b5204942f68c7b0e2a17c46d04095a75a07e46d287250076080c6ab8059172e2e64048809504b60b2c0fc8da50406355c922872485973e340ae924285930a2c095803b0e550ade191867f003d040608082b192ea3c0a080c1cd020201641618037171e092405280250906097c04880ca8203332c6bc8c01025604045c782490906032a104cdc11a8e08246bf42af973a0d845ca41c1903e083c11e414f8a420b347ab81d50f661eec1bd89970e4642cc1d2814f03810aa600880b3019a03140f287dc81ef147c07b83dd0d1e10542e68232854f2aac8df84ef1de10a8e33c826c8537093c187919e853314dc3c0429382e614520b6c033003d02260448b16822b1dc43b989970e4205b43668114842b093c18741df858602f600280ca8117065c0028292803f02f4295902f003e022c10a81df02ea0a6205ec0bd06a60a6c0ef40bd8546022c10a8299017a01ac153838303bd0a9e817801f01160854290850303bd02f6045821503be0a6413682a3017a0594817801f0abe297c74c82b706e607545448bcd1d8e3ac4251881f0d4a4e0a151c2a3027e022c10a81df205e0b6c00f42a38532077c817801f217a23044984169a25a05a2150c081253608f214dc3731b39077e817801f0532022c10a91690a561a9415083f502823d7c3cd87af0f661a3c825899703be1cc41a9851922aa13ec523829a854340bc045821522d214ac35280bd02ca007c14c855f1fbe42f456483db027e146415b87cf0862207a14dc16f016a1b2214cc011017903e640f8476812b03e404a429781f23a8a048c0f901210a4607c8d0e851b03e426240ef81f203ba078c0f901e109c607c88a884db03e417b413381f20bba006c133001904b6096800c825f04bc006413182620032107c20f001909a6207800c811b0234006407980f20032065c0cb00190486090800c82330464006412982520032091c12300190496092800c8107020c006426385ba003203bc0770019030e061800c8193032400640c18182003203ac0750019047608e800c8023004400640c7818e003203dc35d00f502160428db284c3146c20841c78c9a071a0dac1b51b79097e0cc82e684af154c8bd41e983fe07a212ac21107e5003e00783c2824f049c17641bd800a06f2127c00501bd093600286f88237001408d4245800a116204ac4030129090e20183e8847f100c1f540818872020211ec433010108be1f28080845712b4040421f8846020210bc4250101083e257808083db105c040408d811a02020e9c3e3010107461f38080837f175c04041b38bba02020d1c42101010676216808080f301e4040407d80fa0202043c087010105de293808082e70fec040417187f202020b7c5330101055600b836b237d04de00b83bc823f00140d940e1800a0e8206bc245001902f605e815505d102f6045821509ba217440683730d3e035c08f80bc81af404c51f40bd803e415c29d8557034628e205dc23d0ff2082c61640b58bce0202044c0890019028e65c8c5f19e9012600e8005039601242d882ff07be3f04051874912ae084410f8699217a06cc365900d0d1a02e41fc85cb016a486c13f812a816b08444ab83f90b96124434c86cb0eb6072c08f821f0a4e001405a82e301760a2c64e91a9025502ee0c880c50772161205cc00502e502d620180050a1a142c2a1855d243a1ca472d86df098a2f045b28513179e2f1414580f9052e1d145b940a784da36da051c0a30092177c3a440a3839616c41ef8fc10a4e001434c81b30d9102863e4848680ff35e46be80718616362200ec01d007a001429e807d00e2050c00b80df004901c600e803d0a7a01f400b83268047117c695401d804600f403883f10b5a007403f80a71b3101fe011803d00e20fc42d683eb0832109c00e86df0a8615242bd83110602015c52740718d3201fc011801d0dbe02847dc80712255028601180a7003a3662049c7c9035901fe01180050aca035c3e490d480e300543b04057865e0cb2011d1fd0832109401e88db003a10a434c8a850046149c83f80170bed008e00b800500460db408d80711fba037c0b040238a4e41fc00b84cd000a046c22c84890db6015c046807f04561b5403882c1026e009425a8f990519007601e800507be3f0400e828705160a042c8807f004501c62ad85410a8615142ae87688047149c0e580050f4100767e0801d0e9201fc3e483df0a4e072c1d9401d9f8216c41ef82ff0396001436f854306421a8c29381cb00b61e82002c01d078200143b2801d03da09240388005006e343c00e8023014100161bb800480e300740388093222502865c584bd01461b5452640859a92098c6c04071804600740b88be8804745f400e8269003a1a9c8bd401d803a008c32a801d253e16240d6403f863a301a011c59d003a) (q (ReplayFast.packedGroup 6 0x1d5c3a34059811a003201ac59b089a00d2020cdc7070900be6ec802f1a9236cc18a8dd70d6e368a017c00500820164110802f1ade0a1c6e985ef050a320404e84b10e92372a02cc05b0092016202dc04104460d7a02ccdd1181609dc6e54041805e35bc6c08045000a076c0ec8041010a302c1458dd30bde368c4ab82111ba201c46ae85930dde102c6e38dca8083360402282251b4500be02080591a9200bc6d983071b2602b40d44059805e001413c82811b0202146e98045045201c2020c02f1902007c0208cd101fa031c07d8c0b00b209e4110813280b300bc640804119a2007c07e80c701f6302c2be827d1bb2374c00f857d05be32046a48db30cee199c6ea85ed062a375c02d920712720c1c02c81ef1b460cac6c9405b81261c6a020c01f005e32046d9805b1b0248246e9827504f20b7c6a4807f1baa376433b8dd10082247c3a187050fa101066e88d49015224e41058041181501fe3338dd880b700bc15681cf012100be7f48d81008a0014141826f1fd2360400282831ba609fc6a4859b005e016c05281cf1b6601fc04f8dbf076a025204fc00504fe35246d98315060e0c4c6eb8d931a0e368c1949174812b032c1bd81e711e218ac605805f2416357439e829d05a901fe7f48d81000a0a0c6e9863d019238bc038405b99a2016c04a809e80b702940e78ba11b662e8c03f8005006e09fc6a48315060e0c4c6eb8d931a0e368c09c8393004a2274270805a813f09ec04f8def04921e2204fc27b1aba09246e98789116e4bec6e88c0b0c120bec6e54095849209ec3ab87891baa37bc1558d5c8123021407e805580aa1daa042cacf001901c63278aea80a30814342801e808b0014022802f058602cc0658051094601c415d8807012101c652b8865076e296c073827120622662028c05105764cac52b8fa3076e296a028c80b0ffe3e8c1db872c808b00bc03281df008a0aec1cc8a57093a2972022c02f00ca202c02281df058601443ff93630f761c8c3d780f503c2021403880ed058a033406280b3012a3344087921b056e375471988a51ab9025606883d70e5e4d942b34085805a077a038c02f0586014402281df00ca02cc303828300e2007c16982bf10161ffc0f0836f0aae35246b787b10f1617a422b844108863fc40e240718586014414180450379014602281df005e019404282c703c1011616188b5008a369c022802f0586014403880cb0a7e135c13584ce80e301c46d140918ffe0edc39680e70c3e09c481840718c9e1264251848d003e2a0c94a8a7e80a30114028835f1b490196296856e80a30b0c45a85cd056e019402880cb0182144412b4051858622d42e682b7008a01c412b86b504d6148c1638db31ab20144666407184fe35a2032c2c3116a173415b80450122355c90785c50185011602280651fae15ec03840918bde071a038cf9f0d52069a032c045259e0b0c45a80651b6e37841858d9680cb011496782c300e201946eb830b1b25019613580c50196072c0868105079a0194665830b19a901c61af802f058622d402281cb173a2e6c6da80a71b661d249a284cf033e36c406580c504fe0244226810500ca3314367809e80cb1f0c08b805504bd00be01781f900e2095c3198065012a07e409240c9820e2b8c6c3864f1bbd0196017807100ca03b441080ce80cb07e409888b500ca00bc35e80c880cb01940808d56826300bc067807110421c9a067c1f900ca033c0928bff0262007c168817c826307e4032802f027a05e40678683026105e60fc807104ae00bc0bc866b0c6505f6038819103f2095c065417980ca2dec410802e827b07e40388257005e19b4319413197de2ffc707800c819f160c04ac09503fa080469f409580ca4f946a9407180e200bc04a80cf0d7a040685a8d42819f01c4064c06516f50256038806516f600bc03286bd1aad01c601781f9053e0b0a032c02f00e207e40178065012a1a0c09540718b8207e4922406580e235ec0388b91172600bc2e081f924b607cc360806480e300bc2e081f900e20254061d24500fd0256696802e80e300bc03880ed0b3e1c9c0fc82570b8207344bc866d003e091c168820f02de030c06493390d5a1af45b18b970b92100203fc603026101c60fc82c300e205e4241407180e207e4161802f1c661704065924504a6081c601407183f200bc2e08d2100e200bc10d81f9058638cc12484830196094c05f8207019e301a038c1f9248200be0fc809500e200bc68481011a7601fc12c820904aa1c0402c81cd01da0a54052802509a60abc91582cc80ff01fc0fa4091806e01640e680cb096a0b64048817f027a06140be832b260107d60178d0900e2040469d809504b200bc03881011a76095406d4101840607ec6a5407f80fe0a0c0ff40cf86c2040203fc265005f02540fc807f03ea00bc45a85ab019e095c30d841f0255033e0fc828101b625fc164402f819e07d403f8095005e07fc13f825901b507fe0fc82c28083402c125402f83ea01fc03881f9005e01040c882b1025501060fc8041259e0f3410682dd1bb5033e0fc80ce83eb0254038807f059611940fa81ff05b60b761858d9485b7080c1858d5480ff01c404a81f907e60b2c232807f03eb35841018dda80ff07e416181f9012a1d2403880411fae15dc03f81f505970b2c1068fd483eb15ec2bb81f48597) (ReplayFast.packedGroup 6 0x7cc7364041808e0a3401f804100ce45b496c93a68133337461180fb1925019e0cb803d0afe0744033850909a611540dd40678f2e012401e81a3042e07b410f8047007e01042d681d100ce15fc0cb87950685019e2bf857b08e21154074802907b209b437d805380ce08dc19f833d00a5019e197833500a705548774041807a00fc0f681a3009201042bf85ad03a2014c35281650dfa1b7a029c55f09de014c54286af00ce1452029c4d3270a05340294067832e05ec1dc80c5035501060cb809e807f00f405d8041007e065c0338baf257206aa033c1970aba16a40f681a3099a08bc7e686d50de6005c22383cf07b100fe020803d017615742d48047042e012401f92d90512133403387c90daa4ba4236825300ff02fc18a825080cf01042d480aa807f00fc2d480a7008200f405d822b0aba011c10f8217034601240d692b90182037c054862b04da3ffc3578236807f00f405d822b008e07b410b81a3035a04ac95c826d002e1e840f5803e808301045d78098808300f405d85a903da085c0d184cd045e028c13e828900fe010405880c70d2a065c0d58017031e0d5c1dc83d90b8e019a063c5f327a5010603f80a30512011c01e8217008101fe0518289007a02ec115804704da09f426682171b7a157410f81ed034601240608237237e06a40cd80fd033218ac0498fff0d1201fa060c05f039a1e82051c03d045e02ec115801f0aba01c4023821f042e068c02480c10506473c23680a3018e11ac0cc81450de61b5c83f40c7846a00b473c8ed9188a384472b8edf072a2b32060c03d008e085c02486e3087902ee023811b0519028e051896d0cba03b205bc54f013f45b496c81aa80e3011c01e821f042e01240fc80b7008e00f410f81ed042e068c024809f009200f40d1821703da087c0388049007a085c10f8b6106fa07e402381ed0346007c16880bb015901c60fc80710cf20df45b080ad12e202ee5ea8ba904162d7a038c1f900e102de3dc82a30175027e0fc826d0cf201c614787e7015a2fac3998b6a808f00f41078269043e07b410b81a30092004406581ad008e1f2404f80b704c601c439340b7819602dc7c981ad03de07c4009801500c6171c09b814d0352151455240b78352152c2a280ad866e4bb204fc049007a085c10f80cb0152098c0d6804703da068c04f850716b602b42d492b9014e052406f80170db6015c0b08333068902b606580a1814206b204fc0cb035a1f2494f86df009200f410b821f019602a40908263035a011c00881ed04fa4ae40a4814501be005c012806702ce04ec8c281a50db60e9c04f831e815308d416140a7899a45b444b403d807a032c0d68047018e16a46e3403d814e033c024803d016e15e41c88480807b029c0678049052a06342d4846f0ce2371c01e8f030879029e06786750cf2029c05685ad05ae137c05b8dc7035625f4004800b032e0302053c049014e02a407540ad819e19d402480ad019e19e407f8127016e089c2bd86a926f903fe067867901fa06a460b80b681fb065c1d640dd8fce27b45c040cfa05e0a5a064cb7916d603ec5bf40c783520b5c86a40c3997a33e407d8c6a818318ac02040b78086371a056c0eb01be06b412580470af2371a054c23f0486002c91740a7808608fa022c0450359029603f8212814711c4146403f874e461401f409f9d060d941b18ee2813b005c070409b852e02d204ac01f0f96129c1b987f481273a5c1b183611cfd024600f87cb094e23aa046c01f0f96124c0c5408585be076c14a405d80ba18aa03fc057060501c6906812a80b7021c03e802480ab18f4136405182b60a4a027cbf101fe2fda022c0470f39010640983ad014500d60ad8034806f0a5c146816f103e0f6201ac157096900a62df867d003d003600f828d1696124c0174003869a0f2a000c02f0002362c0028045000604340858c11190e00dc0068ddd040a014400f82830516176c6bb8d510082367c6b182191b5900366c5810d182208c46d64003800200140658153001a01540974001806a031c0008c11000600c4643812d005248246bb81b5013a098c14380b71aa21c5c38987410e1a37742cf8fbd1ac64d3c0e4804f1c3237942dd8246806300141444003806a031c00f800300b6032a001c02f006a031c00f8de30c9637740008c111b7a321c0d68275089e098c00187171f6a23cc6e780470f92168c6f38fd7062a3542000c035018e007c6de802f0246047464380010b1e378c32582751bba098c2fe40018246321c08e8cd70136359c6a8858b006209f405b8d770e2e00046f28315245a379c6b182a503d2377435c8dac806b00bc00280350c0e0a240388656806b00bc01a8c8700e306b41798109182225046d640359bc600140388dbd005e0a1413d8d511aee17bc01a8c110b320c546e78de70f9201fa01ac005050a35440628071003e0b7c6de803519ae23c408b8ef102d201fe1898d0c806b378c002827b1aee17bc1428d510b3601c400f802f00fe379433d900108521d4c6e787050f4600d203fc663245a37743a78d6280e300bc31e80710b1e378c3258ddd00fe203c1168dac80ff321c179810902263042038c02f094a127c253857309262d2c40f80050c0e0a1c13e82890cae35446bb81ad26860bcc084803101ba11d46088717245a044c4a0873f167a44146ee405b8b1e))) (q (q (ReplayFast.packedGroup 6 0x1ebc07a80650b0e00349b287fa80cb003481787f50fe213bc55587fd01a2030a006c00d00c9024612d82a080cb00440328091205e28da048c065013240bc4ef800511d6003406581a9035a037c03d81931506292c1b9809106aa0e1c586409980ca41cc0ee87f3013240bc5784065818e421403240c79422018c046838d0955019600680c7089202744c6800d000a032c4a3818708fe01941568052818f0ad400684d50fb2263450e8005109a032c12781ad061e01d47b9409d802e035a04bc16f0381018606385868083032c26687a11ffe04b201ac04107fe00d202fc20f06a1015e01e805e8087000c0218290809f00bc05e8129009e015c161401380c2004c0d981bf0b290186037850f02e21a5c348809c80ab015475a405f8066000c40f807280b3207c0194027832e003c0aa81ab0166033406281e5022100561b48154801b003400a8093001e0e240ea802701ba26ea00ad02f001a0384578400d802a0164006902f13bd00368178017001a28dc8528af0801b40bc277800c80b3005402c89c7001e017a013d0df004d017e4a3881d1439016600a80591056003c4a3898d0d4a059402f80610891017e7af87af2096027c4dd4059a1be11241c180ce804f033c2244015805240bc01e8033000a000c7ef8449002a025c02f40159fbe11240b7881f0126005401380b500de01a41c180e2802b01ac00a8273146d00560358093001e053c00a8af0804f005c0498a8313e6009c1bd80ce807f00fc02c4037806e016201ec03d00b100d601a8058806700cc02c400d801a016202ac05500b103862b8805881bb1c6402c40db8752016200fc01f00b103561b78058819f08e402c40c985720162063d38100b1030e4738058818306dc02c40bf8ece016205dc47300b102de1cf8058816335cc02c40af8dee0162056c4ed00b102ae27880588153232c02c40a781aa0162052d3e700b1028e31380588143118402c409fa0d2016204dd16300b1026681d8058812b484402c409385a60162048c2cf00b1023631280588117188c02c4085890a0162041c49700b101fe24d805880ef127c02c4071894e0162033c5cf00b10196250805880c70af402c402d802e009e01380588053003c017402782aa022a00ac38d01c5003e002800e8027168434881bf01c1003e02c849f094e129423f80650fea005c0078449005a004c34f89de8027016424f84a70fea009c2778c27146d003e02c847f094e129424f8fa302ee009c01487f5001e1e840738013002a277c3068a3700bf4274578405d82b2438c0b44059a05e05b202bc08300ee1d8a029c0590585013e00280cb02a501260089184808f075c081804e808305cc037403f8c7a026a01bc63d006d00f631e8296806b18f491f40338c7a0a32006c63d001900b631e8094805318f404840278c7a023200fc63d0b85000e8178003002e039c0138003007a133401f804703da068c0248033003e0a34136802d0aba0a546bd80170db602b402b83330d4a118c1a54027806a009c01e800303a60d4c01481a1032e0e9c8c292730d6e3722014c003002e00d41a98027018a012401e81a3042e07b410f8047007e074c11784cd008200a42ae87e505820ee43d081a700c608d413d83a7201a036a014c28d05be03b411a921700521adc03f80a280830314020828d01e20b7c9904041818a005c0298353099a1574020823504f62b2435786ab0d4236f483f86f5014a0da4049405387720172020c05f08d626f40af862a806b009c0628003007a08bc266803f008e087c0f682170346012411b823b04f60b7c146855d006a01042c087e50bf6017c23584450c5607dc0af80530df90106001803d03a6087c0d184c709c6069a01ac1a12179009e01f80a08007009c96c857f000600d42bd80ab007a087c10b81a3009208cc0c48f511b31000e02480ab004e010c1e580030299009e020803f008e00f40f6804901d6019c01383f1016e0024005862b08fa17fc054402780ce009c146804680cf012401f8295008201c4023803d043e07b410b81a30aee029c31e822b013e19a416f8679010a03cc06e809909d6032403381f31ff202b40f88063067a0d22053c049007e15e40758f03007a011c1468049007e029a054c049007e02a407540ab8156012401f85ad25b203ac0138047008200f40f685ff04820a341f893d3001218aa055c049007e16b496c80eb0b5a02a6125800b07e1029e0f680eb015e11f431c800b0f2e0fc204fc041008e00f410b80490456009c07985ad013e028e90a8252813f01fc33c8778810b18f404f4041807e01c401e821f042e0124020863d004e15e40428481013f19a433c8e471e9231ac3058f4a810b00f4020802703a216b42bb803f00e2011c10b8049013e028c14a80850cf23f4431e8d51190e378c6b88d628147012401f8041004e15e42408049007a085c0238071007e010401385ad03a2027c11580b301a211fc1ed82ad05be044438f87210f161ed40a88a8715063c94545409f8afe065c04f80c50685027e2bb863d052a02143348679013213ac03381f3043a070a033c067192e330463982ab1b21019e6b891b51cd9009e01e822b0c7a00fc0388047043e085c02492d907e20a54004800b004e19a416f867901e2030c04c91050e861eac45680670b2e174c2da8f4c80cf164c2e98cf70b66) (ReplayFast.packedGroup 6 0x34c06c81351d1236dc003875124a50056002825b205e00740328dbd0046000c010803f004a033402585a505321ab400a4025802e0c94005c0050016031417a4023802e085200ec017054e0014007902f003a009401c80cd0076021c69c803d00450076006902f003a37dc51e800f00fa00f4040802e804b0014006902f003a37dc51e801700f2003c16c80590fc200d451d8033004a023c02a4035806a0574817855d0002008401e819d0d4a145201ac00d205e288401a8001007a023c4fc8065015d00d600e902f001a37dc51e8a3b006600940478079001e01f400b808705b21f8402a402f803a019478a402580fe146c04080bd0126031c18b84d8801b01ec01a809b0f761ddc03c800d02ba05648c28030801b00d48178071005e00f412d8079004a06b40c480b300d20032012c005006a40bc038802f007a000c6fb8033049e01ec04d87bb0eee01e409f805d0286051c00b805b004a019c0318030806b001400880cb013a06b409f824f002e0c3c94f8147003201d40338063035215142a580651b7a006e81785371ee23dcc03085f50036060c1d8916d006a06c2033c07114260214888806504b605cc1ed8dbd0bea01ba02fc079009e1eec3bb803080a7014c03880a280a740bc02981af00ee017c05f8095075a0194788405f800a017c00080031bee2bdc03b81af075a019c03c80ce80cf0014000800301a2083a02fc005011a00040018df708fe029c04f80cb041e1fac3f781ad253e3dfc3eb8017027e051c06480190112099a029c005205e06bc4e0805f0142278c0008003075a3f7c4f380a7000a0234000800308fe014c1078067010226841318ec88143065481789c100be01cc05084f909f602d2058c005007a023c02b406780ce03243e987db20961e1c37484f70161034604080651e19029e0ca80a6819f01dc810876f00610036159800c802705d400940c784c20032061c181002503060728012817b036c00640bb802614bc00640b98d3e004a05bc2b5002502c6058800c816b004c29c800c815f02bc00940ab935a004a054c4ab0025029605480128147251c00940a18146003204cd0850025025e7fd800c81273834006408595620032041d03d002502061ee800c80ff1564006407b8aae003203cc093002501de1c0801280e70214006407180fe0032031c37f0025017e1c5801280a7018c00940458706004a020cf6b002500c61df80128053004c4e080a500e61dba000c041008a000401480530cb200c49a1805e800301040148001008a014c03b8119253e01c203bc045000203e42a680718d661b7a022c041103e01c4040838f04b605dc014800501960112038c0530052048c08e934301f10106020800c80a7014c01480bc80a70034014804100a501961b9801280b3134c25a81a880af00f405a8056809f03540064043801a01fc2ab82a88083020c0174021807a016200ac017205e1acc0df80b90d1a134409d804e80270034010801300ee010400a877b205e1a2c52c87af2096027c27f40158042010400a902f0d15005600a8043028a052c01080411006004c055807108a61f340b290e30c19005601080410c7e019400a804280cb0104010870308a5010e02080130042069c0d6819b032e114c055868b1f46010c2734041a1be003400980770082093c03280ab14b21ebc3d9904b21a6432c00b8079103a132203cc00d1ee64074034814301ee016a032c065205e20141278355203a01ec5254065a05e0fb440e870309f90106817875d0e9a02ac038847b09de1fb2009c005049e032c0d4929f035a152c2a28199008240bc04e8147002e0064012807500261d7403887ed00c23dc40b186ab023d004e020902f0022001406581ad027e027400b929f028e00640d48199049e009403a801309fa01848b680648027003400b807f14b2004c3d78073a096027a020c00d000a032c0d6813f0352064c008802110062054229902f0d16155c03f80710f9a01043bd8a5915621ebc10781b880833f7c00e804080e300342ab843f0141018612286970dbd013e01e86350065004e00685550ac2444455883db04b601f40b98f7100261af4039403f8102000c0374037807a00ba010c00d009e093c002816b205e008401b93e300c20e5c1cd88110d4a13f42ac851d028201fc8ea911115621ebc3d883db02de03047bf87b71fc6207c31a868f08c605840d481ad10c200e4039823d038200fc35e8a4a80c300340b5902f0042013c01b93e3000a018427e875d0176097428e879f0d4a01c406584630da601b431a4071a05e0184027875d02d6008427e8141032a06b43ce804500720194053855480cb003405d879f00ca1e6426d809680cb412c04f855480c30034010804f0aae01fc290834722be11ec27d81410e1d00de0068805255a2022010c00d000a46fc066801100ee40bc127816b002e4f8c0108037005d013e0068005009e01dc038404f801a005c1278005019606b41ab806100f2020c0274061802e010600280cb253e09340d485451fbe14a434c811f00060102006c00d00ca00443fd902f0fea0264030871c8133003403280110ff6001406587f1049e4a7c0d68147061e006403a8b170b0e3dcc3ff80b70fed0196817800d0fea019438e80ad0b0d01c601780031fbd019600687f100ca039c2244065801a40bc3fa807114b2)) (q (ReplayFast.packedGroup 4 0xc0008079000a0da40164005800a00040228369000601e401887730e42002400b80268007004400180098002002c05b8a208007013c3dd87770002012402040018002013c3dd87770006002400840018002000c0088079001a0114054808d14b900360038003002201e4007819700d6045436380308003001c0028003002201e4007819702ca157c35283530d8e00c408a806900da015c0b7800117ba007c05f8f08801702640034003800e02640058045000628ec039808b014a1fbc3c9809709ee01940414003800a001c0058001000602e47ef8a3c801701ec03280aa801301e40614007a05e00140298009000e264c038800b131e00040018fdf132229643d7904b013e261a005c009000e014c05d8986801340bc003800b0022002402f400b80ca00a2004c005002e40bc0088079032e001c1bd81550356010c2e8400780a60014817800d000e00440658857013a093c0d481ad253e01942a58545028e0c3c00c80751b7a2854031801a800f0014817801d000e002400a825b02e600fc00580330aba01946de80b10d661ab435e81e3149e13440284015801e40bc01b400ba1be0242003c023205e003400b829b003a0194003803d0029001e002800b10b2215403c800f0002302c75f8d33147603bc015804719d612d413d8289009a) (ReplayFast.packedGroup 0 0x205e001c0008003001e001400980c1001202b45064009800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24601 : (runProg 6 (evenMask 217) (s24601,get4 s24601 0) p24601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h63 h64 h78 h80 h87 h90 h93 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s24601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3994 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,Z5212,Z995,Z995⟩,⟨Z1833,(R (R Z6768 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2725 113),Z7419,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z178,Z4332,Z178,Z178⟩,⟨Z1128,(R Z5391 u102 102),Z1128,Z1128⟩,⟨Z2050,(R (R Z6926 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2890,(R (R Z7588 u28 28) u94 94),Z2890,Z2890⟩⟩,⟨⟨Z359,Z4734,Z359,Z359⟩,⟨(R (R Z1302 u90 90) u93 93),Z5667,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2228 107),(R (R Z7177 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3322,(R (R Z7735 u28 28) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z606,Z4890,Z606,Z606⟩,⟨(R u29 Z1575 29),(R Z6168 u64 64),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2511 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4066 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z5253,Z1027,Z1027⟩,⟨Z1874,Z6789,Z1874,Z1874⟩,⟨Z2787,(R Z7447 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),(R Z4396 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5448,Z1155,Z1155⟩,⟨Z2066,Z6967,Z2066,Z2066⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7619,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z389,Z4779,Z389,Z389⟩,⟨(R Z1381 u28 28),Z5757,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2249 43),(R Z7239 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3395,(R Z7784 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u78 Z702 78),Z4947,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u63 Z1591 63),(R (R Z6270 u16 16) u80 80),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2550 113),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4206,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,Z5303,Z1078,Z1078⟩,⟨(R u45 Z1898 45),Z6823,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2843,(R Z7478 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z275 78),Z4500,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1212,Z5488,Z1212,Z1212⟩,⟨(R Z2097 u102 102),(R Z7035 u64 64),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u124 Z3098 124),(R Z7655 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4807,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1407,Z5797,Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3495,Z7834,Z3495,Z3495⟩⟩,⟨⟨(R Z775 u80 80),(R Z4974 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6372,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z7372 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4254,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1105,Z5353,Z1105,Z1105⟩,⟨(R Z2017 u47 47),Z6863,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2872,(R Z7533 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z330,Z4604,Z330,Z330⟩,⟨Z1241,(R Z5547 u87 87),Z1241,Z1241⟩,⟨Z2197,(R Z7098 u94 94),Z2197,Z2197⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7688 u28 28) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4861,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1467 29),Z5984,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨Z2435,(R (R Z7318 u16 16) u80 80),Z2435,Z2435⟩,Z3574⟩,⟨⟨Z932,(R Z5032 u102 102),Z932,Z932⟩,⟨Z1755,(R Z6580 u94 94),Z1755,Z1755⟩,⟨(R u124 Z2671 124),(R (R Z7393 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,Z5217,Z1002,Z1002⟩,⟨Z1850,(R (R Z6772 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2750,Z7426,Z2750,Z2750⟩⟩,⟨⟨Z184,Z4344,Z184,Z184⟩,⟨Z1137,Z5399,Z1137,Z1137⟩,⟨Z2054,Z6933,Z2054,Z2054⟩,⟨(R u113 Z2934 113),(R Z7599 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,Z4741,Z366,Z366⟩,⟨(R u26 Z1313 26),Z5676,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2234 107),(R (R Z7183 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3339,(R Z7756 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z613 u80 80),Z4925,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 Z1579 63),(R (R Z6234 u16 16) u80 80),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2516 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4088,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,Z5270,Z1031,Z1031⟩,⟨Z1879,(R Z6797 u94 94),Z1879,Z1879⟩,⟨(R u63 Z2807 63),(R Z7453 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4404 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1164,(R Z5465 u102 102),Z1164,Z1164⟩,⟨Z2072,(R Z6981 u64 64),Z2072,Z2072⟩,⟨(R u107 Z3045 107),Z7627,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z398,Z4787,Z398,Z398⟩,⟨Z1387,(R Z5764 u102 102),Z1387,Z1387⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7248 u28 28) u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3434,(R (R Z7790 u64 64) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),Z4957,(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z721 78) u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),Z6302,(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2554 113),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4218,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1093 u93 93),Z5318,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1936 109),(R Z6843 u28 28),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2850,Z7483,Z2850,Z2850⟩⟩,⟨⟨Z285,(R Z4560 u102 102),Z285,Z285⟩,⟨Z1216,(R Z5522 u87 87),Z1216,Z1216⟩,⟨(R Z2101 u102 102),(R (R Z7056 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u124 Z3102 124),Z7660,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4816 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1411,(R Z5817 u102 102),Z1411,Z1411⟩,⟨(R u109 Z2323 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3501,(R Z7845 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4997,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1669,(R Z6454 u28 28),Z1669,Z1669⟩,⟨(R u113 Z2617 113),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3813⟩⟩,⟨⟨⟨Z141,Z4266,Z141,Z141⟩,⟨Z1109,Z5358,Z1109,Z1109⟩,⟨(R Z2022 u47 47),Z6874,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2876,Z7539,Z2876,Z2876⟩⟩,⟨⟨Z341,(R Z4628 u102 102),Z341,Z341⟩,⟨Z1245,(R Z5554 u87 87),Z1245,Z1245⟩,⟨(R Z2204 u110 110),(R Z7138 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7696 u28 28) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z559,(R Z4868 u102 102),Z559,Z559⟩,⟨(R u29 Z1483 29),Z6012,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z7322 u16 16) u28 28) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3591⟩,⟨⟨Z959,Z5047,Z959,Z959⟩,⟨(R Z1778 u102 102),Z6664,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2677,Z7399,Z2677,Z2677⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1017,(R (R Z5227 u87 87) u102 102),Z1017,Z1017⟩,⟨Z1859,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1859,Z1859⟩,⟨(R u126 Z2762 126),(R Z7433 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z188,Z4352,Z188,Z188⟩,⟨(R Z1145 u94 94),(R (R Z5423 u87 87) u102 102),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2058,Z6942,Z2058,Z2058⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7603 u94 94),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z377 u16 16),Z4746,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1317 26),Z5689,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2239 107),(R Z7192 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3359,(R Z7773 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z617 u80 80),Z4931,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1583 29),(R (R Z6246 u16 16) u80 80),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u113 Z2521 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4102,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,Z5278,Z1035,Z1035⟩,⟨Z1884,(R Z6809 u94 94),Z1884,Z1884⟩,⟨(R Z2834 u127 127),(R Z7458 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z244,Z4476,Z244,Z244⟩,⟨Z1204,Z5469,Z1204,Z1204⟩,⟨Z2083,(R Z7004 u94 94),Z2083,Z2083⟩,⟨(R u124 Z3087 124),(R (R Z7643 u28 28) u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4793,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1391,Z5774,Z1391,Z1391⟩,⟨(R u107 Z2275 107),(R Z7257 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3462,(R (R Z7796 u64 64) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4961,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),(R Z6314 u94 94),(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2558 113),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4228,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1097,(R Z5328 u87 87),Z1097,Z1097⟩,⟨Z1962,(R Z6851 u94 94),Z1962,Z1962⟩,⟨Z2859,(R Z7503 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z300,Z4570,Z300,Z300⟩,⟨Z1220,(R Z5526 u87 87),Z1220,Z1220⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7062 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7675,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4821 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1447,(R Z5824 u102 102),Z1447,Z1447⟩,⟨(R u109 Z2327 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5014,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1677 u80 80) u94 94),Z6470,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R Z2650 u60 60),(R (R Z7383 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3825⟩⟩,⟨⟨⟨Z161,Z4280,Z161,Z161⟩,⟨Z1113,Z5376,Z1113,Z1113⟩,⟨Z2032,(R Z6892 u94 94),Z2032,Z2032⟩,⟨Z2880,Z7570,Z2880,Z2880⟩⟩,⟨⟨(R Z349 u87 87),Z4652,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1249 u87 87),(R (R Z5561 u87 87) u102 102),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2214 43),(R Z7142 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7703 u94 94),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4872,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R u29 Z1492 29) u61 61),(R Z6068 u94 94),(R (R u29 Z1492 29) u61 61),(R (R u29 Z1492 29) u61 61)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7327 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3616⟩,⟨⟨(R Z984 u87 87),Z5198,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1782 u102 102),(R Z6722 u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2694 49),Z7406,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4054,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5248,Z1023,Z1023⟩,⟨Z1867,(R Z6783 u28 28),Z1867,Z1867⟩,⟨Z2773,Z7442,Z2773,Z2773⟩⟩,⟨⟨Z193,(R Z4386 u87 87),Z193,Z193⟩,⟨Z1151,Z5444,Z1151,Z1151⟩,⟨Z2062,Z6959,Z2062,Z2062⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7612,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z382,Z4772,Z382,Z382⟩,⟨(R u26 Z1327 26),(R Z5753 u102 102),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2243 43),(R Z7201 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3378,(R Z7779 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4938 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u63 (R u29 Z1587 29) 63),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u63 (R u29 Z1587 29) 63),(R u63 (R u29 Z1587 29) 63)⟩,⟨(R u49 Z2528 49),(R (R Z7351 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4192,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1040,(R Z5288 u102 102),Z1040,Z1040⟩,⟨Z1888,Z6814,Z1888,Z1888⟩,⟨(R (R Z2838 u87 87) u127 127),Z7469,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z270,Z4492,Z270,Z270⟩,⟨Z1208,Z5476,Z1208,Z1208⟩,⟨Z2093,(R Z7015 u64 64),Z2093,Z2093⟩,⟨(R u124 Z3093 124),(R (R Z7651 u28 28) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4803,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R Z5790 u102 102),Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R Z7271 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3467,Z7819,Z3467,Z3467⟩⟩,⟨⟨(R Z750 u47 47),(R Z4970 u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1647 u28 28) u64 64),Z6332,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2588 49),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4235,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R Z5333 u87 87),Z1101,Z1101⟩,⟨Z1967,Z6856,Z1967,Z1967⟩,⟨Z2867,(R (R Z7522 u28 28) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z310,Z4594,Z310,Z310⟩,⟨Z1226,(R (R Z5543 u87 87) u102 102),Z1226,Z1226⟩,⟨Z2176,(R Z7073 u94 94),Z2176,Z2176⟩,⟨(R u126 Z3195 126),(R Z7681 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4844,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 Z1457 124),Z5970,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2334 45),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3546⟩,⟨⟨Z921,Z5022,Z921,Z921⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6490 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2665 124),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3830⟩⟩,⟨⟨⟨Z174,(R Z4314 u87 87),Z174,Z174⟩,⟨Z1122,Z5383,Z1122,Z1122⟩,⟨Z2046,(R (R Z6920 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2886,(R Z7577 u64 64),Z2886,Z2886⟩⟩,⟨⟨Z353,Z4676,Z353,Z353⟩,⟨Z1253,(R Z5573 u87 87),Z1253,Z1253⟩,⟨(R u43 Z2223 43),(R Z7166 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3308 124),Z7720,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z593,(R Z4879 u102 102),Z593,Z593⟩,⟨(R u26 Z1530 26),(R Z6098 u64 64),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2507 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩,⟨⟨Z989,Z5203,Z989,Z989⟩,⟨(R u107 Z1818 107),(R Z6747 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2714 113),(R Z7414 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3996 u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z996,Z5213,Z996,Z996⟩,⟨Z1837,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2726 113),(R Z7422 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z179,(R Z4338 u102 102),Z179,Z179⟩,⟨Z1131,(R Z5392 u102 102),Z1131,Z1131⟩,⟨Z2051,(R (R Z6927 u16 16) u80 80),Z2051,Z2051⟩,⟨Z2891,(R Z7589 u28 28),Z2891,Z2891⟩⟩,⟨⟨Z360,Z4736,Z360,Z360⟩,⟨(R Z1304 u90 90),Z5668,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2229 107),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3325,(R (R Z7739 u28 28) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z607,Z4894,Z607,Z607⟩,⟨(R u63 (R u29 Z1576 29) 63),Z6174,(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,⟨(R u113 Z2512 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4068 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1028,Z5254,Z1028,Z1028⟩,⟨Z1875,(R Z6792 u64 64),Z1875,Z1875⟩,⟨(R u63 Z2795 63),(R Z7448 u28 28),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4398 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1158,Z5449,Z1158,Z1158⟩,⟨Z2067,(R Z6970 u64 64),Z2067,Z2067⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7620,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z391,Z4780,Z391,Z391⟩,⟨(R Z1382 u28 28),(R Z5761 u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2251 43),Z7240,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3399,(R (R Z7786 u64 64) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z4952 u87 87),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R u63 Z1592 63),(R (R Z6272 u16 16) u80 80),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2551 113),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4208,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5313 u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u45 Z1899 45),Z6824,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2844,Z7479,Z2844,Z2844⟩⟩,⟨⟨Z276,Z4554,Z276,Z276⟩,⟨Z1213,Z5489,Z1213,Z1213⟩,⟨(R Z2098 u102 102),(R (R Z7053 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u124 Z3099 124),(R Z7656 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z486 78),Z4808,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1408,Z5798,Z1408,Z1408⟩,⟨(R u109 Z2320 109),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3496,(R Z7836 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z776,(R Z4975 u87 87),Z776,Z776⟩,⟨Z1656,Z6384,Z1656,Z1656⟩,⟨(R u113 Z2613 113),(R (R Z7373 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4256,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1106,Z5354,Z1106,Z1106⟩,⟨(R Z2018 u47 47),Z6865,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2873,(R Z7534 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z331,Z4608,Z331,Z331⟩,⟨Z1242,(R (R Z5551 u87 87) u102 102),Z1242,Z1242⟩,⟨Z2201,(R Z7109 u94 94),Z2201,Z2201⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7689 u28 28),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4862,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1468 29),(R Z5992 u28 28),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3575⟩,⟨⟨(R Z933 u90 90),Z5037,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1771,(R Z6588 u94 94),Z1771,Z1771⟩,⟨(R u124 Z2672 124),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4016,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,Z5218,Z1005,Z1005⟩,⟨Z1853,(R (R Z6773 u16 16) u80 80),Z1853,Z1853⟩,⟨(R Z2756 u62 62),Z7428,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z185,Z4346,Z185,Z185⟩,⟨Z1140,Z5403,Z1140,Z1140⟩,⟨Z2055,Z6934,Z2055,Z2055⟩,⟨(R u113 Z2937 113),(R Z7600 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z369,Z4742,Z369,Z369⟩,⟨(R u26 Z1314 26),(R Z5681 u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2235 107),(R (R Z7186 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3351,(R (R Z7762 u28 28) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z614 u80 80),Z4927,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1580,(R (R Z6236 u16 16) u80 80),Z1580,Z1580⟩,⟨(R u113 Z2517 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4090 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,Z5271,Z1032,Z1032⟩,⟨Z1880,Z6801,Z1880,Z1880⟩,⟨Z2810,(R Z7455 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z233 65),(R Z4406 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1167,Z5466,Z1167,Z1167⟩,⟨Z2080,(R Z6983 u94 94),Z2080,Z2080⟩,⟨(R u124 Z3082 124),(R Z7629 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4789,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1388,Z5768,Z1388,Z1388⟩,⟨(R u107 Z2272 107),(R Z7251 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3437,(R Z7791 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4958 u102 102),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R (R Z1621 u93 93) u127 127),Z6304,(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u113 Z2555 113),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3738⟩⟩,⟨⟨⟨Z87,Z4220,Z87,Z87⟩,⟨(R (R Z1094 u87 87) u93 93),Z5321,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z1939 u102 102),(R (R Z6847 u28 28) u64 64),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2852,(R Z7488 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z287 78),Z4564,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1217,(R Z5523 u87 87),Z1217,Z1217⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7057 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3103 124),Z7667,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4817 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1412,(R Z5818 u102 102),Z1412,Z1412⟩,⟨(R u109 Z2324 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3506,(R Z7847 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4998,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z6456 u28 28),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2626,(R (R Z7377 u16 16) u80 80),Z2626,Z2626⟩,Z3816⟩⟩,⟨⟨⟨Z158,Z4268,Z158,Z158⟩,⟨Z1110,Z5359,Z1110,Z1110⟩,⟨Z2025,(R Z6877 u64 64),Z2025,Z2025⟩,⟨Z2877,(R Z7560 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z344,(R Z4630 u102 102),Z344,Z344⟩,⟨Z1246,(R Z5555 u87 87),Z1246,Z1246⟩,⟨(R u43 Z2210 43),(R Z7139 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7697 u94 94),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z565,Z4869,Z565,Z565⟩,⟨(R (R u29 Z1488 29) u61 61),(R Z6026 u64 64),(R (R u29 Z1488 29) u61 61),(R (R u29 Z1488 29) u61 61)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z7323 u16 16) u80 80) u94 94),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3595⟩,⟨⟨Z970,Z5193,Z970,Z970⟩,⟨(R Z1779 u102 102),(R Z6686 u64 64),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2681,(R Z7401 u28 28),Z2681,Z2681⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4030,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1020,(R Z5229 u87 87),Z1020,Z1020⟩,⟨Z1862,Z6779,Z1862,Z1862⟩,⟨Z2764,(R Z7434 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z189,(R Z4374 u87 87),Z189,Z189⟩,⟨(R Z1146 u94 94),(R Z5425 u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2059,(R Z6945 u64 64),Z2059,Z2059⟩,⟨(R u124 Z2975 124),(R (R Z7604 u64 64) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4747,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1324 26),Z5693,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2240 107),(R Z7193 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3372,(R (R Z7775 u64 64) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z618,Z4932,Z618,Z618⟩,⟨(R u29 Z1584 29),(R (R Z6248 u16 16) u80 80),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2523 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,Z5280,Z1037,Z1037⟩,⟨Z1885,Z6811,Z1885,Z1885⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7459 u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z247,Z4480,Z247,Z247⟩,⟨Z1205,(R Z5473 u102 102),Z1205,Z1205⟩,⟨Z2084,(R Z7005 u94 94),Z2084,Z2084⟩,⟨(R u124 Z3089 124),(R Z7644 u28 28),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4794,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1392,Z5775,Z1392,Z1392⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7259 u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3463,Z7797,Z3463,Z3463⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4962,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1625,(R Z6316 u94 94),Z1625,Z1625⟩,⟨Z2575,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2575,Z2575⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4232,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1098,(R Z5330 u87 87),Z1098,Z1098⟩,⟨Z1964,(R Z6852 u94 94),Z1964,Z1964⟩,⟨(R Z2864 u64 64),Z7506,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z304,Z4572,Z304,Z304⟩,⟨Z1221,(R Z5527 u87 87),Z1221,Z1221⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7065 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z3185 126),Z7676,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4822 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 Z1448 124),(R Z5828 u102 102),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7308 u16 16) u80 80),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3525⟩,⟨⟨Z883,Z5015,Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6472,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2651,(R (R Z7384 u16 16) u80 80),Z2651,Z2651⟩,Z3826⟩⟩,⟨⟨⟨Z164,(R Z4284 u102 102),Z164,Z164⟩,⟨Z1114,Z5377,Z1114,Z1114⟩,⟨Z2035,(R Z6900 u64 64),Z2035,Z2035⟩,⟨Z2881,Z7571,Z2881,Z2881⟩⟩,⟨⟨(R Z350 u87 87),Z4656,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1250 u87 87),(R Z5567 u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2217 43),(R (R Z7144 u64 64) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u126 Z3304 126),(R (R Z7704 u64 64) u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4876 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u29 (R u26 Z1520 26) 29),Z6070,(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7328 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3617⟩,⟨⟨(R Z985 u87 87),(R Z5200 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1784,(R Z6730 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2708 113),(R Z7410 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1024,Z5249,Z1024,Z1024⟩,⟨Z1869,(R Z6784 u94 94),Z1869,Z1869⟩,⟨(R u126 Z2775 126),(R Z7443 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4388 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1152,Z5445,Z1152,Z1152⟩,⟨Z2063,Z6960,Z2063,Z2063⟩,⟨(R u126 Z2989 126),Z7613,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z383,Z4774,Z383,Z383⟩,⟨(R (R u26 Z1330 26) u28 28),Z5754,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2244 43),(R Z7229 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3388,(R (R Z7781 u64 64) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4940,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u63 (R u29 Z1588 29) 63),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,⟨(R u49 Z2529 49),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4194,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,Z5293,Z1041,Z1041⟩,⟨Z1889,(R Z6817 u64 64),Z1889,Z1889⟩,⟨(R (R Z2839 u87 87) u127 127),Z7470,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z271 u14 14),Z4494,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1209,(R Z5481 u102 102),Z1209,Z1209⟩,⟨Z2094,Z7023,Z2094,Z2094⟩,⟨(R u124 Z3094 124),(R Z7652 u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4804,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,(R Z5791 u102 102),Z1397,Z1397⟩,⟨(R u45 Z2301 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3488,(R Z7822 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4971 u87 87) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6336,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2602 113),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4236,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,(R Z5334 u87 87),Z1102,Z1102⟩,⟨Z1969,Z6857,Z1969,Z1969⟩,⟨Z2868,(R Z7523 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z320,Z4596,Z320,Z320⟩,⟨Z1238,(R Z5544 u87 87),Z1238,Z1238⟩,⟨Z2177,Z7077,Z2177,Z2177⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7682,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4845,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 Z1458 124),Z5972,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7312 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3547⟩,⟨⟨Z922,Z5024,Z922,Z922⟩,⟨Z1731,(R Z6498 u94 94),Z1731,Z1731⟩,⟨Z2667,(R (R Z7390 u16 16) u80 80),Z2667,Z2667⟩,Z3831⟩⟩,⟨⟨⟨Z175,Z4322,Z175,Z175⟩,⟨Z1124,Z5384,Z1124,Z1124⟩,⟨Z2047,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2047,Z2047⟩,⟨Z2887,(R Z7579 u94 94),Z2887,Z2887⟩⟩,⟨⟨Z354,Z4680,Z354,Z354⟩,⟨Z1254,(R Z5577 u87 87),Z1254,Z1254⟩,⟨(R u43 Z2224 43),(R Z7169 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3309 124),(R Z7722 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z594,Z4884,Z594,Z594⟩,⟨Z1572,(R (R Z6108 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩,⟨⟨Z990,Z5204,Z990,Z990⟩,⟨(R u107 Z1819 107),(R (R Z6764 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2718 113),Z7416,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4004,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z999,(R Z5214 u102 102),Z999,Z999⟩,⟨Z1844,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1844,Z1844⟩,⟨Z2731,(R Z7424 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z180,(R Z4340 u102 102),Z180,Z180⟩,⟨Z1133,(R Z5393 u102 102),Z1133,Z1133⟩,⟨Z2052,(R (R Z6928 u16 16) u80 80),Z2052,Z2052⟩,⟨Z2892,(R (R Z7596 u28 28) u64 64),Z2892,Z2892⟩⟩,⟨⟨Z363,(R Z4737 u87 87),Z363,Z363⟩,⟨(R (R Z1305 u90 90) u93 93),Z5673,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2230 107),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3328,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z611,Z4922,Z611,Z611⟩,⟨Z1577,Z6190,Z1577,Z1577⟩,⟨(R u113 Z2513 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4082,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1029,Z5268,Z1029,Z1029⟩,⟨Z1876,Z6794,Z1876,Z1876⟩,⟨(R u63 Z2796 63),(R Z7451 u28 28),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4400 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1160,Z5450,Z1160,Z1160⟩,⟨Z2068,(R Z6973 u94 94),Z2068,Z2068⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7622 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z392,Z4784,Z392,Z392⟩,⟨(R Z1383 u28 28),(R Z5762 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2269 107),Z7246,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3432,(R Z7787 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4954,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1604,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1604,Z1604⟩,⟨(R u113 Z2552 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4214,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5315,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 Z1930 109),(R Z6828 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2846,Z7480,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z281 78),Z4556,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1214,Z5494,Z1214,Z1214⟩,⟨(R Z2099 u102 102),(R (R Z7054 u16 16) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u124 Z3100 124),(R Z7658 u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z492 78),Z4809,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1409,Z5803,Z1409,Z1409⟩,⟨(R u109 Z2321 109),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3498,Z7837,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4992,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1658,Z6420,Z1658,Z1658⟩,⟨(R u113 Z2614 113),(R (R Z7374 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4258 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R Z5355 u102 102),Z1107,Z1107⟩,⟨(R Z2020 u47 47),Z6866,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2874,(R Z7536 u94 94),Z2874,Z2874⟩⟩,⟨⟨Z333,(R Z4624 u102 102),Z333,Z333⟩,⟨Z1243,(R Z5552 u87 87),Z1243,Z1243⟩,⟨(R Z2202 u110 110),(R Z7117 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7691 u28 28),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4863,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1471 29),Z6000,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7320 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3578⟩,⟨⟨(R Z934 u90 90),Z5038,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1772,Z6610,Z1772,Z1772⟩,⟨Z2673,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2673,Z2673⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4020 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,(R Z5223 u87 87),Z1008,Z1008⟩,⟨Z1856,(R (R Z6774 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2757,Z7429,Z2757,Z2757⟩⟩,⟨⟨Z186,Z4348,Z186,Z186⟩,⟨(R Z1142 u94 94),(R Z5419 u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2056,Z6935,Z2056,Z2056⟩,⟨Z2942,(R Z7601 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z372,(R Z4743 u102 102),Z372,Z372⟩,⟨(R u26 Z1315 26),(R Z5682 u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2237 107),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3353,(R Z7769 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z615,(R Z4929 u102 102),Z615,Z615⟩,⟨(R u63 Z1581 63),(R (R Z6242 u16 16) u80 80),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2518 113),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4092 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1033,Z5272,Z1033,Z1033⟩,⟨Z1881,(R Z6805 u64 64),Z1881,Z1881⟩,⟨Z2816,(R Z7456 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z237 65),(R Z4408 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,Z5467,Z1201,Z1201⟩,⟨Z2081,(R Z7002 u94 94),Z2081,Z2081⟩,⟨(R u124 Z3083 124),(R Z7634 u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4790,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1389,Z5769,Z1389,Z1389⟩,⟨(R u107 Z2273 107),(R Z7255 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3439,(R (R Z7793 u64 64) u94 94),Z3439,Z3439⟩⟩,⟨⟨(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),Z4959,(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z723 78) u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),Z6306,(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4222 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z5322,Z1095,Z1095⟩,⟨Z1955,(R Z6849 u94 94),Z1955,Z1955⟩,⟨Z2853,Z7489,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z290 78),Z4566,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1218,(R (R Z5524 u87 87) u102 102),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3104 124),Z7673,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4819 u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1445,(R Z5819 u102 102),Z1445,Z1445⟩,⟨(R u109 Z2325 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3517,(R Z7850 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5012,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z6458 u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2628,(R (R Z7378 u16 16) u80 80),Z2628,Z2628⟩,Z3817⟩⟩,⟨⟨⟨Z159,Z4274,Z159,Z159⟩,⟨Z1111,Z5373,Z1111,Z1111⟩,⟨Z2026,(R Z6880 u64 64),Z2026,Z2026⟩,⟨Z2878,(R Z7565 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z347 u87 87),(R Z4632 u102 102),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1247,(R (R Z5559 u87 87) u102 102),Z1247,Z1247⟩,⟨(R u43 Z2212 43),(R Z7140 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u124 Z3301 124) 126),(R Z7699 u94 94),(R u126 (R u124 Z3301 124) 126),(R u126 (R u124 Z3301 124) 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4870,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R u29 Z1489 29) u61 61),(R Z6028 u64 64),(R (R u29 Z1489 29) u61 61),(R (R u29 Z1489 29) u61 61)⟩,⟨(R Z2482 u110 110),(R (R Z7324 u16 16) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3613⟩,⟨⟨Z971,(R Z5194 u87 87),Z971,Z971⟩,⟨(R Z1780 u102 102),(R Z6688 u64 64),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2682 49),(R Z7402 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,(R Z5230 u87 87),Z1021,Z1021⟩,⟨Z1863,Z6780,Z1863,Z1863⟩,⟨(R u126 Z2769 126),(R Z7435 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z190,(R Z4376 u87 87),Z190,Z190⟩,⟨(R Z1147 u94 94),(R Z5426 u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2060,(R Z6950 u94 94),Z2060,Z2060⟩,⟨(R u126 Z2978 126),Z7608,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z379 u16 16),Z4769,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1325 26),Z5694,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2241 107),Z7194,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3373,(R Z7776 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4933,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1585 29) 63),(R (R Z6252 u16 16) u80 80),(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,⟨(R u49 Z2525 49),(R (R Z7348 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4108,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,(R Z5286 u102 102),Z1038,Z1038⟩,⟨Z1886,Z6812,Z1886,Z1886⟩,⟨(R Z2836 u87 87),(R (R Z7460 u64 64) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z263,(R Z4484 u102 102),Z263,Z263⟩,⟨Z1206,Z5474,Z1206,Z1206⟩,⟨Z2085,(R Z7006 u94 94),Z2085,Z2085⟩,⟨(R u124 Z3090 124),(R Z7646 u28 28),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z406,Z4795,Z406,Z406⟩,⟨Z1393,Z5779,Z1393,Z1393⟩,⟨(R u107 Z2277 107),(R Z7263 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3464,Z7798,Z3464,Z3464⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4967 u87 87),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1627,Z6328,Z1627,Z1627⟩,⟨(R u49 Z2576 49),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4233,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,(R Z5331 u87 87),Z1099,Z1099⟩,⟨Z1965,(R Z6853 u94 94),Z1965,Z1965⟩,⟨(R Z2865 u64 64),Z7507,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z308,Z4576,Z308,Z308⟩,⟨Z1223,(R Z5528 u87 87),Z1223,Z1223⟩,⟨Z2155,(R (R Z7066 u16 16) u80 80),Z2155,Z2155⟩,⟨(R u126 Z3186 126),Z7678,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4839,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u124 Z1449 124),Z5843,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2330 45),(R (R Z7309 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3528⟩,⟨⟨(R u26 Z894 26),Z5016,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6474,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u124 Z2659 124),(R (R Z7385 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3827⟩⟩,⟨⟨⟨Z172,Z4294,Z172,Z172⟩,⟨Z1115,Z5378,Z1115,Z1115⟩,⟨Z2043,(R (R Z6917 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2882,Z7573,Z2882,Z2882⟩⟩,⟨⟨(R Z351 u87 87),Z4660,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1251 u87 87),(R Z5568 u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2218 43),(R Z7151 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z3305 126),Z7708,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4877 u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1521 29),Z6072,(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R Z2486 u80 80),(R (R Z7329 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3618⟩,⟨⟨Z986,Z5201,Z986,Z986⟩,⟨(R u43 Z1789 43),(R (R Z6732 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),Z7411,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z5250 u102 102),Z1025,Z1025⟩,⟨Z1870,Z6786,Z1870,Z1870⟩,⟨(R u126 Z2778 126),(R (R Z7444 u28 28) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4392 u87 87) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1153,(R Z5446 u102 102),Z1153,Z1153⟩,⟨Z2064,(R Z6962 u94 94),Z2064,Z2064⟩,⟨Z2999,Z7614,Z2999,Z2999⟩⟩,⟨⟨Z385,Z4775,Z385,Z385⟩,⟨Z1360,Z5755,Z1360,Z1360⟩,⟨(R u43 Z2246 43),Z7232,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3392,(R Z7782 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u109 Z657 109),Z4942,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1589,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1589,Z1589⟩,⟨(R u49 Z2532 49),(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4196,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z5298,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1890,(R Z6819 u28 28),Z1890,Z1890⟩,⟨Z2840,Z7474,Z2840,Z2840⟩⟩,⟨⟨(R Z272 u14 14),Z4496,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1210,(R Z5482 u102 102),Z1210,Z1210⟩,⟨Z2095,(R Z7030 u64 64),Z2095,Z2095⟩,⟨(R u124 Z3096 124),(R Z7653 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z455,(R Z4805 u102 102),Z455,Z455⟩,⟨Z1401,(R Z5792 u102 102),Z1401,Z1401⟩,⟨(R u45 Z2310 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3489,Z7823,Z3489,Z3489⟩⟩,⟨⟨(R Z773 u80 80),(R Z4972 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6346 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4238,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1103,(R Z5335 u87 87),Z1103,Z1103⟩,⟨Z1996,Z6858,Z1996,Z1996⟩,⟨Z2869,(R Z7526 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z323,Z4600,Z323,Z323⟩,⟨Z1239,(R Z5545 u87 87),Z1239,Z1239⟩,⟨Z2178,(R Z7081 u64 64),Z2178,Z2178⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7684 u64 64),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4859,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1459 124),Z5976,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7314 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3569⟩,⟨⟨(R Z930 u90 90),(R Z5030 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1742,(R Z6546 u28 28),Z1742,Z1742⟩,⟨(R u124 Z2668 124),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3854⟩⟩,⟨⟨⟨Z176,Z4324,Z176,Z176⟩,⟨Z1125,Z5385,Z1125,Z1125⟩,⟨Z2048,(R (R (R Z6923 u16 16) u80 80) u94 94),Z2048,Z2048⟩,⟨Z2888,Z7584,Z2888,Z2888⟩⟩,⟨⟨Z356,Z4694,Z356,Z356⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5663,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z7173 u16 16) u80 80),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3310,(R Z7732 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z599,Z4885,Z599,Z599⟩,⟨(R u29 Z1573 29),Z6148,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩,⟨⟨Z992,(R Z5208 u87 87),Z992,Z992⟩,⟨(R u107 Z1827 107),(R (R Z6765 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),Z7417,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4010,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,Z5216,Z1001,Z1001⟩,⟨Z1849,(R (R Z6771 u16 16) u80 80),Z1849,Z1849⟩,⟨Z2734,(R Z7425 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z182,Z4342,Z182,Z182⟩,⟨Z1134,Z5398,Z1134,Z1134⟩,⟨Z2053,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2053,Z2053⟩,⟨(R u113 Z2928 113),(R Z7598 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z365,Z4739,Z365,Z365⟩,⟨(R u26 Z1312 26),Z5675,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2232 107),(R (R Z7182 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3337,(R (R Z7753 u28 28) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z612 u80 80),(R Z4923 u87 87),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1578,(R Z6198 u94 94),Z1578,Z1578⟩,⟨(R u113 Z2515 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3658⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨Z1030,(R Z5269 u102 102),Z1030,Z1030⟩,⟨Z1878,(R Z6796 u28 28),Z1878,Z1878⟩,⟨Z2797,(R (R Z7452 u28 28) u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z227 65),(R Z4402 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1161,Z5464,Z1161,Z1161⟩,⟨Z2069,Z6978,Z2069,Z2069⟩,⟨(R u107 Z3041 107),Z7623,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z395,(R Z4785 u87 87),Z395,Z395⟩,⟨(R Z1385 u28 28),(R Z5763 u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2270 107),(R Z7247 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3433,(R Z7788 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4956,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1619 u87 87) u93 93),Z6296,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4216,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u87 87),Z5317,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),(R (R Z6839 u28 28) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2847,(R Z7482 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z284 78),(R Z4558 u102 102),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1215,Z5499,Z1215,Z1215⟩,⟨Z2100,(R (R Z7055 u16 16) u80 80),Z2100,Z2100⟩,⟨(R u124 Z3101 124),(R (R Z7659 u64 64) u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4814 u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1410,Z5807,Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3500,Z7843,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4994 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1660,Z6428,Z1660,Z1660⟩,⟨(R u113 Z2616 113),(R (R Z7375 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3811⟩⟩,⟨⟨⟨Z139,(R Z4260 u87 87),Z139,Z139⟩,⟨Z1108,Z5357,Z1108,Z1108⟩,⟨(R Z2021 u47 47),Z6870,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2875,(R (R Z7538 u64 64) u94 94),Z2875,Z2875⟩⟩,⟨⟨Z335,(R Z4626 u102 102),Z335,Z335⟩,⟨Z1244,(R Z5553 u87 87),Z1244,Z1244⟩,⟨(R Z2203 u110 110),(R Z7129 u28 28),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7695 u28 28),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4864,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1477 29),Z6010,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7321 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3579⟩,⟨⟨Z941,Z5042,Z941,Z941⟩,⟨Z1773,Z6612,Z1773,Z1773⟩,⟨(R u124 Z2674 124),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R Z5225 u87 87),Z1016,Z1016⟩,⟨Z1858,(R (R Z6777 u16 16) u80 80),Z1858,Z1858⟩,⟨(R Z2759 u62 62),Z7430,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z187,Z4350,Z187,Z187⟩,⟨(R Z1143 u94 94),(R Z5421 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2057,(R Z6937 u94 94),Z2057,Z2057⟩,⟨Z2946,(R Z7602 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z375 u16 16),Z4745,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1316 26),(R Z5683 u102 102),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2238 107),Z7191,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3357,(R Z7772 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R Z616 u80 80),Z4930,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u63 Z1582 63),(R (R Z6244 u16 16) u80 80),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2520 113),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,Z5273,Z1034,Z1034⟩,⟨Z1882,Z6806,Z1882,Z1882⟩,⟨Z2819,(R Z7457 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z239 65),Z4474,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1203,Z5468,Z1203,Z1203⟩,⟨Z2082,(R Z7003 u94 94),Z2082,Z2082⟩,⟨(R u124 Z3085 124),Z7637,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4791 u102 102),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1390,Z5770,Z1390,Z1390⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7256 u28 28) u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3460,(R (R Z7795 u64 64) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z724,Z4960,Z724,Z724⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6312 u28 28),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2557 113),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4224 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z5323,Z1096,Z1096⟩,⟨Z1959,(R Z6850 u94 94),Z1959,Z1959⟩,⟨Z2856,(R Z7492 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R Z296 u102 102),Z4568,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1219,(R Z5525 u87 87),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7060 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7674,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z512,(R Z4820 u87 87),Z512,Z512⟩,⟨(R u124 Z1446 124),(R Z5823 u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2326 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3521⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5013 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1675 u80 80) u94 94),Z6464,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2647,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2647,Z2647⟩,Z3818⟩⟩,⟨⟨⟨Z160,Z4276,Z160,Z160⟩,⟨Z1112,(R Z5374 u102 102),Z1112,Z1112⟩,⟨Z2029,(R (R Z6885 u16 16) u80 80),Z2029,Z2029⟩,⟨Z2879,(R Z7569 u94 94),Z2879,Z2879⟩⟩,⟨⟨Z348,(R Z4636 u102 102),Z348,Z348⟩,⟨(R Z1248 u87 87),(R (R Z5560 u87 87) u102 102),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2213 43),(R Z7141 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7701 u94 94),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4871,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u29 Z1490 29) u61 61),Z6044,(R (R u29 Z1490 29) u61 61),(R (R u29 Z1490 29) u61 61)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z7326 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3614⟩,⟨⟨(R Z983 u87 87),Z5196,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1781,(R (R Z6715 u16 16) u80 80),Z1781,Z1781⟩,⟨(R u49 Z2688 49),Z7405,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,(R Z5231 u87 87),Z1022,Z1022⟩,⟨Z1864,Z6781,Z1864,Z1864⟩,⟨(R u126 Z2771 126),Z7436,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z192,(R Z4384 u87 87),Z192,Z192⟩,⟨Z1149,(R Z5427 u87 87),Z1149,Z1149⟩,⟨Z2061,(R Z6958 u64 64),Z2061,Z2061⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7611 u64 64),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z380,(R Z4770 u87 87),Z380,Z380⟩,⟨(R u26 Z1326 26),Z5698,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2242,Z7200,Z2242,Z2242⟩,⟨Z3375,(R Z7777 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4937,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1586 29),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u49 Z2526 49),(R (R Z7349 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4190,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1039,(R Z5287 u102 102),Z1039,Z1039⟩,⟨Z1887,Z6813,Z1887,Z1887⟩,⟨(R (R Z2837 u87 87) u127 127),Z7468,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z268 u14 14),Z4488,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1207,Z5475,Z1207,Z1207⟩,⟨Z2092,(R (R Z7008 u64 64) u94 94),Z2092,Z2092⟩,⟨(R u124 Z3091 124),(R Z7647 u28 28),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4801,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z5789 u102 102),Z1394,Z1394⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7264 u64 64) u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3465,Z7803,Z3465,Z3465⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4969 u87 87),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1646 u16 16) u28 28),Z6330,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2579 49),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4234,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1100,(R (R Z5332 u87 87) u102 102),Z1100,Z1100⟩,⟨Z1966,(R (R Z6855 u64 64) u94 94),Z1966,Z1966⟩,⟨(R Z2866 u64 64),(R Z7511 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z309,(R Z4592 u102 102),Z309,Z309⟩,⟨Z1224,(R Z5542 u87 87),Z1224,Z1224⟩,⟨Z2175,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2175,Z2175⟩,⟨(R u126 Z3189 126),Z7679,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4843,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1456,Z5853,Z1456,Z1456⟩,⟨(R u45 Z2331 45),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3545⟩,⟨⟨Z906,Z5017,Z906,Z906⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6476,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u124 Z2662 124),(R (R Z7386 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3829⟩⟩,⟨⟨⟨Z173,Z4296,Z173,Z173⟩,⟨Z1121,(R Z5382 u102 102),Z1121,Z1121⟩,⟨Z2044,(R (R Z6919 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2884,Z7574,Z2884,Z2884⟩⟩,⟨⟨(R Z352 u87 87),Z4674,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1252 u87 87),(R Z5572 u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2222 43),Z7160,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3307 124),(R Z7711 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4878 u102 102),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 (R u26 Z1524 26) 29),Z6088,(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩,⟨⟨(R Z988 u87 87),Z5202,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1815 107),(R Z6739 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2713 113),Z7412,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1026,Z5252,Z1026,Z1026⟩,⟨Z1873,Z6788,Z1873,Z1873⟩,⟨(R Z2783 u102 102),(R Z7445 u28 28),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4394 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1154,Z5447,Z1154,Z1154⟩,⟨Z2065,Z6965,Z2065,Z2065⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7618,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z386,Z4778,Z386,Z386⟩,⟨Z1371,Z5756,Z1371,Z1371⟩,⟨(R u43 Z2247 43),(R Z7238 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3393,(R Z7783 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u109 Z659 109),Z4943,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1590 63),(R (R Z6264 u16 16) u80 80),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2549 113),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4200 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1065,Z5299,Z1065,Z1065⟩,⟨(R u45 Z1892 45),(R Z6820 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2841,Z7475,Z2841,Z2841⟩⟩,⟨⟨(R Z273 u14 14),Z4498,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1211,(R Z5483 u102 102),Z1211,Z1211⟩,⟨(R Z2096 u102 102),(R Z7033 u64 64),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u124 Z3097 124),(R Z7654 u94 94),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z459,Z4806,Z459,Z459⟩,⟨Z1404,Z5796,Z1404,Z1404⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z7295 u16 16) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3491,Z7833,Z3491,Z3491⟩⟩,⟨⟨(R Z774 u80 80),(R Z4973 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6348 u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z7371 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4240,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1104,(R Z5336 u87 87),Z1104,Z1104⟩,⟨Z2006,(R Z6862 u64 64),Z2006,Z2006⟩,⟨Z2870,(R Z7532 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z328,Z4602,Z328,Z328⟩,⟨Z1240,(R Z5546 u87 87),Z1240,Z1240⟩,⟨Z2195,(R Z7086 u94 94),Z2195,Z2195⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7686 u64 64),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4860 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1460 u90 90),Z5982,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7315 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3572⟩,⟨⟨(R Z931 u90 90),(R Z5031 u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1754,(R (R Z6568 u28 28) u64 64),Z1754,Z1754⟩,⟨(R u124 Z2669 124),(R (R Z7392 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3861⟩⟩,⟨⟨⟨Z177,Z4330,Z177,Z177⟩,⟨Z1127,(R Z5390 u102 102),Z1127,Z1127⟩,⟨Z2049,(R (R Z6924 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2889,(R Z7587 u64 64),Z2889,Z2889⟩⟩,⟨⟨Z357,Z4696,Z357,Z357⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5664 u102 102),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2226 107),(R (R Z7174 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3318,(R (R Z7733 u28 28) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z605,Z4889,Z605,Z605⟩,⟨(R u29 Z1574 29),(R Z6166 u64 64),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u113 Z2510 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩,⟨⟨Z993,Z5210,Z993,Z993⟩,⟨(R u107 Z1828 107),(R (R Z6767 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2720 113),Z7418,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24601 ok24601)
