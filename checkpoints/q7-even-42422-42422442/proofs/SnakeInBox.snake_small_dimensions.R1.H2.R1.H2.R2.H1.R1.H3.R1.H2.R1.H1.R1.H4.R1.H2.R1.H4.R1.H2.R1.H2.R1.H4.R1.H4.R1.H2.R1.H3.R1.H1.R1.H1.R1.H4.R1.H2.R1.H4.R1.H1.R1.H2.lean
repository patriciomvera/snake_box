import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s23767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 684626310882066448) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 1044951123167608870) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1071961175657136190) (lf 1630279) (lf 1630279)) (lf 15638257865)) (node (node (lf 110510650499207) (lf 100067101294636) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 7674512142180183867400) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 936849882931986480) (lf 130306155323533) (lf 130306155323533)) (lf 134706483601589)) (node (node (lf 26939175854093) (lf 100059853537320) (lf 26939175854093) (lf 26939175854093)) (node (lf 3557072917) (lf 7231862344203410636812) (lf 3557072917) (lf 3557072917)) (lf 134704470204565) (lf 3473695)) (node (node (lf 12282159239) (lf 950360685840629772) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 855771900063236116) (lf 105015911211163) (lf 105015911211163)) (lf 778319) (lf 3228003))) (node (node (node (lf 1597587) (lf 7527109330774125920272) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 116011227922480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527523827993837576) (lf 882795691481890852) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 9224444023324234301610)) (node (node (lf 9597722763) (lf 12080382004) (lf 9597722763) (lf 9597722763)) (node (lf 3288653839) (lf 7674584199774221926408) (lf 3288653839) (lf 3288653839)) (node (lf 100949364644899552838074382) (lf 1099008059235991600) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1693418338862825528)) (node (node (lf 114908697059465) (lf 98964368523316) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098979476296204436) (lf 1062926485121531916) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 2023641) (lf 3162419)) (node (node (lf 7969714099905612644488) (lf 1062965520066510862) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8389140525) (lf 882795697656070180) (lf 8389140525) (lf 8389140525)) (lf 1990887) (lf 3309941))) (node (node (node (lf 10000375941) (lf 819738698689347608) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 1044951124375568440) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 8707800041680603316260) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1957999)) (node (node (lf 95117487743115) (lf 12483264570) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055115281) (lf 1071931485487235080) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750363153) (lf 8781695121958818873412) (lf 53331750363153) (lf 53331750363153)) (lf 1958079)) (node (node (lf 12013723795) (lf 116556554731584) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 855771899660582926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 729113) (lf 3440961)) (node (node (lf 10551960982613777399830) (lf 1098994317488193556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911309471) (lf 1098969579281874982) (lf 105015911309471) (lf 105015911309471)) (lf 7852564549) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 109961766567966) (lf 11208351879) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 1071984268823871592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 8781695105466144456742) (lf 59928820162629) (lf 59928820162629)) (lf 1990771)) (node (node (lf 5301739535) (lf 116562057658446) (lf 5301739535) (lf 5301739535)) (node (lf 133603213598867) (lf 6124958620587021942796) (lf 133603213598867) (lf 133603213598867)) (lf 679955) (lf 3293453)) (node (node (lf 7822230218758660702340) (lf 950363984107126792) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543145) (lf 855761998687109134) (lf 4362543145) (lf 4362543145)) (lf 2056403) (lf 3391829)) (node (node (lf 10805821584) (lf 116009482977316) (lf 10805821584) (lf 10805821584)) (node (lf 97926681115943860034904130) (lf 134151156957232) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7047274567) (lf 13423108168)))) (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049378) (lf 116009885630506) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512007) (lf 1099005863165591656) (lf 13490512007) (lf 13490512007)) (lf 7449976939)) (node (node (lf 110511187370117) (lf 112161729380396) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 87970057420808) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 936853181466918960) (lf 130306960629901) (lf 130306960629901)) (lf 134706416484532)) (node (node (lf 44533509398543) (lf 112155286831144) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568007182266614972436) (lf 747674507178983436) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 9002984002601856041108) (lf 3227941)) (node (node (lf 10330573028832560988168) (lf 1062965519932293132) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 855786745484361882) (lf 9002749779680795328532) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401457348696) (lf 3228009))) (node (node (node (lf 1409359877) (lf 10200875032) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 130856044576816) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 1071946878650023972) (lf 110514274869385) (lf 110514274869385)) (lf 13429788191944845590572)) (node (node (lf 11476787339) (lf 109963377180726) (lf 11476787339) (lf 11476787339)) (node (lf 7449485327) (lf 6789149491433807593480) (lf 7449485327) (lf 7449485327)) (node (lf 936862535504150670) (lf 7674728341350577111096) (lf 936862535504150670) (lf 936862535504150670)) (lf 8389615675)) (node (node (lf 114909770817677) (lf 954862083492184116) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407855654) (lf 8707691942095406694412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1728663) (lf 3391797)) (node (node (lf 7969822190145161560200) (lf 950349691261059092) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1423205655862738988) (lf 1071946882005975076) (lf 1423205655862738988) (lf 1423205655862738988)) (lf 1925283) (lf 3424633))) (node (node (node (lf 13221666949) (lf 6715389545532692463640) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 936853181668393022) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 936839987327270950) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040911055)) (node (node (lf 112709673787525) (lf 14227767360) (lf 112709673787525) (lf 112709673787525)) (node (lf 92484965266054652776169490) (lf 8560117987306438590472) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 114912858317001) (lf 3227907)) (node (node (lf 10182981059645083369476) (lf 116556554829908) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 6125057700878335901710) (lf 1515577) (lf 1515577)) (lf 761939) (lf 3178821)) (node (node (lf 88521357615255) (lf 14161281072) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015844192414) (lf 855777398426681386) (lf 105015844192414) (lf 105015844192414)) (lf 16443580645) (lf 548904))) (node (node (node (lf 7305658333200028598407) (lf 10603986974) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703019) (lf 1099009165123027054) (lf 3288703019) (lf 3288703019)) (node (lf 59928551661581) (lf 936842186350526506) (lf 59928551661581) (lf 59928551661581)) (lf 16846332147)) (node (node (lf 113809185431687) (lf 14228095060) (lf 113809185431687) (lf 113809185431687)) (node (lf 8929061901273685835922) (lf 8559928838321111941132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1728659) (lf 3522833)) (node (node (lf 2080579607) (lf 936823495659749384) (lf 2080579607) (lf 2080579607)) (node (lf 101717107974297) (lf 7010591488410552565774) (lf 101717107974297) (lf 101717107974297)) (lf 2056347) (lf 3359067)) (node (node (lf 352291) (lf 950367284521107492) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 1071954578587369522) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 14228414548)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 950367284923760682) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8560036937906308562980) (lf 1646665) (lf 1646665)) (lf 16846266603)) (node (node (lf 900799099506311300) (lf 11543740460) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 936836692550746120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 1062957271447273520) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974903)) (node (node (lf 44533509398537) (lf 8322023464) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573477) (lf 7231889365801174908940) (lf 134702322573477) (lf 134702322573477)) (lf 729111) (lf 3227943)) (node (node (lf 88520954912905) (lf 950349690858405902) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126002723126591642) (lf 7010591491709087449108) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 942187) (lf 3244397))) (node (node (node (lf 4630618117) (lf 102264782405656) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 950373882530496562) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 7674674287159932289060) (lf 114912455598217) (lf 114912455598217)) (lf 15906726093)) (node (node (lf 7453250302387237781643) (lf 12214599734) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449403407) (lf 7231889363602151653384) (lf 7449403407) (lf 7449403407)) (node (lf 1712209) (lf 8707800052675719594040) (lf 1712209) (lf 1712209)) (lf 16846315707)) (node (node (lf 936836693155233932) (lf 100063880151094) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 105015777091763) (lf 8707908114877520871436) (lf 105015777091763) (lf 105015777091763)) (lf 1108004269683425430) (lf 3277113)) (node (node (lf 3959676955) (lf 950357387842568212) (lf 3959676955) (lf 3959676955)) (node (lf 4362592315) (lf 801732003874881574) (lf 4362592315) (lf 4362592315)) (lf 8929278100447367282850) (lf 3539321))) (node (node (node (lf 1006706695) (lf 83571205734424) (lf 1006706695) (lf 1006706695)) (node (lf 90068884532266470469812234) (lf 1044951125180874820) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772262603) (lf 7231952430489609371686) (lf 15772262603) (lf 15772262603)) (lf 1958121)) (node (node (lf 918813498284261508) (lf 113263120072776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816619602099) (lf 9002866866674037407752) (lf 102816619602099) (lf 102816619602099)) (lf 14027448465) (lf 3318163)) (node (node (lf 117110136283283) (lf 950340894362599432) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543159) (lf 7674584203072756809742) (lf 4362543159) (lf 4362543159)) (lf 679963) (lf 3342661)) (node (node (lf 720663361889681550) (lf 116011228725310) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1441187619047669808) (lf 97867272699952) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15906676933) (lf 12215148598))) (node (node (node (lf 40134926016521) (lf 12214255656) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234859) (lf 630578717843881992) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114897932) (lf 7674674290458467172394) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007157)) (node (node (lf 711647915559436422) (lf 954849990743326750) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3557187621) (lf 87970325856268) (lf 3557187621) (lf 3557187621)) (lf 102762089264516544363790356) (lf 3293461)) (node (node (lf 10268893331) (lf 1098994316682887176) (lf 10268893331) (lf 10268893331)) (node (lf 12416614552) (lf 8560172033800502018062) (lf 12416614552) (lf 12416614552)) (lf 6510321741) (lf 3375457)) (node (node (lf 1400995) (lf 1071972720797663268) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 936849888300892216) (lf 117111478853765) (lf 117111478853765)) (lf 16040911015) (lf 1335420)))) (node (node (node (node (lf 1597575) (lf 9664462864) (lf 1597575) (lf 1597575)) (node (lf 100066766635142) (lf 1071972721200316458) (lf 100066766635142) (lf 100066766635142)) (node (lf 57729796874309) (lf 8560054952304818077732) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819)) (node (node (lf 1138699) (lf 109963242962996) (lf 1138699) (lf 1138699)) (node (lf 4228259883) (lf 6125057697579801018376) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644900102929465414) (lf 1098992666072973360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023607)) (node (node (lf 79724190736521) (lf 7822257251347178405932) (lf 79724190736521) (lf 79724190736521)) (node (lf 828761849185206420) (lf 828739301008605196) (lf 828761849185206420) (lf 828761849185206420)) (lf 974871) (lf 3162411)) (node (node (lf 119307817394313) (lf 950360685974847502) (lf 119307817394313) (lf 119307817394313)) (node (lf 8389091381) (lf 90170691289124) (lf 8389091381) (lf 8389091381)) (lf 1990885) (lf 3285391))) (node (node (node (lf 9463472261) (lf 113259898847256) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 1098994319501459506) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013001) (lf 8707718976887310499876) (lf 119311039013001) (lf 119311039013001)) (lf 15906676909)) (node (node (lf 81000834017446539126980612) (lf 112162668904506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477609) (lf 882780298319101960) (lf 4362477609) (lf 4362477609)) (node (lf 44535523123217) (lf 8560172060188781084734) (lf 44535523123217) (lf 44535523123217)) (lf 14020088513050675347548)) (node (node (lf 1812111379) (lf 918836583665762362) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 765699907113009166) (lf 135802102669479) (lf 135802102669479)) (lf 794713) (lf 3309885)) (node (node (lf 12550627475) (lf 950373880517230612) (lf 12550627475) (lf 12550627475)) (node (lf 4362592287) (lf 936839992696242214) (lf 4362592287) (lf 4362592287)) (lf 7047258149) (lf 3416479))) (node (node (node (lf 10134560903) (lf 98966650126366) (lf 10134560903) (lf 10134560903)) (node (lf 129205167022219) (lf 1044951125986181200) (lf 129205167022219) (lf 129205167022219)) (node (lf 8634004080183119200394) (lf 8781478932684030279718) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906709713)) (node (node (lf 918828891648401540) (lf 113263388508236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213615283) (lf 8781587002582412951560) (lf 133603213615283) (lf 133603213615283)) (lf 14027399313) (lf 3178765)) (node (node (lf 117110136283269) (lf 950352988990685192) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 8560036925811680657422) (lf 4362543157) (lf 4362543157)) (lf 1810635) (lf 3359055)) (node (node (lf 855771350710796430) (lf 129756533358700) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 114359947362352) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 524323))) (node (node (node (lf 79791760605869319544422404) (lf 14227767336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315267629) (lf 639585917098639368) (lf 7315267629) (lf 7315267629)) (node (lf 121510062301381) (lf 8560226092389193351210) (lf 121510062301381) (lf 121510062301381)) (lf 8389566517)) (node (node (lf 927828394321764486) (lf 900818886352863272) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825639461) (lf 1062937482385784844) (lf 3825639461) (lf 3825639461)) (lf 119311307415701) (lf 3522841)) (node (node (lf 10671546515) (lf 950350790235832332) (lf 10671546515) (lf 10671546515)) (node (lf 3959840811) (lf 8781695092272004923406) (lf 3959840811) (lf 3959840811)) (lf 8389369933) (lf 3490145)) (node (node (lf 88255274414894044227608610) (lf 950360687585460262) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7822338331541218279556) (lf 882809991307231294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908841) (lf 819754099167117364))))) (node (node (node (node (node (lf 90117) (lf 86871082516496) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 1062965521677123622) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198343) (lf 1098982773421408318) (lf 5302198343) (lf 5302198343)) (lf 15638241481)) (node (node (lf 110511187370119) (lf 102266124582956) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234829) (lf 738678308946083848) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629957) (lf 1044936275599491120) (lf 130306960629957) (lf 130306960629957)) (lf 134705544077493)) (node (node (lf 44531361898509) (lf 102258876825640) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852171301) (lf 7674584201973245181964) (lf 7852171301) (lf 7852171301)) (lf 9003002018649834406084) (lf 3490079)) (node (node (lf 1253401) (lf 950367282910494732) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 1044923084413141012) (lf 138001528610987) (lf 138001528610987)) (lf 778271) (lf 3309923))) (node (node (node (lf 7158066364012550996100) (lf 918813493921579024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 116011630624816) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 936838887815643172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1941613)) (node (node (lf 10403029131) (lf 12080611380) (lf 10403029131) (lf 10403029131)) (node (lf 7449485351) (lf 8560027915313891016712) (lf 7449485351) (lf 7449485351)) (node (lf 131405666967695) (lf 9002839868166017318962) (lf 131405666967695) (lf 131405666967695)) (lf 1693418338862694456)) (node (node (lf 114909770817679) (lf 900818889842688052) (lf 114909770817679) (lf 114909770817679)) (node (lf 1499191) (lf 1071933684510490636) (lf 1499191) (lf 1499191)) (lf 1777815) (lf 3227955)) (node (node (lf 7969822190145161576596) (lf 1071972719321268238) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389042221) (lf 936838893184614436) (lf 8389042221) (lf 8389042221)) (lf 1892547) (lf 3252619))) (node (node (node (lf 11074117765) (lf 837753097467265048) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 1062965522885083192) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 8781695104366632828964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1958123)) (node (node (lf 112709673787531) (lf 13422362688) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416572945) (lf 1098953083654111240) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396576851988690042896) (lf 8781695128555888640080) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 137455464202430)) (node (node (lf 7748434236364146507923) (lf 109959485063240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 936836692953399310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564368585) (lf 3506497)) (node (node (lf 10551960982613777399822) (lf 116009483894820) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819325111) (lf 93469226172458) (lf 12819325111) (lf 12819325111)) (lf 7852564517) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 112160789856286) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 1099005866588143720) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388872717) (lf 8781713119864653971494) (lf 44535388872717) (lf 44535388872717)) (lf 8255348851)) (node (node (lf 5301854223) (lf 13825212494) (lf 5301854223) (lf 5301854223)) (node (lf 6863008549520194945170) (lf 639588116121894924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1745107) (lf 3326221)) (node (node (lf 954862087049461892) (lf 950367282642059272) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543129) (lf 936826793187737614) (lf 4362543129) (lf 4362543129)) (lf 1728667) (lf 3473749)) (node (node (lf 10805772432) (lf 950357388916310052) (lf 10805772432) (lf 10805772432)) (node (lf 97926681079912863791333380) (lf 828760198708920370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274535) (lf 13691543628)))) (node (node (node (node (lf 1138821) (lf 100065222246416) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 950357389318963242) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 747687701318516772) (lf 15503843527) (lf 15503843527)) (lf 7315742763)) (node (node (lf 110511187435657) (lf 113261241024556) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 801728703729385480) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1062953972912341040) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1103514964915290292)) (node (node (lf 26939175837705) (lf 113254932676648) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740197) (lf 6789149493632830849036) (lf 101716973740197) (lf 101716973740197)) (lf 9003002017000365523092) (lf 3260709)) (node (node (lf 88520954929289) (lf 1071972719187050508) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004372998078634) (lf 936830091722620948) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1585320401457348688) (lf 3309929))) (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 134154579509296) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455614601) (lf 1098968476816900132) (lf 114912455614601) (lf 114912455614601)) (lf 13429720636300764741676)) (node (node (lf 13624270987) (lf 112162400469046) (lf 13624270987) (lf 13624270987)) (node (lf 7449436199) (lf 7674593206973476683784) (lf 7449436199) (lf 7449436199)) (node (lf 1071971074416656526) (lf 8707746009480191049784) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2056435)) (node (node (lf 114909770817673) (lf 954862085371232308) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407855638) (lf 8781478918390379118604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2023623) (lf 3359031)) (node (node (lf 1269787) (lf 950350790772703252) (lf 1269787) (lf 1269787)) (node (lf 1423205656265392172) (lf 1098968479770247204) (lf 1423205656265392172) (lf 1423205656265392172)) (lf 1990851) (lf 3449251))) (node (node (node (lf 13221798021) (lf 819738699360550936) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826474012186542088) (lf 1044951124778221630) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1663051) (lf 1044926379994775590) (lf 1663051) (lf 1663051)) (lf 1958095)) (node (node (lf 112711552868493) (lf 786496) (lf 112711552868493) (lf 112711552868493)) (node (lf 92487031319406406334308386) (lf 7231979435594699227144) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 14027448525) (lf 3252619)) (node (node (lf 10182981059645284720644) (lf 116009886015530) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 738668407435853838) (lf 3825655861) (lf 3825655861)) (lf 761931) (lf 3227973)) (node (node (lf 88521357615247) (lf 116010423418930) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592313) (lf 1044928582776586282) (lf 4362592313) (lf 4362592313)) (lf 15638241477) (lf 11544059948))) (node (node (node (lf 1122313) (lf 10604216350) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 5239505895649074839560) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 1044928579018031146) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662515)) (node (node (lf 113810124972175) (lf 1015904) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 8781289767206029213708) (lf 1482805) (lf 1482805)) (lf 1744981) (lf 3178773)) (node (node (lf 1677910023) (lf 1044951121154342920) (lf 1677910023) (lf 1677910023)) (node (lf 12416630964) (lf 7674674275065304383502) (lf 12416630964) (lf 12416630964)) (lf 1126020867216195738) (lf 3391835)) (node (node (lf 417827) (lf 950373881590972452) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 1098976176351641650) (lf 125907840344261) (lf 125907840344261)) (lf 15638257863) (lf 14228676692)))) (node (node (node (node (lf 1138823) (lf 112159850332176) (lf 1138823) (lf 1138823)) (node (lf 3691323431) (lf 950373881993625642) (lf 3691323431) (lf 3691323431)) (node (lf 44535120453701) (lf 8781397866791225835556) (lf 44535120453701) (lf 44535120453701)) (lf 15906726091)) (node (node (lf 900803497552822404) (lf 100067638165556) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129753983303820) (lf 1044923083607834632) (lf 129753983303820) (lf 129753983303820)) (node (lf 8707854107422429315212) (lf 1071964470836232240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023667)) (node (node (lf 10035389090457605750796) (lf 109959484866600) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973625493) (lf 7674611223571009454092) (lf 101716973625493) (lf 101716973625493)) (lf 679959) (lf 3326247)) (node (node (lf 101715631349909) (lf 950350790370050062) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362559541) (lf 9002839851673342902292) (lf 4362559541) (lf 4362559541)) (lf 106994141370981130044981282) (lf 3260781))) (node (node (node (lf 2483200005) (lf 10201071640) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 1044951123972915250) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 8560118002699601379364) (lf 128107668906181) (lf 128107668906181)) (lf 15906726061)) (node (node (lf 1155085) (lf 12214829110) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 7674611221371986198536) (lf 3288703017) (lf 3288703017)) (node (lf 44535523156041) (lf 8781587028970692018232) (lf 44535523156041) (lf 44535523156041)) (lf 16846250171)) (node (node (lf 936836693155233928) (lf 900819989354315830) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107957927) (lf 8781695091172493295628) (lf 101717107957927) (lf 101717107957927)) (lf 6510288981) (lf 3178813)) (node (node (lf 10671579283) (lf 950360686377500692) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 828753601639153702) (lf 35738356244511) (lf 35738356244511)) (lf 7315726437) (lf 3187075))) (node (node (node (lf 2617319431) (lf 954846690329395224) (lf 2617319431) (lf 2617319431)) (node (lf 102815948431499) (lf 1062965523690389572) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 7674674288259443916838) (lf 13758980235) (lf 13758980235)) (lf 16040927441)) (node (node (lf 7527046280383705464964) (lf 116561655005256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100617462112403) (lf 7674728314962298044424) (lf 100617462112403) (lf 100617462112403)) (lf 14027432137) (lf 3350935)) (node (node (lf 99516071190661) (lf 116009215262728) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 8560027918612425900046) (lf 31339772715033) (lf 31339772715033)) (lf 614427) (lf 3424585)) (node (node (lf 855771900802187414) (lf 116011631378500) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 565315) (lf 101165807632432) (lf 565315) (lf 565315)) (lf 15906676901) (lf 13087719478))) (node (node (node (lf 40134926082057) (lf 12482723880) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703013) (lf 7674476113383164837896) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082885) (lf 8560118005998136262698) (lf 114912724082885) (lf 114912724082885)) (lf 8389566579)) (node (node (lf 7600770206283894702214) (lf 94562295316520) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3557187605) (lf 828750301762093068) (lf 3557187605) (lf 3557187605)) (lf 102762974726248130400632852) (lf 3375385)) (node (node (lf 10671562903) (lf 950340894631034892) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 8781532962685419290638) (lf 1531963) (lf 1531963)) (lf 8389402717) (lf 3408225)) (node (node (lf 1466531) (lf 950352991003951142) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1044936279357980728) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927) (lf 1015875)))) (node (node (node (node (lf 1204363) (lf 9664692240) (lf 1204363) (lf 1204363)) (node (lf 126456052375714) (lf 1098994318964588586) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120437257) (lf 8707628904894762926116) (lf 44535120437257) (lf 44535120437257)) (lf 16040943787)) (node (node (lf 1006739467) (lf 112162266251316) (lf 1006739467) (lf 1006739467)) (node (lf 3288686607) (lf 6272631650169745866760) (lf 3288686607) (lf 3288686607)) (node (lf 100948774286038799349235726) (lf 1062977062656868400) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7986815033)) (node (node (lf 88520417992845) (lf 7822338316140471222316) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098979476296319140) (lf 882782497342357516) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 103367511432038938879508502) (lf 3244331)) (node (node (lf 119309428072601) (lf 950363984509779982) (lf 119309428072601) (lf 119309428072601)) (node (lf 8389091373) (lf 801730904363253796) (lf 8389091373) (lf 8389091373)) (lf 1876163) (lf 3482023))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 950363987328352312) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 8781505953182282924068) (lf 128107132035209) (lf 128107132035209)) (lf 15906480301)) (node (node (lf 9887797121270329483274) (lf 113262180548666) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288670225) (lf 936823494652854280) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412305) (lf 8560226103384309628990) (lf 53331750412305) (lf 53331750412305)) (lf 2056431)) (node (node (lf 3422724115) (lf 954865381221597242) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 87970460073998) (lf 105015642841255) (lf 105015642841255)) (lf 6510288921) (lf 3326269)) (node (node (lf 12550627467) (lf 1044951121959649300) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 1044926383753330726) (lf 4228341815) (lf 4228341815)) (lf 7852630117) (lf 3383707))) (node (node (node (lf 11208302727) (lf 100066161770526) (lf 11208302727) (lf 11208302727)) (node (lf 837764100167843978) (lf 1062965524495695952) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 8707718977986822127654) (lf 1679437) (lf 1679437)) (lf 1941713)) (node (node (lf 1171471) (lf 116561923440716) (lf 1171471) (lf 1171471)) (node (lf 133602810945683) (lf 9002947931467330224136) (lf 133602810945683) (lf 133602810945683)) (lf 941365585509941392) (lf 3195149)) (node (node (lf 810731505810817156) (lf 116007603929096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 8707610878401625505806) (lf 3825639465) (lf 3825639465)) (lf 2056413) (lf 3440975)) (node (node (lf 88521357598865) (lf 134154579869812) (lf 88521357598865) (lf 88521357598865)) (node (lf 1663171) (lf 127554087092272) (lf 1663171) (lf 1663171)) (lf 1892455) (lf 1335360))) (node (node (node (lf 79791760605869320014209030) (lf 786472) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926672416781) (lf 7231763262812585050120) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 8707800044979138199594) (lf 130306155323589) (lf 130306155323589)) (lf 7852564533)) (node (node (lf 927828394254614662) (lf 954862082686615592) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825639445) (lf 6125057699778824273932) (lf 3825639445) (lf 3825639445)) (lf 134704738771093) (lf 3359007)) (node (node (lf 12282159251) (lf 950352989259120652) (lf 12282159251) (lf 12282159251)) (node (lf 3959840795) (lf 8781713106670514438158) (lf 3959840795) (lf 3959840795)) (lf 14832804045) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 950363986120392742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 936853186835775550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274569) (lf 918844288233209928))))) (node (node (node (node (node (lf 155659) (lf 9664004112) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 1071972720931880998) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893181639) (lf 1062977066146562152) (lf 13893181639) (lf 13893181639)) (lf 128108541542600)) (node (node (lf 84122371432581) (lf 11543248940) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 747685508200841224) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1062950674377408560) (lf 121509793800333) (lf 121509793800333)) (lf 134706416615636)) (node (node (lf 26939175854089) (lf 954865381221548072) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852171285) (lf 8560027917512914272268) (lf 7852171285) (lf 7852171285)) (lf 8117540287063797563540) (lf 3178789)) (node (node (lf 31337759285257) (lf 950373879980359692) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 6567779561946705330196) (lf 102816351084699) (lf 102816351084699)) (lf 12986944728738600517712) (lf 3342691))) (node (node (node (lf 1089541) (lf 79173159223312) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 116012436029488) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614661) (lf 1044925280483147812) (lf 114912455614661) (lf 114912455614661)) (lf 68726792478797)) (node (node (lf 11476770955) (lf 102266795671606) (lf 11476770955) (lf 11476770955)) (node (lf 4228259855) (lf 8707601867903835865096) (lf 4228259855) (lf 4228259855)) (node (lf 131405532717199) (lf 8707718987882426777656) (lf 131405532717199) (lf 131405532717199)) (lf 1693418338057388088)) (node (node (lf 88520417976457) (lf 7600977391653600460852) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772796967) (lf 7231952416195958210572) (lf 31339772796967) (lf 31339772796967)) (lf 1728711) (lf 3309875)) (node (node (lf 7969822186296669536392) (lf 1098994317085540366) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1423172670513905708) (lf 1044925284241702948) (lf 1423172670513905708) (lf 1423172670513905708)) (lf 1990891) (lf 3375481))) (node (node (node (lf 13221601413) (lf 83567179005976) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 1071972722139840568) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 9003074047650059616292) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943823)) (node (node (lf 112711552835723) (lf 13690830912) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215908654132547092496) (lf 7674647250169005228040) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12396644407632502259728) (lf 9003056057440805912656) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3162371)) (node (node (lf 1220629) (lf 954875279510765644) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1044923084010487822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14564368537) (lf 3522881)) (node (node (lf 10551960982613777367054) (lf 116009618112550) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325087) (lf 801734202898137130) (lf 12819325087) (lf 12819325087)) (lf 6778560549) (lf 13087473688))) (node (node (node (lf 11208417415) (lf 113260301500446) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 1071986467847127148) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 828755793683021866) (lf 59928820162573) (lf 59928820162573)) (lf 7852679219)) (node (node (lf 87420906365067) (lf 13825441870) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 6789041407241773760524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1728707) (lf 3440913)) (node (node (lf 954862087250813060) (lf 936823494854443016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825541145) (lf 1044913185855242254) (lf 3825541145) (lf 3825541145)) (lf 2056395) (lf 3359063)) (node (node (lf 303139) (lf 950360687451242532) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 855781796473192498) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927719) (lf 13825761358)))) (node (node (node (node (lf 1204357) (lf 102264245534736) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 950360687853895722) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893165191) (lf 6789149506826970382372) (lf 13893165191) (lf 13893165191)) (lf 7449960491)) (node (node (lf 684626317392527492) (lf 116559775957036) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119165653132) (lf 828750301493657608) (lf 95119165653132) (lf 95119165653132)) (node (lf 8117504253868195217548) (lf 936856480001851440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 134705476960436)) (node (node (lf 44531361882121) (lf 116553870213160) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025331) (lf 8781397853597086302220) (lf 134702591025331) (lf 134702591025331)) (lf 729159) (lf 3309861)) (node (node (lf 101715631349911) (lf 1098994316951322636) (lf 101715631349911) (lf 101715631349911)) (node (lf 1126004372998078618) (lf 6789203541226405904404) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1585320401457315920) (lf 3342697))) (node (node (node (lf 1409392645) (lf 98966247473176) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 950360688390766642) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 6789203550022498926628) (lf 128106595147913) (lf 128106595147913)) (lf 13429788191944845393964)) (node (node (lf 11476885643) (lf 113261912113206) (lf 11476885643) (lf 11476885643)) (node (lf 7449436175) (lf 8560036922513145774088) (lf 7449436175) (lf 7449436175)) (node (lf 1071971074416623758) (lf 8781532985775163473976) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2056427)) (node (node (lf 720655664502898824) (lf 98964368785460) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104703966975552176150) (lf 8707745985290935238668) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1630359) (lf 3424567)) (node (node (lf 2080595987) (lf 950352989795991572) (lf 2080595987) (lf 2080595987)) (node (lf 1564735) (lf 765703206855852070) (lf 1564735) (lf 1564735)) (lf 1990819) (lf 3473785))) (node (node (node (lf 7231862348606289805445) (lf 819738703387082776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 89464347826477860678582280) (lf 1071972722542493758) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302231115) (lf 1062940778772693030) (lf 5302231115) (lf 5302231115)) (lf 1958125)) (node (node (lf 112711552835717) (lf 1015872) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031301390908245950482) (lf 7674701293364533772296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 14027448521) (lf 3260675)) (node (node (lf 99516071190675) (lf 950336496316022792) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558569) (lf 7010501416418004992014) (lf 35737953558569) (lf 35737953558569)) (lf 761883) (lf 3260741)) (node (node (lf 105014166282395) (lf 101165807853624) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592305) (lf 1062942981286101034) (lf 4362592305) (lf 4362592305)) (lf 15638241445) (lf 12080930868))) (node (node (node (lf 22541666230281) (lf 11543085096) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251173) (lf 720652915320127496) (lf 3020251173) (lf 3020251173)) (node (lf 100344237589254090412032012) (lf 1062942977795948586) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880243)) (node (node (lf 113810124955787) (lf 7822230222052832739358) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639475) (lf 747685508469276684) (lf 3825639475) (lf 3825639475)) (lf 64327135043605) (lf 3227925)) (node (node (lf 3691192343) (lf 1062965519663857672) (lf 3691192343) (lf 3691192343)) (node (lf 101717040857240) (lf 8560117990604973473806) (lf 101717040857240) (lf 101717040857240)) (lf 1810525) (lf 3539291)) (node (node (lf 1351843) (lf 1044951123033391140) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 855785095008075832) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831) (lf 1335392)))) (node (node (node (node (lf 1204359) (lf 113259361976336) (lf 1204359) (lf 1204359)) (node (lf 6912663591) (lf 1044951123436044330) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874311) (lf 765702099828031524) (lf 57729796874311) (lf 57729796874311)) (lf 15906726059)) (node (node (lf 900803498022609030) (lf 102266661453876) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129753983254668) (lf 1062937482117349384) (lf 129753983254668) (lf 129753983254668)) (node (lf 8707854109071898083468) (lf 1044949469739221040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880247)) (node (node (lf 10035389090457605750792) (lf 112158508154920) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025317) (lf 8560054939110678544396) (lf 134702591025317) (lf 134702591025317)) (lf 974919) (lf 3424553)) (node (node (lf 101715094446217) (lf 950352989393338382) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362559533) (lf 747687708834709540) (lf 4362559533) (lf 4362559533)) (lf 1892581) (lf 3309933))) (node (node (node (lf 4630683653) (lf 109961363914776) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 1062965522482430002) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 8781478931584518651940) (lf 119310502109321) (lf 119310502109321)) (lf 130307900154029)) (node (node (lf 9887652990688889487364) (lf 12482773050) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477613) (lf 8560054936911655288840) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 8781695115361749106744) (lf 53331750412365) (lf 53331750412365)) (lf 8389566573)) (node (node (lf 936836693155217544) (lf 918834387863830582) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 105015777091751) (lf 738678309348737038) (lf 105015777091751) (lf 105015777091751)) (lf 729173) (lf 3244349)) (node (node (lf 10671579275) (lf 950363984912433172) (lf 10671579275) (lf 10671579275)) (node (lf 4362592311) (lf 855775199403425830) (lf 4362592311) (lf 4362592311)) (lf 7852597349) (lf 3219847))) (node (node (node (lf 4764852231) (lf 10603528222) (lf 4764852231) (lf 4764852231)) (node (lf 129205167038635) (lf 1071972722945146948) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 8560118003799113007142) (lf 15772278987) (lf 15772278987)) (lf 1958097)) (node (node (lf 918828891648401546) (lf 13422559304) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133602945179827) (lf 8560226073697495678984) (lf 133602945179827) (lf 133602945179827)) (lf 114912724066449) (lf 3547567)) (node (node (lf 117108257235077) (lf 950349690455752712) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655849) (lf 8781388847497343172622) (lf 3825655849) (lf 3825655849)) (lf 104576584825608356753915930) (lf 3457353)) (node (node (lf 855771900802187406) (lf 116012436684880) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 581699) (lf 104464342564912) (lf 581699) (lf 581699)) (lf 16443547845) (lf 12483584058))) (node (node (node (lf 79790579942186610048679940) (lf 524328) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 8707493781512778776584) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 7674728333653995716650) (lf 130305886871749) (lf 130305886871749)) (lf 8389566565)) (node (node (lf 927820697673220230) (lf 819754091852234792) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7852171315) (lf 936836692819181580) (lf 7852171315) (lf 7852171315)) (lf 134705007239381) (lf 3424537)) (node (node (lf 10268893319) (lf 116009215295500) (lf 10268893319) (lf 10268893319)) (node (lf 4228341811) (lf 8560226076996030562318) (lf 4228341811) (lf 4228341811)) (lf 6241820749) (lf 3440993)) (node (node (lf 1351717) (lf 116009617195046) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1062950677867495480) (lf 117111747289221) (lf 117111747289221)) (lf 15503777959) (lf 1597564)))) (node (node (node (node (lf 1335435) (lf 900799095143464976) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 116010422517808) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729259970569) (lf 828752495148138532) (lf 57729259970569) (lf 57729259970569)) (lf 16846250155)) (node (node (lf 2885787659) (lf 113261777895476) (lf 2885787659) (lf 2885787659)) (node (lf 7449485355) (lf 738665108900970504) (lf 7449485355) (lf 7449485355)) (node (lf 100949364644900102929465358) (lf 1071984262045827120) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852597305)) (node (node (lf 114908697059469) (lf 7527091336166825705524) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098979476296319124) (lf 936825693676109836) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1777875) (lf 3211569)) (node (node (lf 119309428007049) (lf 950367283044712462) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362510381) (lf 828752502127525924) (lf 4362510381) (lf 4362510381)) (lf 1876131) (lf 3195253))) (node (node (node (lf 11074084997) (lf 10201333784) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 950367285863284792) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906121) (lf 8707745998485074772004) (lf 128107668906121) (lf 128107668906121)) (lf 130307497500845)) (node (node (lf 9887797121270128132100) (lf 116560715481146) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362477585) (lf 1044909887320358920) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 8781695118660283990078) (lf 53331750395977) (lf 53331750395977)) (lf 2023663)) (node (node (lf 10403094675) (lf 102262903406650) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 801728704132038670) (lf 105015642742935) (lf 105015642742935)) (lf 729161) (lf 3350935)) (node (node (lf 1302559) (lf 1062965520469164052) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 1062940782262845478) (lf 4228341791) (lf 4228341791)) (lf 7315693637) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 102265185058846) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578930204834) (lf 1098994321514725456) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928551710789) (lf 9002866883166711824422) (lf 59928551710789) (lf 59928551710789)) (lf 1908945)) (node (node (lf 2080514063) (lf 13690994764) (lf 2080514063) (lf 2080514063)) (node (lf 102816619585683) (lf 720654015100207116) (lf 102816619585683) (lf 102816619585683)) (lf 1728595) (lf 3244301)) (node (node (lf 954846693886673028) (lf 950357387037261832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639449) (lf 765690005200125966) (lf 3825639449) (lf 3825639449)) (lf 1810587) (lf 3457359)) (node (node (lf 88521290481808) (lf 950350791846445092) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 129753110380592) (lf 1613893) (lf 1613893)) (lf 7449944167) (lf 548928))) (node (node (node (lf 79791760605869320014209028) (lf 1015848) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3020201997) (lf 7674485120582419595272) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 936846584397054000) (lf 114912724033677) (lf 114912724033677)) (lf 7852433461)) (node (node (lf 1187857) (lf 98964368425000) (lf 1187857) (lf 1187857)) (node (lf 7852204085) (lf 6272631652368769122316) (lf 7852204085) (lf 7852204085)) (lf 134705007206597) (lf 3408159)) (node (node (lf 10671546503) (lf 116007872364556) (lf 10671546503) (lf 10671546503)) (node (lf 8254873651) (lf 747685509006147604) (lf 8254873651) (lf 8254873651)) (lf 14832795852) (lf 3539297)) (node (node (lf 88255274414891845003001860) (lf 950367284655325222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 1044939577892864062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047028777) (lf 927851487487967304))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94567664025616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 1098994318696153126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503794375) (lf 1071984265401319528) (lf 15503794375) (lf 15503794375)) (lf 1925227)) (node (node (lf 110510650499205) (lf 109962706092076) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 765699906710355976) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 1071957873766367280) (lf 130305886822541) (lf 130305886822541)) (lf 134706416615604)) (node (node (lf 44531361898505) (lf 102262903357480) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 8707601870102859120652) (lf 64324987297813) (lf 64324987297813)) (lf 9003002018649834406036) (lf 3195173)) (node (node (lf 10330573028832560988180) (lf 1044951121422778380) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001260109995) (lf 6789140490831622602772) (lf 138001260109995) (lf 138001260109995)) (lf 12986944728738600517712) (lf 3211625))) (node (node (node (lf 872488965) (lf 918813497142902800) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 129756532932656) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 1062939679261065252) (lf 128106595147973) (lf 128106595147973)) (lf 68726792233005)) (node (node (lf 13624254603) (lf 12214337590) (lf 13624254603) (lf 13624254603)) (node (lf 7449600049) (lf 747672308155727880) (lf 7449600049) (lf 7449600049)) (node (lf 1071971074416656582) (lf 9002866893062316474424) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1693417238545760312)) (node (node (lf 114908697043081) (lf 918833286473154612) (lf 114908697043081) (lf 114908697043081)) (node (lf 93694038668630720082395158) (lf 7674674273965792755724) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 2023635) (lf 3326259)) (node (node (lf 7969822190145161576584) (lf 116009215361044) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11658900736126495391788) (lf 1062939682751217700) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 1925315) (lf 3408249))) (node (node (node (lf 11074183301) (lf 83571205537816) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 1098994319904112696) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 828753594659766310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1958119)) (node (node (lf 95117487743109) (lf 13825065024) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 7674674271766769500168) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 8781713156148537688168) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3187075)) (node (node (lf 10182836929063844724740) (lf 112158508318796) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 1062937482520002574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14564270233) (lf 3547567)) (node (node (lf 86441664369572064459407374) (lf 116009886548010) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 828755800662409258) (lf 12819292319) (lf 12819292319)) (lf 15906709733) (lf 13087522846))) (node (node (node (lf 13356032135) (lf 116558836432926) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 1099008065611399276) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458639373) (lf 882798990016774186) (lf 51132458639373) (lf 51132458639373)) (lf 7986896947)) (node (node (lf 87420906365063) (lf 14227865684) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929061900174174208146) (lf 7674485122781442850828) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1990867) (lf 3457297)) (node (node (lf 1237015) (lf 950373879711924232) (lf 1237015) (lf 1237015)) (node (lf 94298575369917379513745432) (lf 1062927584633159694) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1663131) (lf 3424599)) (node (node (lf 319523) (lf 950363985986175012) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1044932980823097394) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040927463) (lf 13826023502)))) (node (node (node (node (lf 1335429) (lf 9664200720) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 950363986388828202) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 7674593222366639472676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960235)) (node (node (lf 7379382255801213173892) (lf 11543511084) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129753983303844) (lf 855771899257929736) (lf 129753983303844) (lf 129753983303844)) (node (lf 8707800064226900869260) (lf 1044942872669356080) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543)) (node (node (lf 44533509398541) (lf 6442975272) (lf 44533509398541) (lf 44533509398541)) (node (lf 99517816152213) (lf 765688905688498188) (lf 99517816152213) (lf 99517816152213)) (lf 974937) (lf 3326245)) (node (node (lf 101715094462601) (lf 950340894765252622) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998013082) (lf 9002812830075578630164) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 876645) (lf 3178861))) (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 950367285460631602) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 9002812838871671652388) (lf 128107132035269) (lf 128107132035269)) (lf 13429788191944442740780)) (node (node (lf 13624500363) (lf 116560447045686) (lf 13624500363) (lf 13624500363)) (node (lf 7449600039) (lf 765686706665242632) (lf 7449600039) (lf 7449600039)) (node (lf 1071970524325265550) (lf 8560226100085774745656) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2056379)) (node (node (lf 936828446616682632) (lf 837769590544482358) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 8707800028486463782924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2023575) (lf 3506487)) (node (node (lf 2080595979) (lf 116008409235476) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244535) (lf 91270202916902) (lf 35738356244535) (lf 35738356244535)) (lf 1597603) (lf 3506553))) (node (node (node (lf 1105927) (lf 837753097870065688) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 950373883738456132) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 7010591501604692099110) (lf 13893214411) (lf 13893214411)) (lf 16040960209)) (node (node (lf 774698310208405636) (lf 112163608428616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031319405306755432466) (lf 8560145008904202862600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 114912858284177) (lf 3285391)) (node (node (lf 117108257235091) (lf 950337595827666952) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 7231862345302922264590) (lf 35737953558553) (lf 35737953558553)) (lf 680011) (lf 3293509)) (node (node (lf 105014166282383) (lf 116010826072120) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543153) (lf 1071950180540858410) (lf 4362543153) (lf 4362543153)) (lf 16443613413) (lf 13087703092))) (node (node (node (lf 40133852274697) (lf 12080021544) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251149) (lf 6272523563778688778248) (lf 3020251149) (lf 3020251149)) (node (lf 100344827885064449117683724) (lf 7231952432688632627242) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9224480056519836713138)) (node (node (lf 113810124955783) (lf 810734802667208734) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339638579221) (lf 765699906978791436) (lf 31339638579221) (lf 31339638579221)) (lf 102762974726248130400632900) (lf 3277077)) (node (node (lf 3691241495) (lf 1071972718918615048) (lf 3691241495) (lf 3691241495)) (node (lf 12416630936) (lf 7674728318260832927758) (lf 12416630936) (lf 12416630936)) (lf 6510321749) (lf 3318163)) (node (node (lf 1368227) (lf 1062965521542905892) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 882806692772347960) (lf 125908377215173) (lf 125908377215173)) (lf 16577847527) (lf 1597536)))) (node (node (node (node (lf 1335431) (lf 116557896908816) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1062965521945559082) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 7674611236765148987428) (lf 57729259986953) (lf 57729259986953)) (lf 16846282987)) (node (node (lf 900803498022609028) (lf 12080119860) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288686631) (lf 1098966279136378888) (lf 3288686631) (lf 3288686631)) (node (lf 61028331806735) (lf 1062963868517138480) (lf 61028331806735) (lf 61028331806735)) (lf 2023655)) (node (node (lf 10035389090457605734408) (lf 8322285608) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702322458773) (lf 8707628891700623392780) (lf 134702322458773) (lf 134702322458773)) (lf 581655) (lf 3457321)) (node (node (lf 101715631349897) (lf 950357387439915022) (lf 101715631349897) (lf 101715631349897)) (node (lf 8389140539) (lf 765702107344224292) (lf 8389140539) (lf 8389140539)) (lf 1925349) (lf 3342701))) (node (node (node (lf 4630814725) (lf 112160387203096) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061861) (lf 1071972721737187378) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595131529) (lf 9002839860469435924516) (lf 128106595131529) (lf 128106595131529)) (lf 15906676941)) (node (node (lf 9887797105876965343236) (lf 109963645616186) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702993) (lf 828737101985349640) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412361) (lf 7674728344649111994430) (lf 53331750412361) (lf 53331750412361)) (lf 8389501021)) (node (node (lf 1543675923) (lf 954863184882860086) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 747685508603494414) (lf 101717107859607) (lf 101717107859607)) (lf 6510288969) (lf 3277117)) (node (node (lf 12550660251) (lf 950367283447365652) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 882796797167697958) (lf 35738356211743) (lf 35738356211743)) (lf 7047258181) (lf 3391869))) (node (node (node (lf 9597689991) (lf 94568603549726) (lf 9597689991) (lf 9597689991)) (node (lf 129204227498123) (lf 1098994320709419076) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893197963) (lf 8707691956389057855526) (lf 13893197963) (lf 13893197963)) (lf 1941737)) (node (node (lf 918828891447050372) (lf 13422788680) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816485367955) (lf 8707800026287440527368) (lf 102816485367955) (lf 102816485367955)) (lf 14027432081) (lf 3293449)) (node (node (lf 117110136316053) (lf 950350789967396872) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 6789149494732342476814) (lf 3825655833) (lf 3825655833)) (lf 1810643) (lf 3391821)) (node (node (lf 855771900802154638) (lf 127557510103144) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1614019) (lf 107762877497392) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 13087752250))) (node (node (node (lf 79791760605864921497911300) (lf 13690830888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288702989) (lf 720654014831771656) (lf 3288702989) (lf 3288702989)) (node (lf 112713566560397) (lf 8560172049193664806954) (lf 112713566560397) (lf 112713566560397)) (lf 8389566549)) (node (node (lf 927828394321764490) (lf 98960341893160) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64324987412501) (lf 1044923083876270092) (lf 64324987412501) (lf 64324987412501)) (lf 134704738771141) (lf 3490073)) (node (node (lf 12282175639) (lf 950349690724188172) (lf 12282175639) (lf 12282175639)) (node (lf 4228341803) (lf 8707908115977032499214) (lf 4228341803) (lf 4228341803)) (lf 8389369941) (lf 3473761)) (node (node (lf 88253503491431971867082756) (lf 950357389050527782) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 1071957877122252856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9076870068535266164902) (lf 8322048040)))) (node (node (node (node (lf 1597579) (lf 837748699823554576) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 116010825220144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 855774093315014692) (lf 57729796874249) (lf 57729796874249)) (lf 15772246187)) (node (node (lf 2885804043) (lf 116560312827956) (lf 2885804043) (lf 2885804043)) (node (lf 4228259879) (lf 6789140484234552836104) (lf 4228259879) (lf 4228259879)) (node (lf 100949364644900102929432590) (lf 1071986461069115440) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1693418338862825560)) (node (node (lf 88520417992841) (lf 954862082686713908) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098977826827436180) (lf 1044912086343614476) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1777863) (lf 3260721)) (node (node (lf 6789122479188201341064) (lf 1044951121556996110) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389140533) (lf 855774099891798052) (lf 8389140533) (lf 8389140533)) (lf 1925351) (lf 3228021))) (node (node (node (lf 13221568645) (lf 10201563160) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 950373882933149752) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 8560226089090658467876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1067481769849749676)) (node (node (lf 9887797121270329483268) (lf 12483035194) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 35737416605737) (lf 1062924286098276360) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395921) (lf 9003056047545201262654) (lf 53331750395921) (lf 53331750395921)) (lf 2023615)) (node (node (lf 12013707411) (lf 112158508154944) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 828750301896310798) (lf 135802505322663) (lf 135802505322663)) (lf 5973286937) (lf 3375425)) (node (node (lf 10551960965571011592206) (lf 1071972719723921428) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 1071947981517602854) (lf 4228309023) (lf 4228309023)) (lf 7315693605) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 10603724830) (lf 10134610055) (lf 10134610055)) (node (lf 1053936882281627786) (lf 1062977069569114216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 8560226090190170095654) (lf 42336231399437) (lf 42336231399437)) (lf 130857723298000)) (node (node (lf 43432789811215) (lf 13691224140) (lf 43432789811215) (lf 43432789811215)) (node (lf 133603213631667) (lf 6051171644292049518604) (lf 133603213631667) (lf 133603213631667)) (lf 696403) (lf 3260685)) (node (node (lf 954862087250813074) (lf 950360685572194312) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953443865) (lf 828740400520232974) (lf 35737953443865) (lf 35737953443865)) (lf 1728715) (lf 3293521)) (node (node (lf 10805821592) (lf 950352990869733412) (lf 10805821592) (lf 10805821592)) (node (lf 46734412161093) (lf 130852622024752) (lf 46734412161093) (lf 46734412161093)) (lf 7986815079) (lf 1597504))) (node (node (node (lf 84122371432583) (lf 98967589650476) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315234853) (lf 8781289765007005958152) (lf 7315234853) (lf 7315234853)) (node (lf 121510062301325) (lf 855785088431358000) (lf 121510062301325) (lf 121510062301325)) (lf 112434676543674628493180980)) (node (node (lf 9346855575561) (lf 837769590141796392) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 738667307924226060) (lf 31339638464533) (lf 31339638464533)) (lf 121510330671253) (lf 3440927)) (node (node (lf 12282224791) (lf 950357387305697292) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 87970862727188) (lf 105015911276715) (lf 105015911276715)) (lf 794719) (lf 3162467)) (node (node (lf 88255274414894044026257412) (lf 950373881725190182) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 1062953976402378814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282128667113555558440) (lf 927853686511222860))))))
set_option maxRecDepth 524288 in
private def p23767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98c55946f98a8614c236ac6330b61087e033821e8c33012430c46c78e421b1c39983a48d971e8c3c446c5837606e4011466394fa17c403082208cc31b14003448383720e3223ac7a30f21119e3ce87b50f0d0ffe1eb83a7890e0ffa19fc3d30b8213b41f3433d890611d42b54137957607b409b8265067a082c021827714e50cf609b8abb0ba609e456b41379a262b6c19e83a7001a0094021804b008e29cc5698a81026e1ad456b85d31a262b6c19e83a7001a00940218a7300962b4c0238a81026e1ad456b8ac703da119c3328ac506160cfa233c3a7008e2a046898adb00962b4c276802500160cf45638cc908ce08041858ac503d604ec0a486eb0d8e1c8416783791a2a2aca233cd1315b60cf41d3800d004a010c539804b15a6011c54081370d6a2b5c0f6833f867e082222fc6eb02731ecc390413789da17045638cc9157607b44b48965026e0eac1d483cd06e62b3409c87a102762b14185833105c504e60f686610cca2b14185833105c904de27685c107a61cd436586ed0e961e7c0a4814b07ca0f9c33f8137027214fc233845f0cc615543b681890daa1be21d3c8f3074d23f62b284908f4319fc0a486d10f4123ce0f685d3067e082a3cbc6090bba1e3e314877f8b261e3c3d9877e874f344c56d8ad70d6a16ec4798a81067a2b1c66481ed074e2b542e686510416083456c830b0c122b1431481eb0cca04ec3c787910d8e1b2c39086ed059e0b341bc832315660a14539836f005a060c0a343a79a262b6c56b86b515020cf45638cc9157617e432f879706162b140f5866502761b045668375079a0b3c1d38d230e4123de39086c70e660ea23cbc5f9199233ec47e84430f2d23ce19e8ac71a262b6c66481ed062633ec10685cd0ba62b542218ad70d6a23f43cbc5fd12450cf619e8d1315b61a7432b8ad48d9f0f5c1ff433f850e1e5a19ec8f314e62aec1e78d1315b633240f6896715ae16ec35a8d0711ee349c1eb804b19f60a4c367845b07fe343427585431a520c3c56286650cfe1e7c3658735074e0dcc1ba8d1f159a2aac68d8d19043a0cfc19e8d2b80ce14c2694c4eb15b61ad4540802d075621f439a86cb0dda0d940a546cf95760f3c6898adb15ae1ad46648d290f261b3c39b83aa9a53344c56d8ad70d6a16ec3174d2795a60f4c4798a7300622b5c2348d1315b616ec55d83cf1a0e23dc69383e30822123c34e8ad50c0a17b4484822b1555349e6898adb15ae1ad42dd8d258e961b2c3c8862e9a0f23cc67c8d0691e7010c47982850f2d348e3d9873291ef332455d85cd04062b5412288f691e72aec1e781ed0416173456a824511e53486030821c8db71b6c3da871c9a271e5c55d81ed1a260dcc68f8aab1a3608740098061071629f41548ad89a3f2aec0f682a30542347656c8a7d01520e2a68dcabb03da167c2f8826315b202a41548a7c9a33086410d80130b3e098a689c7971a260a1453985d7050e332455d81ed1a32083418b831506222a045638ac5005a0f3c0f5813b074a1ccc39a86c70d961c843768d0f06ae051a68cca7315ae3324025820115a6123c234889a9a271e5c2eb8cc9157607b4104820b062e0c54188800b15022b1c56283cf03d634541d287330d8e344c3908aab064a343a68ac1ed06e6096a3cbcab31576339c14d879700c229f23cbcab3157607b4673829d043a17c456c46d38da61e5a664c2eb157607b466482650412081c2e9804315ae09ec5394cc985d607b466485d304120834143800d008e2a0418282f315b62b143358d1705c933ee0f6804b0bb20832664ccfb15b60bac55d81ed05fa0bd41828ac7158a2a04023820d0b32332419983311a2933ee56b82eb157607b42eb820d001a0094021804b008e29cc5698a811a32182c55982fb05e62b1c562866b19f60b941bf83331a2b34545664d1995ae16f423483d30bae18ac3c886cb0e960f9c27582f319de2b12388c6cb0e211e162c986d30f09184630886130ad5345e5598abb19ce0a6419d8acc9a2b0a7c5554d138012002c10e859f04bd344630a825e9a1f04ec1644d0d87ae012c2ec83fa9a170f5c02585d907f91bc61bf838a8da31b443784d0794e6341c5694d098f661c62683cad7091e11a41418888892b004c12f448f892a15642474d0588a61242681c7950dc31dbc3704d01805a0f5c04e81e906f204ec12887190d8e1b6437580bd0292116c27583fe99ff1b7467ec7a30e9533ee33582e699f307b402585d9041533de3c887098f461c2267ac5bf006607fa3c0c6cb0f02164a679c0a919e3186c12f40f98f761bea07bc0f7002603e2677c66b06221a2a420c36106a20d8c420484b86aa0d944254ced815e15aa675c0a90c2a098a674c3d10f521eac3a047558f361d52673caab15760a5c5594433845e088c55144278866109c2984ce58c3a097a671c6b30d6216c2670ccd503b211260da80228887112428f84428c330f5c28085d507fd185e30c86170ad5337e2a381a499bb151c0d34cdb8ee61d863dc876088db11342364cd9880a12b266bcaa7156e08cc55e438b8c36098a0d4c6fb0f761bca0cfc1a90a46067a1c4c38b0ad20e2266ac17903660762669c8bf072a223a668c1b703a5333e2a083570d45332e1db8cca999b15fc299856f0b11332e0b781c08b0b14ec2c240a78146029c2b54cc9827e0b920fdc1e503f5) (q (ReplayFast.packedGroup 6 0x1b9a38bc79b0e2d146e3d5851a8e2b1eac38a47678f561ea2366c7b90d991d5e3dc87568e531ee439445558f76155239ec73d0f191d4639e87508ebf1dbc3af46d78ede1b5a398c7990e611bbe3cc86ee8cc31ecc33045938f06164a2aac7690aa91b363b585548a371d9c28d40078d9a001a364c6c9000d36e62f1821783ce085a0e0c16f0b0607022c3c57f0b0d140e2a1857b0a05333e3488cce9997160c6654da38a8e368a19fc035067d2b4e0f88ad29a4307bc6904aab83e22aaa675c1f119d533960f88ce4871707c41c5420f83da083a106c1ed04190fde1eb83f687fb0f5c1fe466f89ce19ba0a1c4e90285082e0f6820a840f07b4103422183de088212dc1f104b508760f7821c843707bc10d421983de0862285c4e30a15141627185048a13138c284445987b611621fcc3d707f10fee1eb83fa881f0f64207426383e2098a12ec1f104b909860f8826084bf07c412f4aa1826e2a82173c1f305cd0ba60f982e885cb07cc17242e383e60b8a6b8c3c11ae135063498d409b6f05c40d04db5837e154c24d4db382da161629d857f031235342c24db1889e1242699c1691a6536be26a84409ac305b41974d178bd218123bdc4050a611de60d181a7029e35823a5c4ed145511d623a874a8deb15fc68b87790eea1dec3d587af0dea36526d6c0e501ce008a6cac54106ca01cc2fe8d949b5705cc6ac45898afe16226d4c4d90116068429684468def15041b280730bfa062437b86a49ad70da40ab8d6a9b4f160c0b481c0841307b41044da5828a34ea3a9c7ab0ea536566ca81889b4705cc0ed808b034136861da83d08e471e8c3914d9f99921a926cec4e90a611b9603886e49b370d546ccc6910d49365e064802289e3137c2784d958a321a92372cd7d022a1d4c3d586e49b27100c2114d9183da0c6a6c3c31b1b0e0c726bdc3c31af533c60f88cf09b1f171c2d84d8d82d2061a6c5c22317a53626229856a9b0f011c1054d85880a35123a3c4410a5a0682374c7470dd11d663dd87589b0700e40674d1183e23442696c3c11a593606395873e9aff1444287832e8a07138c2814ad789c62b5a6bec5fd0a7a01c420184b9084535ee1688ad899e71a646798d3e9af31cac3b84cd79896092466b4d7586c235d26bbc213065d33662668cd89aeb0ae41e84ad986d22b62283c4e30a0d33ce35783c3036e33cc6b84d6d8a8235b26b9cd630d4505460ac8151004535c60bf8d6f836e07626b6c1870dee1a8a6a7cd4f0d3d35ae0bb8d698a8a068a6b3c55b0aba0e326b2c4df0cee13ca56dcadb07a134761e18d1c99bb022c66e4d638ec21e9a6b0c08500fe008a395c7bb0e551d963dd87650a35357e34986970b611d163a387449abb0af41e8475d8f361d726adc06f031133ce679838e9ab30f14668450782ae141a6abc2d106393556273856a9aa7029c0114d5189a212b26a7c515084508262e682089a5f14dc26085868df71cfc3a187bb0ef61bec3bc8d2f03811cb63d5872c9a9b1dd46a5c7ab0de9352639f87430f761dec37d8779038215342c44d4785ea1eec395832a9a8b192c2534d279a4e1bea699c53b0afe06c469981c09a871ab435585b09a83139c355866e9a7f1abc1e286c29a7b138c2bd85069a77138c283450387d2140a69ccbdf17860aac5d74d3789c6140a69ac77b0ef134ce0d48186812f05f42048530812b025400480969a630d3c1e84d2f8a221622696c2d1071934a632186470b61349e3dd87709a4706d407281d09a3f1de43bd87429a3b0b441a04d1b878205fc6684d178a7616223dbc7b90f6d34562c183b303620702689c4df0a6613cc66d8ccc99cf05dc0d147038ef61c0a664c7790ef61eba56dc6fb0f761cfa56cc1770d320d0256bc57b07d21412563c3630a820622555c0a519e117ce2fa85f30a61087e0f785f5043d1c860f7836b067214c42fa8cc88e3316a42cf805b04391c1602080d68def1ebc378c77b0ded198e05280ce874f1754280868c84cf172c2138604813f1bc404f81f304ce2b3419d879d0f120e9c1318a7d15660ab456c85f104350e9e030821884cf2aec13382991565099e04f8abb03e60a9c1528d1c813f2aec0f9809f159a0a7c15382a515562b6453e85f11a41027e1b98abb06fe2acc04f829d15b1027e3908ac7026e2a8417c8abb1566099c11b83a70e0a1ecc38c809f0c16193456b409f957604dc5508ab304ce07cc0f28251013e339c68b866281b302b42b540d581aa002c06c44958be2186c24a82208f0f185412e43a7826e2a840f281f90f0e07dc2df8adb074e2b5a683c05f0a611cde3cc87368793073c1e44cc980ce0872569c0a904bd2b161e9846907cd2a0600480f08e9f1dbc3a74a73880e111a4b4c2291555259609f804102b5248e242856a91e71024011479f87a613b41f2472195761bc4390833303e61e7c11085f115b20a74559837f054e2b323cfc06114fa0a6c559837f054a2b32390c6f106661c8455d479d83e6167c2d28221002a0ba23c4c1f30f111c860f987210f13004c00d82210b420ba2390c1f30f12088400a806105d229f42d2829b0e411e262cf85f104c62b6414e8ab28de32aec0f98aab0542339c151829f14fa2b6456680a90de10e9e2e781371542009401b8033005e2b4c5408a7307ae14041d3478783ca170c18181f88edb026c08080b48e43) (ReplayFast.packedGroup 6 0x2422389c5ff0e7a1c4a756c6b510f93aae2f88d209d5300bc0fb43298152018407d4327865214641934ea78476090455b40b780620f8c67f80b69d4b33dc3154ea38bba16e4734802f03f53a862188d0c971b3a845c6830118593a8617982f1170d39ee20184b70935192601c81191cf5102e324840b094d3a7e2bd844f099618dc1f9848a9d3b10dc2e5803f07f93a6e29b84b70b0d3a6629b858c8f2f16cc3cb4e9780c239d274ac545010a05540d04e9384ba098c05282949d1700fc2e5843707f52a9e142804301ad2a66553823b045e091c54c4aa79d1609041148aa69d173a2c54e4a8195020342742c5d7062a1a2a60cce8504d209cc60c4e85984a09b46354b059d0a2c7c1398b049d0b09f413b8c24991706440464c398ba63a141054c1f983e09cc13c8c38983f307c13f8c8a9d23174c1054e8f8dd21df2746c61b04b93a2e11a8c0a9d13029c22480ce9d0f01040b14e85801e00446af4df78be237da741c5390b113a062a585869cff15c42c340ed81de03b40114e7d808a39ee05080d09cf3011c02585049cef367c2c34e7584421a5c2f886c29c8b1cf42ff4d85877e0f560148da7038a15440d781ad00a2146c0a483d51b0936963b38d4b1b492b5e2a1850315ae19c40a28e448bf7079c0f5832c882f17ec20b4e738ae6161a738c7010eba1bfc2c180df0806146c2a7849a9cdf15040c34da58a82333c6d281869c8b1a447224e6d8be60882735ccd51cd607646708567081a12a2735c52d02fa12a422bc457004536b625684ab0a5a159c0ec46258a862b5a2c9c61308b116162a1844688930104022850483a7074c6d681d583a6075c0ea817d0891083e021820e89c3028407a446b8a76162220bc4bd0ae614ec2bf8585030e00a420b841d0eca153c270846b0c4a164c36881489cd317fc39e870e9ccf2f441bc8bc29ccb15942454e63836e0752730c4d50885397e20680e9095139762d2868a83a706cc0bc81d289e715bc2794e5b89b204d26dac1b31b691e2e2ff80770dae1e2a72cc03901a1395e25a849d889a12726a3cd470de537160be8dc49ae719dc6b984ee9cab1a446f34e538d5a1b0a728c7090db9393e1468ceb052924a633c867712512bf657e827304da09f45874afd95fa2bfc1378c1495fb09a413b8afc90a714e429a854110a539262f585e90a612eae5d582f51c91083e2e9828b041d2fae0b6818697572eac5f54e4d8d4633242c341658a820592725c00b04bd2eae1788baa9c930c0c5cd428985123442723c2550b61379e29a86770aee379a722c16d1ad9388656e8a7702162cea0b2c5730cf238842c4415f82ca00340af4e438cee1a8a720c043019d38fe05480229c7b132c2554e3b87b615aa71cc5d70d0938de6a48e3599923332719c071022938c66938ccc9c5f037408a4e2d8bce17242d84e2b8c3e02bc12f4e298362389e1de81c29c4b173c711c60f0b6138866648cce9c3f0b4470ec6af0719386e67f83e29bd7037c6f5849c9c33037c0df4e1783620ef46d34e1580da3402709c5d107f5384620785309ac713bc6b1869e9c1f168434346698cd21a1a706c0a1019d382e1a586a29c131abc3614e078a56111a702c405094d380e290852f0341380602283f89bff14bc0d14dfd8ace12426fdc5d507f937262018d1289e315bc29984bd07be13c2279cdc909e537e61fe85d1092137de03082209beb17f46cd4d4f80e217f46a74df385be19ba6f8c5d90d9d37be3ae87769bdb12d46894deb8aa606fa6f4c3c703a5379e6b984f29bcb352c3d54dd3899a374a211c40301be1eac3a984229bc715942494de18d320f1c361408f80ae023a6efc75d0e01377602080ce9bb711442d84dd98d2a0b54337464588aa191425346b3836e0b446b8838d07121acc5694387870e15aa6ebc5a10d0937060bd8dc09bab02a467847ab8dfe1d6c3d54da58ce23692252c617094a11626ccc3571b31374e20284a89ba30f7c66d4dcf88a612326e6c16d06ae06226e5c40309351ed6228856a830306043da4cdb8ade19dc6668cdb09dd37263b087730b11371e06d849c89e313c43b087730b0d370e6e186c29b8b05e40114dc38c82127a6e0c2d3028536fe22784a68d1b100c24f46898d1a16643444dbd889a126a6ddc553093536d60bc814286fb0df42aa4db3882e1d926d4c5cb07f5361633086ea9a9319dc6674d199a320622697c04b0bb2083a68ccd4b0eea1632689c44d09311b2636486dc9a1f101421f4d0186a636ca67ac03b007e1412562c1811097017429847bb8ce2051428447b98ce2188c35c47b582f6008a3d9c2f31a011eae2c08db48ef315143bc46e589721b923d4c57f1a911bee2bf86fa8f47151c6d4479b8ade344a3ccc4cd1b091e362bf8d2e8f0f07c468c478383e21e1a3b7c5bd158912560f884948ed70d844254433845a10ca3b4c1eb1a1d07960f28cf48387160c0e1458d8afe1632166c1eb05990b2e0f582ca859f07ac16742c983d60b22128c1e904a10f8e1e983e287cb0f4c1f243e187a60f821f3c3d307cd07e60f281f883ff07940ff449b8b02126a279c4df09e513be26f84ee8b1715fc2c541c78b06071a0dfc583037d07162c181c489431604250449f8b02127a24cc581093112762c0849c83fb07940fe41f783ca07da364c7a30d911bb63d186ec8e0f1ed438346e78f36))) (q (ReplayFast.packedGroup 6 0x7142a98f38874f3dd41cf835912920e9c261867b0a7a23ac1dc82f511660f86348816f07c119ee33e867106b224a429c867b0d220edc0b782f507c30cac3978d350e060f8233dc935126e140c49944c38cf60f0c34c8f691c12192c323864d0ca2130c7c283c307722f5415c891689870ee45fd8bd517fe2ff415a82bd057218bc3c887950d961d7c2ff84c301c6178c5a08d21176924a633889471286140c49443a7873e0e9c29e8f89170223aa7c4c3a7073e0f0c34c8f691c12192c4758f8587722fec25b88e4874f0e7c1ac83a70d1e1a6447585390d461e943d780f91a6a16242a68ccb11650e9e1cf83a711d614e45c0c8b30cd33d8c3d287af01f234d41f0cccb0a9a16221d3c39f06b225241e18e090c9a19441dc8c0317fa2fb45ea8bff0d1216cc15a82b90c5e13ac3c886cb19fa17fc1f085e317f22ed41d3833317020bcc5f243f38d1215942ad866907e63e127c3c5650ab6140c1f486691f0b173c2454f838ae616227bfc5731c9b14e472649499efe228c1cb8f7f129222527bfc9491eeb0e7c7bb49499eea22844a48f7f0af214e42c48f818efa1d143b8872b01f2224c7b7c69106a23dba7bfc3c30d323824325865507722fec45084b511393df61dc81c29eeb0e7c4a4c8a311d615c429c85890ee21cac3ba876712923dd4459494986b214e434889489eeb0f0c34c8e091ed2192c1dc8f7511c935761dc8d5c9ef71d141dc83d09ef30e7c44a4f77872623027bac4b517f53dce1b082c307a13dc63488f6f876e3d7e0b78f5e9b7b12d46de4f6d8c9a38224a4c3b702de25241954f6b8c963d9a4a4c2f50d4524b651f8a1f02122662494c949125224b2069c28501a53da632a8f678d320f0c70443f78ba20fda7b2ce0915560e3a4a4c2eb125219f44a44d638a6a358a674cce90d45116630f845891e70f6447941af856a0f420d6c0f91c2d01563a083d0800f01540d681af000e1bbc0a34f638d220d443514f318dfe05141b78f309ec30edc3798d4b01f21cac3a08f5f838a0cbc15083d095b70af456d43e58e9e0f923b1c75d0ec53cd63258f349ebb16b43434f5b80863cda707c5951c1d3d661808c369eaf166c2d58686895f12bc32a84a888bb160c0d886a908b9396e0458e5a9be3012c6f84f5586263d4e023820c9ea304fc1734f4f8432086c03285f2994332841398c449e9b02bc131447183da07c4146446f88de152c2384f4b8a42148c1a14da9885e36a27a4c5351ac93d1e2e9820c9e8b18541314f4381be126a7a0c05701193cfe2cb85a50d093cb619d82e88cd719ac7964f3d896a39fa069c0a501a53cee129838e9e73145c2504f378bae083279ac4d109553cce2e786849e630d5c34887670e5a333c1958671058e0c72797c35b0d45382e10082948aeb1a44705445d8f6e1d842bc85350cee13bc22e85748c4f189c63d4f2d8bae1a1a22ec45d0d713cae25f8e7e9cbb165c72e4f2983da0c62793c57108d53c966c68d4d08d52b6e06e83b915b60712791c3d11b020caa0d4c3b302d23ba40d48ac6928315041b186a49243309c1368c6c923f248433c8677123d2486490867d12813c861ec84e50a613c7e06080c7004536de2a2814f1b6d3c7632e865b19353c6e16b8f169e33165c2cf86049e2f05c40a14f15984209fc6484f138a3a14a40d14dff8a4237fa75ac1f303de0d0a3f4c4470882172c36746cd933214c22bac4df0aea1b3203ec7e90fd6008a03dc7d30fa2008a000c07b000201f2353c1771d691a86350850f0d4d3b0e2bc83df1ae53a9e0f78ec29cd308ec7344dd18a6e3742645c03b1915387e11f8ea699b714cc66d4de98786387a6ccc5411b3137362a08dcc8a0317542804aa7814a2a9a3b7c0a904b51be60bf8de88aab00c43b7445785b23502206c4ad0956103422b451389c61be224cc4b708061262252c0f90b061aa468a81b10a261552055c56b0156129268ec6991a39103e02e8429081d3c460db81d098f731ec1348c96995f32bc64a822b18bd34de1eb85ab0b3615142828d3702ae1a1a787c4d91e2110ce54c8f0f0866304411c8aac87030e042b54f0d9d260a3a3ffc6991e191ff63ff84b5097a1ff23ffc7ff096e1fea788c3d707b2022c2a384409e1f2a6455e8c25044e312a786c1770a613c2e0bf83448a0314041fe4f098642173c18c866b0d090ffe02285d107fd2436486867712213c1e187838c9e0b07cc0f88390851302941444f038c4216c2780c05b01193a460218e909dff165c1054efd814a096a77dc5cd1df3010c1054ef7824a078277ac5ed04353bce33282ce9de308ec13a886c9ddf00bc7284eed8bda0cd410d4eeb8b921812774c1b11b4d3b9e2e68ee5807a082a770cee10e193b8e23288889dc31b5c03a4edf89da23a276ec02d0ed93b6e21d80909ca339440ff4ed98bda088276bc66502760b3276ac5ed1da7016c1104ed18be2086a1d5c3ab016a3b3e37087389d9b018410c4ecb8c1218aa764c05b04393b1e02d82189d8b016c2f6821c86fb0404162437b8ee20dec1be4e519ca202d2761c21d003216c2760c59704c53afe2f8821c9d7b107c2ff4ebb80ae03ea734c5b90bba39a40fc4eb98bba17fa068c0fd01a13ade02d80229d6b0da40d346358c6a16c2759c0a907153ac62c5858d0a96143424d4eaf8a721632693cd270389242e487890b096a) (q (ReplayFast.packedGroup 6 0x21d220bc1650892001c46280070fba05dc2b98539112e232467a8399011633742a388b503420d240a28de71aca1d8c20b47dd800e05dc1b48cdd19e905960b2800710651f6634883551b3d1e8e0b783bf1aed19ce33c85748893059400381ab1066231429c8f830ee21dd43ac87670a720d7444b8679073215d445a88a710ea3cbc20bc5150d1e0f0c70486410c9637b4463435d9ad6055c43a88a71b36251c2fc87a3118506fe020815c835b123c065888482cb05940d5c0071195059600388cd000e1f742a08f830eea352c3b3877101f2001c3ec81690b06061c0c481ab114e05946a48d32835715047c187751a9605a40c4806b030606b41ae877101f2135c1e186af0d32382432181350266032c06d8ad3037e06ac1c7435d8a823e0c3b880f9000e385c45a41ad8892001c4628833035a0d740b28399114e22d47b48672835b15cc003883308d61dd46a5876702d2112429c8583035a22d420b88c317f6229c34883571a9237346cc89cd119201ac2fc851b0a86100426c844697f7001c46284d90ce61f761b288748ce72fc425a86af07861a64463864b0d85105e0038573106611ac3b88759118a3744339841706ae229a339c4bd000e3da435783c30d322f643618bfb054e192c49288c688931124175837088931f741a485730a72001c462883302d211ac3b987750ece352c0c4806b0892232433b8cdb1c6e117435083dd114e22d42fc8f690885112629c8349000e20cc0b4857308d61dd46a581890ee203e433987d90b0613ac0d68449114e34ce3488d84889314e41a48d4b031201ac44b88b505a21f7c3ed84d90d321abc1e18e090892194469483ef0885341e34c83c31a0d06b62b98007106611ac0d6877099eb23246e888c28fbb001c67a88c2882f15cc46287dd0fb220cc45384bd02d211ac34887710ee61dd472687570ece352c20b4cf58ae633d2683cd291c1133d643a8ce78dea20ca5fcc24117312fb62fe887497032e043d747478a8e15cc29c8de71ae639340a283dd09621d1a5dac4df0cf215cc29c858317691c0e1ad8702976b1a441a5816f0aea39346b987a508261d925c0cd3512392b6e26a83e909192b160318d068ce715cc79244179b3219cc33a8416951f015c01149d18a6a390a4a4c53d1d85251e29e8df4928714d433b8f62926f06e478d48e79bf2123233fc47d1c010e9e2fc86a083530ae44834007800e23ac0d4800707720e9c1a888b2874f14e400388b302de1ea41d344f7808602941428eff04bd119e33f84670bfd0e9e1f883d0835306a400383a708e70d8443e43a7874e0da46b5800708e606c41d98bed0d822fdc474856f199a1bec3b883d101f213da239cd7b118106a600381a907860ee45ea83f1857221f20d4c1a9000e0fc41d9883f11d238c477443f1800e23020d4c0070352051441f88c106c60ecc69941a9800e23041d9883f10fa3ba40d480f900e61dc446b8f270c4a237a07bc4d7091d001e23983f101ee060c1d382eb1162001c47380f707e211cc2a284e310f622c47a7821305722eba239c0f7074e35ec2fd83f187e211ca49ac5391f061df43a289338ee21cac07c8f6e88e711cc343c36106a221c2239c5391f061df43a287710e5603e47b883b907a20ae443843f181ee0e9c6bd80f7072e0fc41b08872822b0af408a43f1874e0e5c6b585391f061dd43b387730ec215cc45e86771e921a840a289270a8e0f5645b85fd10e503de07b83a707aa20f41b181690a8222c434883b71ec22b6c6c68ac7103201ac1f88f3103890fc606d80e30266134447143d587aa14e47c1877d0e8a1dc439580f901ee3dbc41743d581ee0e9c17585391f061dd43b880f90e560f540b48d4b06c6062403583b907e2071406d80e30266134445643d58a7205a46a58363031236342c18691076e38dc1ea40f781ee11cc343854102d20d8c7c187751a960624035877101f20e5c1dc8adb038a203406d80e30266134445d468788e617ee1cb88be88e711cc2a08f830ee203e41d38de903560ee46d3447387860ee45ea82b910f51126340866e81ef03dc22442b589ae04c207bc1bd1ed21abc1e186990d86192c3268473107a20e41dc8cdb01c62fec5ea83dd168212d415a80f7106e1a1c4154473837a20f441d88390772038c5fd8bd5168212d415a80f7106e11cc41543d58bf60f52494c5b903fd001e33b85770a6a137c2c1869106a20edc0b78f631ae6379c3d283d3006a03e43958765199607142fd800688bf04ec164845f028d249e1b48ce688930e5c41843f195b6202a026c3f119ea112473c804c924b12cc6e4491d8a723e0a48bc5771e911c0e2fe86a08d970fa40458e608d0f032c247467b87d2150c4798081088111ce26b857b0c76032c2488131026a114c2278eba881f11cc2b543a7881e0e9c45145ad872e225227bc2a90385103e1cb83a7112a0e9c20788a10a723e047c144c3857a38ba207c3b907861a64704864d17fe103c34486b51805103e1e183b90d323824328864d17fe2f54323864b1ed225241d384c30d5e1ad45fe8bfb1806103c1e78bed11320fa43128443032a0dc2207cf570af6274420c841f17f22a3c27b85d507ea2b1420786870a6216b40c086c51b11130e49385391f061dc43be80f90e561d643a284c3123a1a441a88f5e89870f0c34c8e090c82192c49280e30386) (ReplayFast.packedGroup 6 0x29f653e8b7494ff2de45b9841d14fd29f653e841d16dd23c663a841d156523b62bd83e9091519f633e88ec91df05cc0e848ed91da23ba33ec6790cfa23c2728caf101fe2a22476c67711d90a0614085bf1ca11d8e0b88762985b06d40e84b87970e0c147ac4303860630b2797c2f5186d3ca604180891e4f008c3628f3a9c2301fc045818f1c213c960ed8daa8337066c0c685308e431c847a747b58f6a16c278dc0670439061e0b68357030d18de31b85b09e07031406680229dff36ec34c8eab068d3bae14b829d05362ecc5fb8eab167d3ba62f68d209d871394273855f0ac23c0a75dc5cb07f93a7e230841b07c50f962df803307ca0c1a740c523066e3a02390c3370e413a5e1ba837917913a2631d848e9d03087c11080650a610f9638684ed07c90c1e18381e499ef33dc0ff4e61886e3982617c013001602425c7c2871dcd0bc6617830106060bc45c74c2f9d020bcc1828c2e9d032e1417a8b889cf7040c5784e798cca0b320fec22503f939de0bf8dbb0ad207625f5c34f17d539d60718e7182de0712730c5cb0c09356e29f8d5a9cbf151c47980230106110272dc05709c106ce0d981d09b9f05d40ed80e703a1071e04585470af60fa431284d5038e11040a788f30186373a0a3c13b028d38e60058e389c871e9439586889c7b0a347a282949c7715bc2b888da9c7302a46a94e358a7239da719ccfb041a17342224deb9d1e044a6f3cde71bd538c67a38293040d38be01e8e278b9a08320b1c4e909c6058a6d0c2bd1b41385e18b8f52960f02a41314933897624ca57fcb0715fd328e73a8e9702fa0762283c5450a0d01362a1804c986f30dc61782f9194530de17682f1186d27564ea856a8d4715041b186a29c0333c46fcc0130439375e6eb8eea816b00b405a4df5862a3cda6f9cc1d186608bc6064deb97322e741228ba4960f09cc13f827d16412bfe583827905062bfa583cc2704ee2c1a595cae505522caa6f3cde7047608dc5f94de797b608fc5e94b4585522d126efc5f31c21343e30e825c899313246874dd18ae212fc2c54dc9827a056a6ddc6990d85369e29681d097270cd410c4b8797260c0c5c34da58c2a2b4a233c4670639367e0d883b303852ed60e281c30a222ed26a0c2c31c6524ce2b9858a8a9712ec49987710a9510560dc84148a6714cc6a0479d8d2a37ca30fc61f1e991e2619d837f0f121e741314d8d86ae36926c4c4e31d11353e29e8d4e8f6709bc3d94ad786ae2b5a6c2c4b91ce135962b9878c95871144310454d8d6a2b0a2a5c0df097635942c6854d0a9614340e18ddf1e8534ce06f84bb1aca162c1d687710d8603e43ac86411a6535de2608e989acb12ec2c589330ee1358e32e8657091d355631d84d30921354e1498f4705192d8e573810b16c5352627484e705c9332e1a683d0893737bc24d49cd80da0d4c0c449338eb203e406f81c50386145c6dd47a98a763e0a37fc0f913990ede30186fe81a7010c06941ab83560eda396c3b91ae91bfe30085b08cd3114c058458389ca38ea2a4c64b1a6d119e71c8318882b0b7478b43e183e63ca21dbc5390cd20d441db83e10cca05bc3d483d1126a1a442c189330b1233342c6854d0a92332c37f87670e5a146c352832f082a16d42f0822f08cd35062b784ee9a77134c32f4d37889e38f21fac3f50a093466260806f1a3134ce69984bb1bd534ce28b849e99eb0ddc63449cd83622732662c70101f21d743b88e8109352fee3ac8e7a97db16c46718d54976b15342c34ad5889e132c6a249cd81ba389a49bc44f0f311f762688d4482870b740a147a395aa30fc1138c5e8f27032c72d47638a5205d46a946a78d4e229a3a3cd411a511bf61bc8bca8d4f251c43a46898d220d543d1450b9a76142c2a18d0c8a331744367450186ae240226fc13f0893011c0b1441780921402209c3a90e6e1e4a205c14d126d0d761a883591125071e2a38155009906b61398e6883570d6429c83b70cd20bd41f0416583e607c41c440a7800e233420b81650356029c275800706ba230c2058689112e2ed44538bed09ae14d433b81ad116a071c34786af07861b0c3258651118e12dc662440b8cee15dc2c1840b114e05bc3488bed0a6a137c34f8d630f4a1ebc3b28d350826161a205cbed035a35ec45a41c79c6a1a7a0d6c4d70a6a19dc2bb81ad0dfa1e9c3b9869f1d36231c22785191e6a06c406d83bd038d06b635485770ec21edc27786b907ba188c1cd81ac86bb105c26b81650356001c3ef87db014e14d433b857709d6022c2a3835d114e05dc3538cdd03421a2444b8349028a1d1c6b2868f0ec21e9c35083990bf222d422186af1be60fac683435d8cee1d8a053c00702ca232420b84d7014e102c2bd8d3709c6001c0d587db114e15cc34888c306ba225c33c8399069622d472684b7118e113c32586af0ad63cd46df81bb0372018c2968e9500450d7645386910a720d7443a87a506aa1122053c62502aa055c05346cb8c760a52053c5030d96029c2e48f5c881705dc74a8d6b082e135c2bd8d3709c6001c0d587db112e21d42b98679014e230c38187af1a6a0e6474d88b5118e113c74f840b19c615ac72f86c4814f15142bd84e30c4a0fa40458f87029e110447980a708a62b6a224c72b0f45105e0d58449000e059420b88c5119233d4453867701161d8e348874706aa)))) (q (q (ReplayFast.packedGroup 6 0x21b44e3828f039e120454047f9824a271a398c9591422149428e8a130882106c088881c823b03f408e80770836284a1b3c7e712f600943858731044a312c1b38183037e26b43fc818512b22a3c62ac99505422822625c3cf14112dee0c889c68fcf089405981f504fa0a3443642ff8d6a224203cc70d0dae01e44bd8b7b09c61f9c17f89591d3a10c40fe8a1485ff00bc11284e309d2014c47382ff00ea26b40c1815c96f700fc0248959135a014c17f88e7821628223f3c07912f600bc1128a130fce00fc0248959135a014c08682fe8fcf284c4bd870f0e7a1c3436b855f09c6155c3f38a150bc617fc20888e707f11f9e2718e9d1d762564208805316f501e6387873d0e1a1b5c11284e3008a312c50a8e9d1d762564208802b00a601e43f38183037e26b2625c4e3008a178c2ff841103fb1a746fd8a1a804b009411284e30b8a16fc5088a1707fe25ec7548275141100960fe8025005600cc4ac89ad187f303c4e34c11941e0a7c5044a8f8072139427480a1151d303e27184e9032205723fcc3490a4e14a40f981ef07c23ad450589f3064a1fe20dfc4e309d206fa606c9b5030a2582605c9af030a256a17fc22700560bfc0c28ee103f92c862bd8490961f2c841418271161d2c86590826f18d92f3e13a827b13dd2e262348a4e970f11945294b298ece352c6ca4b25964e2ca42308b2486073cbc18143838b921a2a17ecb8705f60be417e8b8887030e0c1c04b7b821a01da5bac1b71c39128e050811d094639f25adc52f1d010a060178280961b00b40a44577814238e229fc53f1a3114d62bb8534830f15040c34b09837a077a575c5c11e612b862b88e1495a716f474f42f785ee3bca55bc11d16e91e7e2e0879e955b00f46fa4aa985163a4222cc0af08b1250e15e82b711091ff6690859f15a51fee3578f648a6b14d46b946cb81961b2a3c6cdc90f191e7601c8e0c8d631ac43ce47eb8072029409380ce8fcf061403c47cf8b6e11a46928554840f011c18982068b0b01141ff84870b0a384a1fac57b07e919ce33987cf184608bc61f47cf8452088c64a467398be312411d8c0e8b5716ac3398cd7048a090c55646738b562aa4623824718a916ae2d58673045a08bc56446738b562adc11a8c828b5708ac1198231157908fe11f85ab1be608ac1198c24847f19cc7b88237047e312a339cc0d1816091460845ab844608a47c445a38b46318c1548b5a8b470a8c1508b7a8b3709ec2cd82a305422baa2cdcb0d05522b82158cb0916460ac45714583989a327c1588b6687af0f5c5df829d17590f5e1518297179d01f66ac852f1a7d01ee065863b09ae3a2432f8e9d025d00860718f7c80330f5c33886790cee1f3c70c87ea80231fbc2c1807d037a00442d385ab09ca00841ec801f0b46166c00c87df0fea24d4003807b03be05dc34c83c303363a9c1a2407d80fa1fba2d7c69102da1d922c1cf9f0fad01f63e38f9f00fa1f5a2bece171cc501f635785830ada14e41eb85890ee21dd43ac87671a9615f403e87e70fbe1fd43e987bb0ce63d8c3e28f970f9d01f635785830ada14e42c487710eb215f43ba87670022008400f80190fbe1fd43e9894300f915f6357858302fe1a6479087e70b5e15f23ddcccf0f76061a3f3c6af0b0615ec1e281b70a42148c2a18d3f03b2190406d87e68b5f0f5c2d7801f003235c46798e8901e91f9e3f387fd093a127c20187fa9a273d245ee450f896a15c428785150b0e37bc6894fa78116337a7d2c245047e2a7261bc537124a1d6461b4d31876a34c260bcc6904e6305a7d1c35107a133760ed817319b93e862a387fe9f3f1f7c1cb87f49d13135c0658e889f3b134c31d88ec9cef0f1c73b4f9b9d2e2f92662c403096e331261bc7711e790c0e61b830305fa30da7ccc5450a09160e0db8582870f14e41c34f978ce238662a28e189f2b15842984f938aae39227c8c087026937ae6f58586884705a42114f8f8c721b527c6c5cf0b6133be2eb8cee9f17055c3124e83820229b26c3ca8706f22a2a6a6c16d06ae39bc6a68e829ad3055c6b4406f9b22361a02ac16d00de14fc1a7805503113e261128c829f0f0dc475583449b6705b43488d991b6637327c2c691065538660ab85089bcb0e5c4414d859b0a146c2a88e189ab7037c25c840302d237946ad44238a7e01bc2114ddf9a56377a7c0c55b0c4130c67c08c8118a6088c6184f819f02308c1158c0e9f03089411b8c489ee3315411d8c469ceb0efc73a4f6f89aa12427b0cb9504762eea7afc23917293d7619a8ed0939b05b44e64e05899a38126ebc5c91bad385625f8e149eb335345f54f5788fa36a27a9c69d17b53d3629883391cd93d261388f488f3f00d43cf4f4984f22f0a7a1c059031e0232779c13b1de53cee1348aee9e73099406a4f3189da00d43d0c13b0cca0bdc3d04e8f8586332a6c6c16d1b1939f603080f48df31be42b48de09c2f078c0f081731add37267478d4093eb287c50e832513e92de651384f38d6a28aa053c1df014d0e1e33b84f282b30e141c3404d82b2013256dc0e1022919ee6f5858a80ab352c02a45118a223e0a09ecb790ace157426a862515b6071c09e8dc9018619ec0a84c758a5611025bcc5670aba13541f680c909192dd623e8e7c96e7175c70b4b6f836e1abc1e2838e95672acc60782350f452ace0fa82410f45) (q (ReplayFast.packedGroup 6 0x13a427385610ac6003c1c882e5071e0cc45048a0d079e26b417d8896801f13a400089df09c6112427384e905ce282c0078a0f06ea26b41798894801f139c27482e71416282400089df00ee003c03c8a0d066a27cc04a803d008e25644d6822d05e621ba04ac0011c62277a03cca0b0002277c1a482ed02c605aa007ca0b0002277c021800f12b202545068e270002277c0218078812b00044ef820f142e010c1918a091c4e0cd450a89f3048e16cc33f80530bc61c4c6dc407789ce13a41738a0b0002277c271807705da0bd40b08a0c80ef139c27482e7141601dc4bd800f12b200044ef80431412389c50a8247012901d627185250a3a1114223847d1be1003e00089df041e010c7178075001e283403cc00113be3cdc03c400f942e00044ef84e3155a003c67d8a1b135a284435a81bf89da24aa03bc00113be02cc03b816b92b200f4718407789ce13a41738a0b00ee27cc03a8a0904ee02cc43f886f1aa6091c0048ed91429058e035800113be14a428e8a0d011e26b40d281851059023e27184e9089101de27384e905ce282c00089df09c6023c1928a0d00ee0bd40b0ce85143501de504822d00ee025650a806b0002277c292851d19f62844222841d11f101de00089df09c6173403b83831eaa284447d81fd1435023e504822d00ea23d203bc00119f6277a03ac00113be0bcc17a89ad16e6286a012c00113be011c50d8207041628342e68074801f00f427184e9062606540b04001800201dc4d64001938e00945068001032e003c4ca816303ea28241468039024a0a8478089f2801f00cc0078a150002058c0128a0d03ea05ac4e38197141208ec0fd870f0e7a0a3401c8a8f011e07bc208809513e505ae08c828c823b00fc28c40958b7208a43f3400f80ee003c4d64077800200ec61f400f80ee00040128a0d001e284c21d87310129003e03b800f0002138c74e8a1102c607d42738a09051a04744ca8109102e13b43428a1a823b000401c8077004a28343988f4080ef01dc0fa828d02c501de3fc8000801f00042e3800f0ff2058c0fa8290801f172450d85c7142e00042718e9d1422171401b8025141a058c132800f087602546178195135a0c1c276870d0e9e15541f3897b08b63962007c5c70b3a00040b181f5001e265454782908057104404a400f8002138c74e8a110b8e17242ab855f0916285c5098461001e286c0128a0d02c60994081897b138e065c0df8095135a10441f2400f9436285c35a8826800328244ac802b004a283411c81fb0e1e1cf42518a130002286415189f3054e283c7768a150b72303a000c9590946284c088802b047207ec383871d0e1e1cf4386875f0dae058c1328025141a252c26e800f142a16e420f84a10bfe0b141b38077000214ec2f185e10bbe26540b589f30eca37dc3d286f30ee20ccc3518e6f1f0633343d08a0a801f25642518a13022200ac11c81fb0e1a1b5c27185e7023a07e40f7800f13e6014c03b841108363aec508411d92b2128c509802b047207ec38686d70e9e058c0fa84e30a4a147450b829115a628442e58045023a0ff43f481830196078c4e344a392b2128c3ad8a150ca62564251875b142a131c50c44a392b208e40b181f509460a4432786591429128e4ac8239005607ec38686d706ce26542518a150ca6285450c82a30989128e11c802b03f61c3436b8367132a1c3c39e85b91d72286425187e713e5193e0b1826503ea25ec148864f1d4628623adc16303ea19fc6088290898f0a8c4f985ed055234844ca44c59dd227ca250c111047200ac2dc841f06ce17fc26280770002131c2ee85e10bbe1504226816b0a361d6c2504c1189c6104420e8a1108f60fda607c5dd1d7907ee0b1826503f607dc2e185b905d6286c1c18a149503179c0fc467f89c619fa473c4ed08d2246a40ec3351d8d0e0e27384e307051f9e2f185fe8e63065c4e3416382c628220fec4ed1359058e0b18a15047609cc436416382c627cc32882a31431058e1398025141a21b411c89591daa0cd450783cd110900960fa802513e607bc50483cf04e6058c2f68ee9132a0aa450c81f9051e22120fcc4e709ca171c71141ad81fa0404082810912f62564509803900b63b6a0b1ca09046e09cc0fa8163051e21b20b1c1ad02c6271a0d6c4e3006e00bc50883ff12f5058e01289f30e62256402d8a09046e0be41398a150b7207e438686e103de139427184e902c600fc0fe84310a320ffc0118a1308b625ec04c810f0171058e3988959141228540fa8a1102c625ec1468ef082c700944f981ef151e00e40928c0f135a06b42088419142612040b141ad941208dc17c82730b7207e4386874f004a27cc0f784e709ca06b43cf8a19143617c47124731942a282411b827303ea138c4368731051a10741ff8a108cff104420e841f142219fc509473180560be411b81f70e1a1b5c01289f31cd20d9c50c8eab13290d9e028810500ed07f601f84e303f9058e2af8525095e136a08ec4e3008a3aec7ab8411142604440004079943601d634e8a14808301040b1402585f2089427180250e1a1b5c03c85c50b7e170c2dc8a11142e286c50a83ff1d3a25ec4ac802f00a6239c03b80750822061420b89ac80f30894012870d0dae01e450880370fce25ec1b38325141607cc62a8a8f12b2014c08e80a1182207d450482730e62) (ReplayFast.packedGroup 6 0x13c27384e502c2080c69441618c3607c427384e51baa3a344cc837f05420c744fc85d702c1013e13b804e842f139c27285e70b9a16c2027c2f30692003c000861b03e2139c272804f0be216c410185d71da2355c746404f85e6003c000861b03e2139c272804f0b62080c2e6844910d9013e179800f000207c417584e509d2179c224837d06e6013c4d583e7079e00b439c87370dc21c7c3b6899301523754100802300ae0b140858956809f0df42f384490bb60bcc4368449001e00040f882eb09ca13a410082530046013c10b80570a3a0d2429481a50a4e20a414f8c0d06fe0d0c4388325136206144ae421786e60f9c39a87390e221b8414f821707ee0c8c1bf84a086fb179c00780011d660df41e782a10556267a251c2a1131d128643883250542265a1bec4491356264c1e7802d0eda1b6c1be4495853e0a844cd44498456091450043f7936a3b744cd43e7879e0e92179c349001e00040f8861b064207a417980b3052a0a442f8823f07bf0f3c43a43c9937a11a44db42f38692003c000861b03e20c641908e8d05a212540f4827705e507a627384e51c59003e0f48655001d0bce11f886c8557091443a426b925207fc2e18a62805f00bc01689a8807f138c292851d007d003e0f4800f0c9a09aa01fc51907ee00fc223426b937202cc2ab826b049e157c14983671379003e13580b30aae093c17982930abe124444482ab05d6138c1e483df06160c446f883e514b229740078a4e87cb118c5c343df805a09ac04e84e307be043c2318465016a27bc5298a5f0dba3a74384896d047207da1efc4e314b2296c4f5828108d2042c5278e9d12cd0f26175826b0166155c12782f30526157c248888905560f241ef83e5061a22441f38a5b0d6a29721f3c02d04d602740878465016a27bc36e870912510f965218465147d0f7e135824510d90f262fc888909c62234292851d06160c446f8843f0532221c34e83df14ad0bce32681e8855707a4179826b049e0aac3268a310166157c2ab8a3505260d9e2488ee2855719540f44299948e13b451e41e983d20a7415541e985e607a414c836706e60f221b3c24f0ac615841b3839105a20a7414d8ecd13450f2627384e9053a28dc7968a4c85e70de42b18561049e0b1c1c882f306cf09ac04e82eb10e60aec15c80b5060f3b3c1d242f3853a26fc179829713550bce755802485570a5c502429189ce13947124207839e077a0fcc22f13d905862f885b0804b0a6c4c7400f804a0f7405985cd0002157c271855704d6058424981f912da11a4007820b1236011c276895083f302cc000826b052602cc2ab83dd0abe124c271820b10da011c12189b311ce290a0d6ca45055627e20b0c1ed150200040b58025000207b45408161035a0c3c0f4c29d137d06b601281ed1502000413581ad0b820f4c04e85630ac20e442e681ed09ce13942938529053a28dc1bc866503d2181c2d885ed0686281419288fe83d30a740f4825105361c6c14b89a30f0228142ed8d20835b07b45408243053a25ba0b0c67109da14742948145034a138c18e829910f220ec0b0816b853a29120b0c4e304863034115835312ae0cec457407783060582012c6571dce003e05982928003282400089df001e01dc0b583170626286c50683cf004a0a2c50b86b50359009600089df001e05ac18b802482d701dc0078a090002277c2b1856109c626b40b581f9079e0e841cb8a0d06160c541c88a1b0d6a285c14583ff123213b450841f982d600044ef8077001e282427384e31552285c13c86b5110a286c101868482d701dc504816b142e09e40fc8a0d079e06b444241fd8ca217b476141ad941200044ef81ed09ca13a448882450456090c50a89f312b2016c5478f1f132a06b441241f9941226b400089df00ee010c00784e306160c545058a1b03f2271c5758197024a28440468e9d00b628544f9822f10f907e64d6816b142e282413c800f0002277c1858a0b062a286c448807712b207e450a800113be010c50484e315d628446f88f570196284c088881a83f70f341ba893c83f32564504800113be17e4123867f00ea244a0b5c07700022aa44ef40958d8e1da203bca0912f609dc007800113be01dc0048201007a21b44428959048e08b41e783cd142a27cc5068a0f066a3b6203bc4e309d201dc0ae809482c708ac192890082c3047c7a0409580ee282400089df03da158c2af84e509d226b404a8a0d079e20cc0c2887512b2271c11589f300b6008c046811f016102564d685630aae003c00089df0ac2157c271830b062a282c1c88a1b00f228446f88d0b012a10c4248863b19f10256271800113be26b42b1897b001e0c2c505856107220c5450d8079142237c422d8d0b0cca04ec0f5802d141209dc1758959021602fc36e86d90e460b3c73c83750646283c04a83c9138d0256504897b12b2042c4ca8051013619843df84d5025d01e62768aeb117a0e5c4644077941225ec13b800f05d600044ef85630ac214a428e818300ee26b4016807906160c541b48a0b0722286c09d81470cca1bac37781390dbe0b3c3b68375132a283c39883c9034101e64bd8a0904ee003c00089df03da139c2728a0d079e2214149820310ea09141158a1513e617b436a407796f600044ef800f14120c4c50683cf12b2090c43a400f8002277c27184e90892))) (q (q (ReplayFast.packedGroup 6 0x21220f3ca670d3a290a03bc0b300ee0a040f383e503d2197452741e981660a041f28469042d079e059855700ee157c140849300a221da03bc051001e0004143827710d90146027800f00021494293805103ce07fc0f380770cae07e20f3c27700ee08b411180b30abe138c2ab81e703f225544f78e9d092627a423482951111079e03b822b009e079c1518a4483cf09dc03b822f03ce013c185831503d229845198a630bca19940fd41e98166155c2af82810926138c0f489bd14ce294c27688db07ca085e32e8a5a83d307a41518a6883d3079c35a85bb0fe6237c2348a55145e179430486650f1d01de13b81e900a202cc2af84e30aae085c03b8df11a160a042488a010862091c4ab407780a2085c50181e9135600b40278a0501660bac2af855713fa124c2de846903ba1e443ca8cfd0dda1b8419f8a0706221db405f888913ee264c0858201028e255c03b89c4842f07a4028804f001e0004292852703ff085c32b85f683d301444d5802d009e281417584e313ba09d411d82391402255c74e89fd0b8a07fc38786d303ba280c0f484630cb227fa0f4c2eb13ba26ac01685c503fe1c343a784e307c60cfc2088dd7140d077630484690c5502e61548990812b07c427384e503b9014602880b905d609dc0f485ed04d63b1c191829113da09144f28333066a278c04a89e685230c8c11b823b14820ccc19a8a33149602561ba83cd012909ae135823b047225aa135c955048e27b20f4c051009e003c0008ec9043609ac0f483350f120c62135c26b054e27c2135c239054e25ba0f4c9e704722582028c00f000207a405c804f00a207c46fc826b12de3484154894e84d71394274803d1d6d026e52f80798d6a298a028c21703e2139c272810b0486091c02880790b6217341358a6280a309dc01680b306220c545168a4103d604ec77482811332014451e407984ee00b40598079148e298c1858ee9050228e44d28a5703d604ec028c09b00a21db41e986c880f3155c08580b30abe138c1358ee90502124c03c8a3d14860a6435a8469128901e6271830b00f228d451786b51dbd01e613b802d09c607ac09d829109da223412a8078852309dc529899d0d6a026c028876d0fe61b22140c55f09c6155c6f88d0b085e1242135c4e31482297c18586b514662bac40d8a510cbe135c6f8421783e2139c27286150ba616c20f4c0b9009e003c00084e30bb617b40f48243048e2904530830b062a28cc53181eb0cca09dc0fd828719f222342768a5083f7298c52f86090d6a16ec31487f30efd07a62f680b9009e003c00081e912de25ac122895f04ee0c2c18a895d12e207ac33281fb050e25b435a87f30f2d07ee2718cf9111a13b44b141e98b2a013c007800103e21394274803d00b6082c0118287015207a453282a9134107a600780010b2a00f410584e509d207c402d802304a61e1c05485ed03d2267c122899906160c5419a8997134a266c35a81fa83d317b402781e9055229820f4c00f0002165401e820b09ca13a40f8805b0046094c3c3809904ca02e4027824503d20aa452241e986460bac1858315020202d436e8723055228dc76b8a688173013c007800103e20bac27284e9137e02e410b85ed1376091c4a8803d00b6008c05481e8842f013c4df8ec912a2091c4dd8ee903d30aa44c740b983e2139c27284e3005e26a413a823b047226ec4a88ee90bda3a744c789b7013604042e281ff0e1a1b8405c83c903bb18546c7404f801e000402781e903b907e611181f883d33754059829e83bb013c13b81e903ba085c4c88993047217c4764894e842f013c017800f000202cc175809b02021db436e8709042e0a540b089dd0502280a10bc1f11502085c14885f113ba08ec500421785d60c7c190826b13ba0ccc76841dd83d209dc027802f001e000430d81f101660bac27384e5042e1db436e86df0e121cdc75489dd0be205840ee85b1052a0dcc2e783a5063e0f343c489e6842f186c0f882eb09ce13944c8899303ee17c40b081dd0e1616c414a83730e6e173c1d2831f079a1e244cd41e984ee013c00780010c3607c405982a1042e2a040f4829513420bfc4d24217809e085c150899f01663bc414fc64d0529085e150899083bb17c46fc838a82c317c4700404f853e013c18a800f000207c430d821702c207744dd89c1045e128c6ea82871d5a26f20eec277062a0c2c0f8861b042e138c0ee82c505e6223415084ed19f22672179c28705e608bc150899e85e721f415086b513410b1615089a483bb07c430d821701660bac2af85571baa3acc143837303ba299c531822f0caa124452e846510ed07760ee8a33146a08bc75641dd805a09dc059855f09c6155c09d82f70e4a04e43688733028e2c341d4818309da1ad44ec8a53039e37c46858f6f03b9058613b804f053e3d740078001062a0c2c1758a07135627dc0b08dd51d660a1c1b98a0305ee1ad447b416184ee05841b9802d140e27dc4c982f70eda1b843924161805a09dc17581611d1a0e2c5038993050e02640808a030d6a21f415c83aa853f013c185800f00020bac2b18561071a3acc0b08277092a27ec4d589f713260f340168375060e1db20b0c61b03e2139c27285f10b62080c746404f809e058451d800f000209dc1e6888503e2186c27384e5040616c42f8829f13f10586007800103e2) (ReplayFast.packedGroup 6 0x99406748898ab623f2443c55b1bc521262ae8dfc907711dc49148278a4231d2412c87d042622ca402c199031614c2337c30b0cdd1fe6009800b01251fde3fb82bd057220123fbc8750576203a3f9c791119902fe6e281d8817700f478040038176000c05f47e9821609ea215c05b0072049c21547e788220fea078c0fd01e11f3e0c281468f93065c0f1430780c20c1a3dfc3390a6110ae7a18091085610e47a647bb8062043c2318e1b017d09ee018827b08d20cfc67f80be816f106423185b7016d1ed646c80e310c51e8601c8f408f3b038446347978f2e22d41dd88a68f2f0ec41da88a48f2b187458347918cee23223c7c93b0cee24f23c6c13f1d0d1c8e1fa8722856b032c15a476999c61da22edc69102da176a3c5c69106a21a923c3c14d05a636d23c2c63b1a75035606a857b1b111e0632a812e8eff1a746ac807d02fa192c183476d8d220d4467447699c8e0e3a263c4c10f191036263840c8e43030c39047659eea16ca3afc52916b50cfe234833e8eb704643ce41ff8b9207fa335c3110cd51d3e0308b9287eb15141fa473d8c8e190c32580110b611ce62a08db28e6f15043dd473582ca3ca22d7c5410b5d1cc613d87ce8e4f01ac55944238972108a20ace211ca20414741403f82ee00fa0a7c14f08291c8e269871f11d91c8626b8d04804314dc010471f88a618941f484d3029e397a1a0c44d0e3d07960f283408523135c148471f8966372a1fac15507e91c7667187b48e2712d43898e568e370ae464047139bde162a254c4a900211c461f785088e1f1bcc1a2470d8ac60762385c213189d1c2637983428e0f18d4247849107d6376a379c5310ddb17cc78d41d782ee0da41e386d503b6075a36fc64b19b11b7601b80508c6b18f431a46db876a0ae466545e3878e05fc2f18d708daf335417246d58d320f1c78546c79a7e0f142978d6e8bbb2ebc5ed8235151100860718cc5004109762b181d0842b17743b84055857a15041b183b502da1a4402a83d104ba33a439f87410e561d9c6a5832f12822fac4e682150b6a1b1c17b46c98c9613440758dac8d8f391439346a38c76197a034c0e700d11a761e2857c8d2b0df416385da8bbb1cac2ee46858d2a0d0233fc5650ace0e322aac64b0aa9199e2ad85650919198607585488c9f076c68d46378c6218da303c0cd1c1517fe6648f628bcb0ed4109834d1d1e1cfc3a1872b1a6a35fc2c4406380c603ea2f1c2d10d5e3bfa2f0c0c31b2d177e23e82948bbb0cac163837c8bb70ed419545cf8faa1fc41cb87da8b8707b40f884c5051e1f2a2dfc8970b6716b44514575897a3a62232c4651649155607584d1095635442b38da68a6b1a4471a432784260c9a270cc1704da138228cc19d1c21014e02985e30f1514561368aae8a03147c29085f689cb2c6c1378c6689c3305c1348c2289bb13741368273178513765cc8269172d131e1ec83db094e0042262c4c5098e09a413c8c1a898f309c1388c14898b09cc13f892089070b5c24144a39c96082a250cb0f04d209e413b8b16892b006c00680d689273d245e6415b80360034067403b832200ec0ad43f7822204145b141d78df23aac0eb43e78c821be21f2c5f31d910dde7cd8e9706ee2f1211ec3e5047a090c61243e5990608e461943d3860a15d21e4c63b1d12032c26b86cb0526342c30f8b2084bb0af41da8f228377097c715825d037615aa1d5c68f0a2a370a1bec3c516e90d9e1888f36867f16f401883e2860f02a407a42ff85fe04240888a7685ff2a240838b3a85e72f64548810b15e90b6e16d884110890b6e4208500859b0b6c33742c58af636c214fcc01053a0aa45e48b0716810a66706800909c10a4631d8275819612420fbc1f7060509ae29c8679170215d210bce431b3507de0c982f0817307dc05c86af116a0e6444b41fb81c223920fbc0b9119907963908346817302e40f288a283d70a7449241e58d5e16b405cc39f0d5e3dda04dc0290f4101de1f28b8914b501462df8cf70c55013e2df8ea503c900fe1b481a4805f073c09181e0801f01dc027800f000207c427384e50a4a149c0f5861503f600bc01f8789042e17dc7c68320807f139c2718f33063d00be0f582eb00a201dc017809b007e07dc38686e1009e003c00084e301720fdc5268f090ac615841518ceb13f60e340308333043102e60f582eb00a201dc017809b007e07dc3858737009e003c00082a5054e268c1e680b8842f139c274837f06620ba20ffc4e709c61a120fdc65703d7014403b809b01660a5443640b9874a02561b98cea807f01dc04a8051016602e414a865b0c7627ac01f887708c627a20eec59f1a4102e604d805110d9025603b809b012a27bc059855f0aae0a5432e836713d5025603b804f13e2003c00080950bda0a8c4ee409b84ea01dc0078001179e099402789f11b4a02e203bc27700a2003c000886d050e080c03b84e310f2139c342887d0cee299a03bc00f00020144436828700ee013c17584e301360d24185831503f63ab45348a63147217742d9813b10f21f2443e865f096207743338f7f10f507760f586090f021e143c8872703ba0b34348853483f726fc4dd89b1138207ac33286b50fee1e5a04dc05110da080c0078001050e01dc27184e70d0a21e443e86770136291c1e782aa83f30a8c51b41e783ce297a0f4c36306a2)) (q (ReplayFast.packedGroup 6 0x268e1328d0e8aef15dc0f4499b84ca38aa365c6cb03d11fee13287fa8f0709943c147ef8fde07a24ccc2651dcd26561328efa932709946ea499184ca33c24c7c26518711dbe132876e80df0994037470584ca1c124b4c265155525661328cf892a30994672428b851607a2100c20103d10a1614281e8819b03340f44287850e07a212ac25503d1250e1328cd284af095c0f440c5818a07a2105c2650415096e132825a8c6718cc0f4463b8c7607a231fc2650c7d035e13280d684c309941304295852a07a231ec63d03d118e631c81e8840b08140f44203840607a2146c28d03d1030606081e8818f031c0f4425384a607a2065c0cb03d123fe1da8fa2912330b4011450986260c54284488f84f22cc2445caf104f22be2442c88504ee09a4537488594e209bc55748838192074a3d1c61b0b61004600887a28e0f0044383435b80220d6a170c01105c122060088f0281db0044076487f802225621f9c01107e51c5e0088716817f004405f472380221c8a38ec0110e3918d600886348bc300442f0474780221d1a31bc0110c6d21b60088f8e827b004409e48578022371239ac0110e691d8e0088762876f00441db482b80222fb23fac0111a0d1fbe0088f1e830300440c046c580221b120e9c01103a5075600881d482a300440a847df8022357a3eec0111a851f5e0088ce28fa7004467045b1802216c2011c01100451f361348a9a8f8b32143e28c9a8f8f326c1418b1e8f8b08cc62647c1988a09e461543a38a5a148c6d7439d87460e74466474b94461d2c4d7451198d609dc58a43db8fb60f6c3e644718d3207bc0f983c702fe0d1a1edc39f0fe10f660f881ed08e22bf40f4428f851e13140f443578e7e1d0c07c8d350a22071204dc55b1cc9015600881f11c7d00660b68357013500463fa80110fbe0e5c3eb401187b200440f083db0fbd00460088f6b0fde01543ef80190bfe1f4a1edc0070f8d01561ec81e30f8a0dcc3e08d1b0fbe01543e943d987b200441ed87dc8f97106456744a189420a4e14981e88f730ee442c45ff8a7217fc48e45e598ba2b4411a8cbe83d307a444285e50772215a2f2c88503d21ee41da888083d3223c448886d110622142f281e910ae06ac053839f110235ec43f41e98bca1f2c7928cf3105607a44458d79123921b6436888491171f2c679837d11020b1c0b68f848f7322143e588fe8bcb1ee42f281e0900f0d446d047b9910a1ee4448864b000e215c03e8de48f73222c403888f0f72215c2a583b911091ee6447888b100e03843e588850f720d4444088ff99e6220c436c39711211ee640389430f9612ec3dc83d1076a0ec44408cf31105179647f8885112217941cb86b3110517964478807112215cc44288810bca21b247fc87f110a0e7c44847b98e7e1d0c3ac8d351d61079634c81770a8a138c0f247a383e2391a3b4c76902020424593476996d6043c57247278e4e1e8c4b48aa08927344c13484928e131c24139827f17b91c265cc8279174d1ac65e982471519198e57f866309891a8e26b86a286b71ac464c86b51f1e325a1a5c34b06b621c217cc4e902f60b4c38442ed971a0be417d82ed1709037606e80e110c9169e2d387b88cff19fc47f838885c3338c3628023071a0b843b4435386a625424bdc6d51ece3aac6b849618d220d544b044af84662eba227c44f095d093615d824c92bf002c10080c71c792406480895f1506091c5d2450b8626142a4b7cb7d045e2e0a2efc47b0bbd259e10d82190b42005600a82e4803f007c4b3496b845e2a124b3c0130016006c4ac496184260cb24afc901047608e4549418787a605b40c38d471ad925660b28f2691ff122c144848c8f73165c2cf88fe8ef33e54361477786421ee4147471f8eee162a1e0c3c102c9119e0b983c106d20b44342846681ab3e2c06a43f3836e05cc0ed8d230c9e3a543bc8dcf0046102c1b540d58a8e134c2bd83e90a061c7c24683f31f3a03524aac6990de61b52034cf0f011633746d1854702e6076c6918153029a0da412e806891e707cc6c84069804623cc034495187761c2a48cc91917a50f5e1eb8d3884bb3b3412e8f4e8eff1dfc5b7494f86de0c72359c3c10d651a1616a86849297165c10186391e1923fe6a18dbb0c36183c14748fb80fa23fc5b7471f87b61c7a254c4a91cd51e861ab88fa823304643d0471f87ea1c7a029c23500a51c4e2b88712864f0d54193409b9cde3734666809a928b18ec06584d71091250606384d91f2124a62768bd68e2f07c471f8ce0849b0d544a385fd00e21eb438b824c92471b0432f49219612001a48dc8cb000e21a239cc4b70e72036c2a78dca814f06f405347cf848a08ac5dd47118a861c423d5c2b910e51b5e6b886d68d372534007895a8b0300a43e74423836222d206fc403097216042a0816901be356c21187ab0d36361248ccf5317c11dae0c1876a922728944ad810d12f924065448bf917b523fe6ea8e6291fb3d9c6b886411b8d23ee3488d6091f32a245eb841d17b523de084810f14d523d60868ae285b71dac16d460588221812476c59511d91efe19b87be91db167c31f44a38c2a0a1c2e984a285c7046472d414182820b8a0d9c179036512a61ec83db0951239e1b982e68c5f14a40d2462d850a3bf212fc26504bd163e316858f0c5d223605282851c81212e02c884a819f) (ReplayFast.packedGroup 6 0x9cc58047b997560f4228ac51504e61ee23e6c3331da50c7e18f82f107a11ee63e68a9c8e83055c7cc46a584923e9217ec32105fa0f422d9c9d904fe270a2d6c30f1ea1164e4e989a709da276a136c26d1385154e2e980470415129630a85d30c7d126e1348b1e81b3266c4d180d904b5116607e80ce889706046ce802287a3008444b401982da0f443b6873f0e821d0c39587671a9634d419586a51f0616d400c435d8a763d643d44357814a097a16ac4590b260a3a0e2c44d096a0ee4071850d038a2ed428b849a80430d7401082d510b100861ae885906ae226422584a5113a228425b80211d32154c5fd8770894b0d7442c88a10356224c7b585b288970d5c44c835d10b202e406d80e3113a3cd432585491aa22284225889b0a5606ac2b885750d86224c45187710786129444a435786ba21641ab80db01c61b7c44e435786ba216445087b911460d5c6ba886e87971004256435d914616b41e5835d11261a4445188a110123c941be882d058e05b43d487710eea1cac3b38d4b065a3664563823510dd202640482bd11420f2c44988a3121f247468f88fe8c9f0f1473143cb878e243c44e80b90d32378432a864d114622841e5880902fe16fc6b8864f1f0d0f2e25d893301c20af464b877119121ad43ac83cb07563dfa491c07b072a1b2a487c0b90c96378247dce3111ed1606749828e85df0bbc2c045e783e2179a479c8f307b50f861f083da852b2bfc14a48f795fa0a322d4ce4914e513162ce81ed0b5218fc26245158a2a2a7247ac001110709a41388a2690a70f3c1ef836586ca20ca420c24307bd0db64ac898f091d0b7616b82dd06d920964d58d0b0d951da603d86ca8e032b2470f8a9e87ef0fdc4f0827913dd0fde139827f144d0d4e50186b5140d01e62b0855f00f21c02081c76916322d7c0818c8085ff015c02a413786a604dc56e810f167504de0848e7a820f0bfc5ec8b43020a2a4207fc0ff026e0fdc08347f990fa0e7c43746dd88c21b72083c10714f117865ec8bdd08c22f5a2c8c591192d03fe07f85e08f870dc4168836e8f471e8c13c827f15391e8e55f82731549164613f8c2289132a14544822315050b2e597827916390b262e9848884a3342409c82c9059600142c882508c0f1b141c843f78c0e0fdc09b475d929a15aa380ca5f0ad518be28e862e8c0f0fdc47b45e78bce1e8a10ac3c511f5059e357883d1066059c6f0882f107e24743be87450db620a20b3c83d107e059c41785e3073e20b20b3c6470c82059c07380db0d5e1f0c1358b6f06fa20b44c982d905ae1c4c13a886d0c0e20da0b3c3c51ae235bc41781670d2220cc41e883f06a224741da82148a1b03e43b887010eba3cf42868dbc8f4f1f7c7b6414182fe0502049c411012517ee11b8abc8b6f10642db87ba820f04240818a7081ff041c07f45e196c6044447a44278666259a120c23d084e090460e44ef8d320d1a0c9c19303bd109e123823c86a72f6457a810116850b560f0800681ff0fdc5b180ff16390ad64a188ca81ef23ac2fd88ca80f7109c26b80f7019604bc15a81db09de25140f6807b0ff202fc1e283c880f703dc31d80cb135633ec250842709ae04bc15a81db0bb213bc1f4808100f617841298ebf05aa37d436086d50f2e0d4c4208c4f16d20a8463f42d583da1cf43a386c105aa0c2c4128353914e20cc43a83531169178621384d701ee26ac1f4807b09de25140f686c1017d13be021803d025d12262e6865e81ef109c07b86c713c903de07b80c30c86097c5b789e481ef109c24480f70f061934363448989ae109c097803d131e1282213c0e50bc2156c2ae84270c7626cc24481cf071e2792244c5e1084e122431d85d309ae26e409a442789ae07b421384ef12b2123c4418995124513be08d80f792b203da213c0e501ce07b44d5804b0046215c2f0857b1a16032c2b6855b0aae33ec4e3806913be12844ee80cb0942214c4d583dd09ae167c30d82551a42197c6f085f9084e1afc41288c90f4e1d843f984ee8f4f1e9c3b98589121e366c458482590821e5c6278ca7194a1ad441245e18bc200344c789cd052226ac065856508a233ec25089dd960e0f1424149cd8bc200344c784d703da2564105848f0b9a046c32f86c103a5263e2e9820b0c75178626b81ed01ce17840728023009600f44d5848f0c9a273422889dd026a073c4c786c293cb1e4c45a839b1199278e1d088ea93bf0c5c6778db4939b07b401185e1139927762b2855b00862736025848c938f0c4c1858db48f270e841ca88c084eb0f1443f41e984ea07a2008c01103d11c1e3c981e88d471c1c0f446638d4607a21adc35b03d109961328662938335540f442e185c207a24afc95f03d126fe72781e88b4f169c0f44881910207a2303c60703d10a4614881e88bbf177c0f447778eee07a200fc01f03d121fe43f81e88d67099435948ed84ca23b24a0c94103d1252e4a581e891f7099447d4945928a07a24dec2651b05058613281609373099477249b784ca3be24dac2651bb90ad615a81e88f0b1e140f446358c6a07a24d9c2651a2112561328494837709940dd475b84ca1d6a1e4c3c903d1056e132815a9363099477e429984ca0a623fec2650ff91fae13287ea80f701ec0f4486d90da07a2104c265041126b61328da493573a240f449a984ca34ba39ac73503d1))))) (q (q (q (ReplayFast.packedGroup 6 0x138c0478001072200d41458a67144e290c51a83cf06f21e3a047c041004a00141878313050e289c5218a35079e023c0b18a02811f149428e8ef51d8e1112036c5250a3a111421f808f00b6322c4e7403583da122c020800506260c5c1878025006a093c14985250a3a3bd432d843e806b00d403680bb08920f7a036c5610ac6093c1c884e3143e291c5208a2d13f20de411789050cee241a01ac24f05262a0401a843b00da05ac50f406d81760a5c0368978817715842b1824f072228744fa8379114901b62b08563049e0e441e7829713ee27f44ff837908c624e201ac1ad006a15842b1824f07220de403683cf13ea2292036c903125e27d4192824312ad00d650e81f913ed009601280050aa6009e013898904f225f2013c2770506289a012c48b0a4a147401288f501a601b40938995088900962a98005800a175c01389b7004e1474292803508821114012897d0506196451340278082001418a8529006a337c012831105d6158c2b080bb037e00041c88a1f135e28744ad8c0b06f2213c421834d004e0bba05dc041000a0c54294803519be009424580bb050e287c5118a2712fa302c23488368177158c0208005062a14a401a8cdf004a0c442b080010722287c50e8c0b06f220c201ac0250082001418a831105d6158c2b08147143e26bc5118a1d006a052c1438001072202ea0a5c0050bae26e20a3c025028e289c47a8283037e25f20a3c0250082001418a831105d6122c208814b000206fc50f89af14462874513897d005a11a419f8877118a1d341af86ef028d052e0208005004a0c5418882eb0ac615841278391143e26bc5118a1d006a02ee1bc88b510e60d7c1a68147004f094437540258082001418a831103da158c2b084e9004a009c000839101762a3c0e888830296083c21d804100020c54188848b05560de45178a35132e28c4516846102120f3c41142ab808215842b1831107220c5424582ab079e28f451f892d1486118441042ab92060aec40f420f83da2a3c107829b133d083e10782758536265a107c5250a4e14a428e837904120a6c3664209879e091448141d184d20a2a05dc5610ac601040028311004e0e44000800f062a25fc4c08379079e22d2013c0250082003c00283150bae06fc4c08973004e26244dc8286804f260c01a841109ce149428e82790b7a009c21f89850bce11844c583e308ea3b2a013c3cf08760aac4c340258082003c00283150ac615842af85290aae337c01281bf130225cc3ae8243079e061442240258ac2158c020800506220e4400083150a52337c007855f0aae00944bf898112e61d741bc8243030a210a012c00104d2001428e8525088211142eb81ed0516083a002c025000a06fc0008a2b008209a4145820303da149428e8027004a00140df8001145607b4547888c804b00140df80250e9602ec55488f48177138c1458593144d009600281bf000201040f685250a3a0094134828b04060a6c4ce8a8f0882149428e8a8f041e1112036c1ed09d2149428e8441087e26640a54025800a06fc000804103da09a41458203017613b40368a8f004906fe2458aa681770014021804103da157c274828b050a080c0368a8f0296374c0df843b0412016c75f80bb00b6138c40b856109ce13a429386c3075a074418e8f130676078413a82e883a3158c2b084e30a52065c18581d10722219c07b854b11c1082629285270caa17dc76141bf8ac2157c27385250a3a10fc1db86510c41052e04087ee80db149428e8027888a083c220400580821044292851d037e111422082090d361fa400286590d1500163f482eb09c6003c01389af14461e7c3a687511192194c37786e3117a2c340a58395000a02d403688788fd326340078a2a8d17138c4c485938d6a23a20dfc0410822164c345874b037e003c4c6468b89c6232434588bd072e23a2345c4e30ac623242e9803d0ac2194c00783cf13020c2c10582870721194e1b984e311920bac4be8a2b135e288c3cf802d0e921d3409c86ef05ee052c50e830b05a2287c1a788ae837f1d2c00781be8b27010424584e30412236c47483831312003c5134383870611a435a8a5687071ad44c6420980820e0c0df820900810e0e4c68209801e1d2a0dfc97309da260a047c5630abe13a404081210162008a020c4e709c601042eb868a8083082401e8f47011e194c104804101161fda020c5250a3a0824717843f008204ac0f14041811e082471781bf0082194c4ba89d913a6164c4ed86b50e6108261c1851d0a4a082422243838a3a149422084450cb20e0a329c4e3135e1d2c5158305113d0e0e28e8525088a0e0c04780410822138c25088410ca61fa43b2891e8fd325c452b898d0fd2299a329c4e70b9a1804008420f8ca6180476140418082010c292851d1c66149428e8e2f087e049c24580d3000207b4547820f1eb621047ad888d07a20c14012484189c626bc51384f30e9621020dfc5570ac6138c4dd8a6314a201e418281be911b0a6c4d2484194560c1449545b384de09a44be448b89a6122a246ca27148621044b6448b8abe14942ab851d09161234220843f13320a2a136c26d111a000413489c884db16cc13688928b6716cc4468f4913b1224e14480008a2309bc28844e584ee1392437c4e504d22c4224dc49b162921664be827312ed20b613e8c229013) (q (ReplayFast.packedGroup 6 0xd4e3578794869b0f1405f434384c61f7c69f433f8822105a19dc30b084d0cc64ca8284864b34346f882ab0a250c6e2cb825e841700f4769859504150c5e0f1880f0efe0c0e003880285a30e4c1e84141828209cc13b8b02853304a4384426d8b7e1d941684261819e0a3a0adc1e10e11033e14a80a5136a0c7c0ad82fd04c23ce44d8899b12a20e14067847f09960a642be81e104da15aa067c295014a097c2cb89b5063e26c41c2896902b60bf413080cf008a26f432f80bb0ff50ba60ef870880ef0c0c03b426186620dfc17485a504c109061208700861f2c2c628846918ad0bbe25a850f1c990bb642b8f10804b00e4050802485cb077c03d81e285a300c446642ab8a42381a0dcc01b133603644a881b90ad50a5e17482e504a60804011429393261e0203cc07910e90a461488acd196e107465d429185222b2c20f8cb88523106c3e5428183e2131213fc2d7004509ee13a859b05060ac213ac5a30b0509be13b8a74849f09e41418a70841f09c4634420998d209bc58e41ff8a22126a0fec1fd04ee09bc5e141fd9e762bc20fcc1f917ba09dc57c41f98506222a0f4c30f09bd014e650827f0f8100a6014805283cf098c1c58e5283b30a5c5e541d1964a118c2328caa837f046c06080c7017d06b60b188748353108c42f40038b7a11a43158d03000505ae1e3816a830b1f7c361416b82fe13ba0b1c213114d05766dd8ca282970e741e840ad815a33b20a3c59104f209cc6204141905a2c72088c4c1097e12ec46188c50992231a084c4e510dd034e176831907a102ee290852b0882345a047c5591f0101e61aa88a680ef0c6c1e8407583b21b5c0a0406d90b209dc13e89e0808f1604020c61b0c1e0a3a01ac80d072e203a018c3991169009602b802280330d8c29c83b5003100160028959006200d418a830b000a012c01284e31be207b42b185610abe155c4c784d313820a445bc828500020e4402086b514ba28e41bc880d0222042403b8a8f1349010651a8a5b06f22034088810912da2a3c4d0403599f60012018c0050096138c6f8898f000a256402584e31be2158c2b0855f09d2155c018847d019600d474e804102ba078c4ea89a712a627244e78111030a090c4004041800a138c01a8e9d12b200c4142800103da00942ec862f16e6123427981fd052e0d4a018c00512b200c2012c02503fe00d60028959000a176427384e31be207b439e87848063138c0204025800a012c01880351c4e0c4c1858959008e01b40128a1c80db138c0028df1006200d44ac804b1c4e0c4c185804701961fda023c00512b202ec000842f09c6012c6f885d903da139c2ab82810d462a042f68047001e25e4151898a808f28744d7897d145218343d94035800a256400285d90062138c6f881ed19f60c2c3a387848063011c03680790a4e00c42ab803509c600146f881ed0abe13a429484310922220402d83450d821e12023c079006a01d4023403180da00c400280d31352023c168878281a70014271863b1be101e6036803109c600146f881ed09ce13a428e8e9d00f216b4173803f01a62a0401a80bb0c6a051c00085ed10a606b2069c03100da01e400282810c5a034a0a3ca1f181620fa069c0050c0217640f686511d8501e600282d119f501b601884e3000a14a46a4830f00da3a7466f803501a6138c00285291d3a337c007807907fe0b6c4c04079800a138c6f8842f00f1034e50f8c0b108e21341a6885080f3155c2af81e905b601e205dc285050e0a02047c4e3000223d41ff85b280db00144ac806c80f3078c4e7406d80da11cc4988355122101b627180051be213a4273803105d23524187837305d60ea439d86d3143e116c271800f13020ffc2c781e6806300c401a8a2d004a011e2718005008337c42af8557138100c601883cf119900c6018803592b20012018c55709c600146f8855f143a2704012c5630ac20a14000839106f22302002c4110ac61584245804105d600141898317061e00940188047006a288c50e84f311be11a44be828500020e441bc893d120e0ea41a682510e6500d6208848b008200141898317061e009401880470c46158c2ab803500da0914121822b00f20d4c2f68ec900ef1ad44b8406d806a00c40208025000a0c3c18b848b0ac61584271806d12120e0c1428001072224344818379147101b6208848b008200141898317061e009401883cf008d00d6208848b008200141898317061e0094018804700da0a14000887d048a090c1e7893f006a28bc519895d08c210ec518406d879e188c49f8911048a090c036898314a2258c21d807680db11842348985130e10ec4a64047943e28f45238a2d0d6a00d40008285130211a449f8915058609ea01ac5630ac2093c1bc8391035224f2018c041004a001418783170626138c2938529006a0d0c0188001050e299c5138a43079e2434122824314be3b144b640318a4e14a4020800506260c3c01a83430646009418b804705d610440f6824f0062023c521828b00da2a040b540319456288c50e8a270b820de4145825112fa1d2401883e308c6196c512408f8ac2158c0208005061e093c1c88313006a0c5c27183cf011e28e405d8a33048a243205dc5270a520d0c2f68d2104e9023e1e784e306f2082449e893b0cee298c32b8a66806b01040128005061e0c5c18985630ac2) (ReplayFast.packedGroup 6 0xd741358671028a253c1e841f3875207cc0f8816506ee1f521f9c7db0753074c4a0821513c90e1619685b5005107460e883a8867b0dcc2c041bb8cbe264c250419383de07b406c400d9eaa00341068df50616370478b894e81b310cc13040a38ba626e2037c61504be26b4005801b081901b603685630aba256419e8295051e11f405181bb0b2e190c32f8f1907d23cfc06c8075036e0e140c9806e867b256403684870c6206ec47b4193863e064c38441bb8ad2158c2ae81ba80db0fcc4ac806d08f60a52036c95907e60fec14a806d06790fee4ac83f311ee2224357878287e7121424383f307f61c844ac8951051d0fee4ac8487008a09921f9c48710760fdc002c4e3000a342a1eac08b004108c61188243189107de0fb835b888600821aac69902fe1dea193c6df02d5071e36d826081ab071c06a4321836e34b20bec23f04c105ae03d837301ee05ac039807b02fa075e1cb88b282fb05ac13080210bfa14f403d8d9b0f5e34d42ba8d77072a05f446f8769103505f60b5839700f505ae130807300422334453816b0ae617f41aa8535098212dc25e880f118e1984462416b80f6054e1b980f680e701ec039802081db1b54185816a80e701cc2fe826080e70dcc07b853704da27941e3817d119a1aa42b983211ce61dcc3ba87b70ea603b44638d9304c235f4039880f03ae20ca076c471078e1b243258e771bc21be41a981e306d21e1c076820102a61dda190c4c1096e203c36488c682fb0f1c1cb817d098212dc40d86c911c905f6757877d0e8a059e1d8830680f7059c03d88ea82cf059c0be83c5004201ec190881b0afa13046bb80db0efa1ba46a08260864305f41e2807b00423c94364883f11ca12dc74c8775165209820dfc3630bb505f603d88c082cf233403dc1bf00f6059c0be88ca849b09840d6824c82fb008434e80db10320af40be8d3f0c96238c372826082fb206415e837d058e1a6445883b511fe05e639f872b064e098203dc167037e232c1e281650d5e01ec297817d02f234fc32683a1073e1fbc43f83d10527080414a407b9e4a20f41e2802100f638247b3868f116205b437b826080f70f146b78cd1023e048c08d88cb0d92238c0b2837d16de0084323864d0ca20a4c14a807b0cd6343446e829109660ed41e6835b116106fe45f81678642059c01081bf101e35943ba876707aa225c33c870310e90f563ba87670bc61a9a0b3c57300420c8479283d51d36059c3b887750ece352c0df8759080612dc2bf83f30c821264346854f01b616bc6b888a687e71d642bf8f670d8e1ce445343d5878a1b240df88c6864322d40dfc02107e606fc1cb857306420f54211803487ab0e5c2e7839f07a20e842b9802112be074c0ed88310dea0982190c39700420fcc0df83210b2a0e7c1e883a10ae60eb41e388a50d220d440dc803512be0f2445c83fb097a15d44a485351efe1dc43ba88bd0bf219c439587671a96386441887a10e6e0844280432180420fcc0df83a1072e15cc19083c7114a10bc1a88035079222e425e83d50a690c8601083f3037e173c1cf83d107420e5c2b9844911763a6c3b8877d0eb21d14190842f006a257c1e481d3129622e40ed87dd068220c46f082a91a622292224c1bf0b9e0e7c1e883a1072e10bc01a895f01d61344254442f8ae6108e0dc88a51cee036c2638260837f0f140b28e090d2e06fa1f9c3a1072e008432086470c960c841e28165037f0e7c1e883a116de0df416c801104060f142f186af090615cc43681bf01b60fcc48e877504c21d9c263894710150fce07387ef052906fe1e281b70d3a398c0df8294864315cc01088bb096e100c74d87710eb237b434688b901c20f2401a4021804222dc461839711ad008601088c283730af4487402191aa06e446b839f126a24840108d7b115106e60dc88a910c223541908f25106a0e1e00c82b904c10c860dc88a911aa204415e88ff0e8634d448e88d683733dac0dc88d6860f35d413041b991aa2184183883506c61ea43b8872b037222a41cb869102da1a5445b41b9872e22dc2f181b8860f23541c388d3084622a42a281730a721f84468891d0bfe09ac3ba867100421d9c0ab8e190f160e5c69e8d0d0bf222dc467832116de0f141f98dab1ade12d426d87c9060e1c9c13044238a8a138c0b986991bbe1b541b481b983720f421c3c8d509d619dc1cb88b7070e17fc0a288a908ce105e1cf83d084c321d443d8261105221f43d487710e560d8c490839710aa21cc1be82c70f8625ec2ed887084c3105c2118d7b04c1108e43d887510fa15cc29c8871126a21541308f250b121df43a287f711fd105e3fc887487c70df43e1897a84c321cc43a839710f9096e5f0892916fd088601c803d052907de2708c19083e145200ac333002a08820dcc8c3073e235a031c57700c5057e30f84a080eb26cc12f85a51cba098412d895107a20a541fb81b90aba0f8c08d80750f1a07dc0af407580a60f44178837f183e01d448f83b90cf906e64cd81b90ad63a1c1c282f087c726cc38443df82ea34aa1e7c171029a069211ac235045a091c62f4235992a08d462443a9995232c42348b24873b2aa42494393849e2afa165c39305060b2a1c9cc9704ee2cba138cb6704e22d7200cc69100310e4647b8481051d0d961b0836487072b0c2d840798d0e01e21afc5651bc1))) (q (ReplayFast.packedGroup 6 0x1ce0318d1b118223341f883b1078e2f52031c073119a018c435816b0a8e23ac0ed8035012e22cc05388e509763abc3b8877d0eb21ba406a864103f60af408a8e57093e044c03588df080202cc26989130ffd0356039806310d623ac0ed8035012e22cc466816b014e239425d8eaf0efa1d147b381671181029e325835f0f31018e46680a7119a01cc04b88b31af60f441ac83c3077206f434c8f6b11ca038c1f88c7f14422d840cd814b00c5025e4758073119a035415e809681ab01cc46687f1027a03f40f0816b11fe1d0c69a8ccd1ba223a406a88de827b23340398097806a076c0d5886a80e701cc0ef801903c501ce03981df03c6025c359814a812f35c407588e501b623ac7b386410e261da446f407383be078c46088cd0fe201cc04b83950eca02ae32383c702fe252c39e87dd0c9a1a146ec8315008d025e26c83b1078e36ec73b86ab0d5a0d4c05c811b023e0edc1ca813d051a0a44331895f012e37c2053c8c111d6099401a81ab014e22cc05588e5072a038c46087f11b3e03e4286877111be333431d83c90e4623a2055c8eb118202ac0d8802101b6367c07c83950ee20f242ba88de836323040d883b30a92237c2b886fb027d09961d986ff0e7e3dcc13040df82d2060c05380350a7e037c1b188c684bf097c14e8cb3196a16dc656425f98de31c42db8c72848309dc13e8c20847b12fc2b88dea835f151c010413d840618e414740cf82ca0b8203dcc6516be0ab4643405384c20904352823d0bf62a8a026c295051e01343d180a5065a26f2026c28f052a0294026804504ca0bd406b404d809a0a3c067828f052a029418d804d13ca115c02985c30fea00641748e190fe60e84475886b035622ca026c06b04e627941fb828f052a02942e1867104be1a0c34082b5027a1c14026855d09ea01ec01087f509b23d3c00c88270882098454c82e90ff614b40d283ad06921a843d287b10e561d140d7885f0d12229a03dc29508360a640a3404d84be0a3c14a80a5027a035c4f283730e82013403d413d84be0ad4340868300d609cc4f283f70b8615ec3a0834f09f60d5c010813d074613542d4871c86af106c26b8146869f0dcc312807b80f60ba215ac28f052a029479c89b50af60ad212fc28f052a029479f825e865b049438442739e2a09e4139432b851e0d5c14a42739e2a09cc61e43178886008453e841f083229ea148c29106b50c4e0368666860712dc25a8021118a01b422142f580da1b2a0ffc41d03fd0b7664e841d19250b4614d829d14fd0b36646841d19290afe2228020856b3e640f18708855f180401042ab89a6008214bc3150a1509765458a871b0e2a5c54a823f8c1602fa09bc131026e00d2096c12d082a00d20f9c39d09b9079e0a68369124e0b4c7a541d789b200820d9c1b31121074e2028020838f1dbc0f38257160d061e036863a827f1cb41304035901e00d40f08302806b04fc01a881a827f203c40c816b062e1a7406d881b123a1df43a28187027e205c33b85ff101635ec20b413f8f7a035409f8812830f203c40a8f6b038e202a09fc91d0ee21d64395837d058e0f14357880f096a113472b8dbd075623f428b880b06a20cb4157832a817f0bd42dd86b5082618a2055c64b1c0a10142af8fa1014d022e0ab803e80d3136442f87db119a247405387730eea05dc04580d50ec21d9c3f988c9122e14cc0a283dd1f4e110c1a483a6805312d4313401982d600a41e28019116a01a401483c501ed01a60148019075a01a405583d080d306b445387db00d220cc3d0872f1a6a247446640ab8732233200cc029078a00640eb88a4803300a41e2841101fa02fc055813f003222fc418853b069e23042ff835d031219c40a282c7129d04fe0ed817319ba368c2a3808b00d21c1c2aa834902ae0c4c12e87ed0fca1f8c1308e3b153212d429a401984c20ae407b8397003220fa055c3c504c20afc4a183950faa01a405540bf80520f143b240ab803220c2014c0290156278c05f813f117e257c168413f805222c405580bf010e13644f180c7025e0ed40e981cb0fda076c41e854106a21a44357837d19460b1c11f81bf07a21cac3d28186817f00a405589e30fda074c0ed883d0a8222c41a881f30d5e2dbc1be81b7003e0b1c05f8ca301ce01541da81bf047e04fc16e872b07a22e443d283d283e700a407b41d38fda074c4a08215056902ae01488ca812f150c27184d90556110c2238a73012e14b43ee87d30d8603940e580ab0e7a008c27e82cc80531b2426c841101fa07cc46388a707e6076c41982db0d2205b44668573123a38dc6a687710eea232439587671a96150c6678d991b9a363433a8029065a0a5c1638d66852f20cc45382db116a1e5c0b686910a72247471b877111921cac56b832b06f623120f9c1f302ca1f541cb87f083e707cc0ed83fb07521abc0f981db036e328c1d08417047f1abc241837d05b22dbc12a83b704c20dbc2d5823f01020a5a1fdc8b3107e0fc400c43a983e6076c16d85390d92136420883a90f2e0e5c1fd88e506f6248c46f437b8afe15c425a844d1e7a29241bd43fb8a720e5c47288b3107e1a440b6832b0e5e34d46668f3d11d22b5c46f43a985b614e407e88a510620ea416388c1031305b4348891d0bfe0d743b887750cea1cac3b38d4b065a1e2c01481888753229441888c10bfe) (q (ReplayFast.packedGroup 6 0x1cc09f81df00d2279409780cb016622e42b88f3d096a1dcc3ab8e7708da19441ee80e480d322d40f188a502fe1f541e38068827f001c0c188bf00e622d4098826105722f6425a89e5042101ce09a80e109762d0a034c08701021f4a01fc05b0121001e45f8831116a01cc01f800710b900fe0398019027e22f466687750ea61d9c01f81af098219dc6a78260807f006445a81e3114a01a42008525007e05ac45d4069878e1a640bb8f950a62378427484e703363aac0f2403f80e612ec45a82bd0ae6038433d80b303c622941e3813f117a33343b887590d3201a44f2849f0c820e7c73b8de1112a071c355803f15b216b4146413f916a078c452806901163de2034c07300d604fc03488b5028a22f4271854502d6006445d891d09761df43748ada828b33343be86e900e622d40358145117612ec56d414580d2025c09f406980d601cc42e80691172374425f877d0dd20b32034c2b5028a01a445e815704d901a6034879a856b04fc34c885d00e6078403582b5117a33343be86e9058a249c0d784c1059b130c45a42c5999a1df43a28895116a0d646ae42b582ee138c2a2857b07ea092c282413f827e2292125c84b0a62024415a40ab878e02ac6dd41e783a60b34256413f83c622d2039c13f028a01cc45a81e3114a09b404588bd06d205dc4f288bf04c20ae41b081e7034e06bc27888b901960cb401a413f80e622d40f188a504da022c45e8369117e067c0ed8ccd10ba1df43a2813e8423032c45c41e7916a22fc0ed8ccd10ba3dec3be41b3873e0062072c1d706b5022e2a2808a80e709b445a8261068601fc042806b0faa22fc0f188a506d203940118073029a0c640fa81b31ad6079c45e8211199a0d842fe87750e2a092a0d9c7d5010a01fc0728023029a078c452836900e60c6418e85d71372370445f82eb04c20d0c0c1812b024a0ae40d984bd117218ec42441b3963a2e2c63e802d08bd03963ea81e3114a03941a180850366047c09581250f56078c4528369117e1e4c00d885d04c2252c1a3834f097a12dc45c88bb091e0b14179434f86c232021a3c7d50c7622e40e288bb0c9a10320d9c2610572078c452836904c20d845e940e582ee01fc04281db0f0e06cc072802283c722fc0f181b90031078e1a38831003222fc0f188bd0ade06ac1a8869110ba39544e881db02e605143d783451a6a3a6c45d834d81d60c9a1a3c01903c622f471b88be868b06bc1a181a083c70c8c45f801904da078c41887a906ba1dc40a2872b0bfe19c44a782c7037d078e45f801904da078c49a885c83c7055c2a281db02e606841a18261123a33244a340fd84820ba2003c1e1000d024607e8090811b03f404640f381fa03ca07ac0fd01e900ae07e802a83c303f40f0413581fa078a01ac135006904c60988034826704cc01a42cd859a00d2043c0870069075e0eb80348103020401a434387aa00d2065c0cb006903260648034865b135c01a432b89a200d2091c123006904a609480348237046c01a4121824200d2095c12b0069049e093803481cf039c01a40e981d200d2075c0eb0069039607280348183030401a40c7818e00d2061c0c300690496092803480ff01fc01a41db83b600d2042c0850069047e08f8034863707c41a1431794fa0d6a037c1f100dd07f60db834c82cb05943d341f383e607f2184c5f9062d0bee252828685eb17347aa409188220242179c41107f90bbe20883f88043111c01042e9887e0082173c44100410b86266802085bf10c401042dd87d20082169c3ed00410b362678020810f021c01042b588520082156c42500410a661f580208523180c0104283885a008213ec43d004109e621b802084e710ec010426f88720082135c4350041020604080208107020c010408981120082132c5430041093e20480208483101c010417b9ace19fa0a1c17b028505ae1aa816a83cb0d141a3836905cd06f62d3858082b721b432f41558d6a00620a7c2611e9e0b6c38540698cee0062018c3d1003200c400c891d0eea1d9c3b987610e520f4433c8573017206f412086991ed63d9c32086510c9a053c0aa814b05f6231c1778d33118a00d4034882482ab245c464414f9ece190c32383c31ed23dac34c817701720f6c2718545029e079416382df0e7a056c0a28155049e0cac43f83df10960362127c1f506120d24387415b829e1514271817704c21c3c381802107de1c44221866b0a32056c39a424180320f4413588a681ff03fc097c12f00690826104827704d22c4a086ca8905e6043457841f7851207da107c8f10832107c55841fb98f231dc20d8ab48397110c01081cb03f60b3455d41fb8832107c55c41cb8886072c01041cd8482202458d41c985ba2b020d8c1c90361072e64a8abd0836323a0d8c1cb039a1f4a0cdc5290e19059e46284bf119504f63e38277111d044e1c9824f04dd035606a82770506324206acb1b04f22cb2053c20f18f501ce16982d71149006603988b3014e21ac00c803511d6035441f811311be2b841304113814e21ac0b588eb01aa20fc29d80731166233400c8035126e239425d858d0efa1d1440340d580c6029c435816b11d601cc00c8035116623346d588c10a720ebc1308e8f05861d0c3b68d350ce2333479588e90a06237a053c8eb00e622cc0d588cc80e7018c4668073000e21aa04bc0a702d5) (ReplayFast.packedGroup 6 0xce4e28195031e2df47248301006639840288461176d01660168059175e08dc5ca4059845608945cc400f805a003c0498059138a272411589ce812700541988e2f007a173413e86050b3e197409b805705fe02a4049840b04c5016600a8331007a38bc00785cd017a016403482ff0cba04da02cc0150126016405a40bd801e00547178331133200f45c7827904e604dc17f806906ca2f4c5fa8bef15e62fc42de87ba80d305340b881a2801f0054717803d0662173417a8069001e02fc05e828304e604dc02b82ff0152271c1b7800d0686102c2b380f31d66129a05ec03d017a063c02c8092817f06741b740bd8b9a02d67248604801f2724007897480d3005432e80151c5e0da401e833103e204dc02b80a9012609f41418068805b005401680b50cba02c205acee9002902c60838132813b0054046c6570e1100b67628015805a000404e8f61002a0004480802d013a3d84046881d000200b404e8f61020a077204ec22f04462e9202dc63902c900560008901011a207408280011202016c0c3801502423b1a00ac00706ea066a000c08d002a027405a8aa90ba600040f987fd137204b2000c28703ba0cd43a780b1000102d605e809d002a023405a80bf050a20740ee40bf816a023405e809d002a00b4250805b007a07b47638335017e008c1298257000e066c75f8375053d02fe02d803d155a07b405f86c51d92050c2ca8f54817f0cd4250800703360dd4601815517fd02d605e809d002a00b404680b5094204b40548ecd1a4203c42cf8d1b160d02d602182851bea09741238c0518122f9c05a8bca817b027401682c103e605840fc80a50cbe010c19680d6813b02340168015013a02fc55680bd020208bc0aa8bbc816b0de411f409d817e2ab405e803d1552174c7a38f5513720bac4b78287013a08bc0ec409d97622bb45d68665027602741bc82cf0e4a04e43708733016a0b0c1d24015805a0234185833b017e2ab401e80bd1e8e005205ecbc1045e302200ac08d061600b400a8427061633ec05e810182aa301205ec22f15da2edc5de86b50e6213ac27681e912dd0056046830b005a010c1068595017a005405fc0bf048e25aa00ac5990b2a005205fcbbb045a2a4a05ec02d011a02f43e6896f060a0f4205ec19512c900b60468bdb017e17745d7822917322ab45f0803d02ee07cc5e181011552174c7a38af11eaa0bac185809d16fe2f44733813b005a0bdc39286e10da202f40a4845b09d6047412d410184522e64556810117c105de5568be1094604060aa8bdc817f02340828bd1017e0cd419b81dd17aa0dd40038cd10202240402d81219d7e3d9a080c4a309ee2f740fc825301e204b4556815517c103c60308eab065203c4195865e817f04145e8808d1d8e08647688ecd120204b40048bdf02022aa427b8df517ba399c5f08609017d0416046833306763b1c4804101843e082c4ac88f9057e06bc1b7408d9bce04840808bdb17a60924544803d011a041455485d31e8e2bc44dc82eb050e3b1c5e1809d007a0c8c48c836716e62f447338b7f04a21b6405a41018242379c0808aa902ee09141218af7152609dc02d828717963afc14e8c0682ef379c0808aa915e609dc1438eeb178d048609087cf17e608bc5d9412197b612bc5e9408d8576379c01e805b011a02440d789c91d8e05dc1f2410582022f6c5e98249151204140fc81f312d2049c32f410582022f6c5e98249151208cc5d7805b1bce3afc32f812715e22f745ef8609065a3a840018bd682030414122822f0d622ecc02d81011d7e197c5fb812105522cfa080cde7020a0914358803d045e2ecc02d89cf011a02440d78101020a09141178bb31d921ac2082cde717e6090c1158a931776016c10e803d0be2197c603810502422d12082c5f10cbe016c4eb808d012209bc080c5f302ee3b1a058c1ef051604b402d803d11f6181c36285650162008c205808d0126075c09840019d9a0714003800106f22ce2000c1c5000e399c0008d87020a090c123823906f22f2c5cb81c7178d00060038ed50dfa001c122823b00020de45e340019daa3b44003810106f22e5c0008aa90856197a080c4a103c62bbc080865b0261078e1bc800683bb0ddc1c48006838f17b42e68f550ebe0dbc3028344838b066c5e28bd1038a0a6c59e41c59d560a745f4419b83360774583419b800e2f440e281c717ce066c1308be5048a20745f141c79d8a07161308bd1151604b411c862d1735066e130837517a209145f183730f2e0dd45e889cb075a0ddc1b98339066e0984379824704762a2c5cd805b0e32067401e84f7160e024c046826f0261061e5fe8b9f04762f520c1c0cb065a077c01a416b83ae26fc09741458556197c0c3835a827f074c1708d4481c32224189863a80e7074c56a40698d32112a003c261000e01a445f86f5117e15cc00c4069916a078c45288bf000e060c03482ab03ae0b8445c8135117603840e2871307ce2172034c019000e22fc03988bb00d2036c45a81e3114a1f540c189210742217409f86410e2622e431d8145091e0b8c328835a828b22fc1ee82dd19b622f209fc699078e071c0bf86f91bc204d405c811f0236252c4df84a10fba18ec32b8241064a0392039c8b503c622940038183012e248442e406980d222ec0e9864b095901a645a81e3114a001c45f853b0306)))) (q (q (ReplayFast.packedGroup 6 0x160028cfa801b232c45385390fb22472002c05d005637c42ec804b0fce009400285f904f2022c1308019001a232c453885f0a72085a006c00d10d222c401ac6891b021b6a006c539123a1dd43be87670e8a1e2c396885a800b00b4012805d005637c42ec804b0fce099400281ed01a2022c7a7826103c216ac14b818d0ab615740eb800d064a02f4295824f0272008c43680c101cd00960158df100ba055c2ec804b0fce099400281ed02e6009418a868109fa00d40d181a501ae076c7458ea1049606d4034865f0c221f7a012c02b1be201740b981570bb2012c3f38265000a141c2ae856d004a076c08185f904f23e4c13381a506920c2c347801906fa001c07b839702ce38d2012c05d02e600ac6f881570bb2012c3f38265000a07b40d081a311de0d141258083138e009402a84a10c661f7a081c005005637c42ec804b0fce099402e8173003209840ab81031d420ab404581a50a623d3c185865b0d7e0df400387970bca0e5c35a816318b5040e02e81db005637c4283855b02e6055c2ec804b0fce09940028103023a14ac3368021032e0c7208ec04b000a04e412581a4820707b4081853104821cf40ad410383da1f7c35e86330cbd04061e2800681570df4003405d84c202bc02e40698c2e17bc2d8405d805637c42ec804b0fce0994002826100ba01a400381d7012202ac08088c5114e232c130809106ca0eec0a782131e9e1b046298c59188e12d415488c701d62d5a080c00701c30e5c00c40ab82fe2552048c1df001d01a6130800f03da077c0db83c51c3a1abc16c873d16de007c12a831a80bb09840158df1052e0dbc2ad800f03be0c840158df1052e156c1b781ed0156077a015c02b05ca00b201acb73062236d2015c1ed005600d4041827906860b7c02e828b110217640258101000a05c412586bd0cbd0176015803506860b7c09b85d90096040400281ed131e1244228845301ae05c43ef824a806b04dc2ec804b05e6141c33881010242055c015806b006a001c00283dd04c200642fe805d01960244070806908a6263c196849081c317f429e806b100a100421087530eaa1dd43d6891d0d420d8446540918a7a1a3c6ff869f03b61e943d687af01f21d5469a8421123a145c4658d1510d1017613085d9009617f429e8101000a0244425805700ba1a3c34f87ad0f5e1d5469a8d7d1aee113c47140ad872e231a015c1370bb2012c080800503da263c070802b05e6048408e83cf1102008c05684a080570384025898f0bb2040401a800503da0aac015865102760084250852d049e032c41d810303620782015c2ab01c2012c4c78137006a176400281ed028a0abc0a48849050a1d8c01582668293001441d815f0ad5038602585d9020207b4070814905e61aec0a282af0fb905260ab8121033e06940b981e082770a1475980fe827337d43374137806a15ec1ee8019000e03dc1cb8cdb1191039e25080a901fd01a62ec804b020201a409b403581ce102c025898f006a04dc0628253094104de2ec804b020207b401181750206035c17981211ad1040e0d08f55034d00d6025898f01ce176408080350d5e00140f081b7107612840818479081d040e190840b026e065c17f8079020504de09681cf01fd04b60b981b71e0e0e3418581a481cf03cc01a40af826a003a01ac0af006a047c0164035825a032c02580af131e1284129832d0d5e07b401a80e70046081c24140e7825a02bc0738182825b032c057804b131e128412a85d9000a07b4080840b00aa1f7c56240af865a02ba090cdf51eaa34f208ec04b0bb204040ba850702ae0c540d240af8196012c098812f131e212417280cb0d5e012c2ec800503da0d0c205807f05e621fc011811d0af602bc1c0411d8c0e19a413f41198a9a2afa070c0cb065a0382087c3c3000d0436052845882170d6c10781fa820f28942f585e90bda201413082311575000e3048002803b007407a40bf897202fa082c1e1005904060d7854505e503ce09a802c81af022406b40f1818e0a4a06bc083004503460f08342817f130447140bd8482008205ac373137d027623d87e680b3196c14a40518a4614b4174404f8742232a01bc8c50966231a019c28f090e23da016c00f04c100ae2e187dd15861f7a00acf67000d003e016800f002a19441eb400f805a0054007802b066200cc32e8a6d151200d40878a908067003c00a802d00560cc40198baf15da042c32e8034806708b40078015005a00ac198865d021a00d2015c4890056089c1168b98805700b47af8bae801f00b400a800f013a0164019851f04fa00dc5d9819d005600b400a865d0cae19445dc8295177a2efc08c80cb166e12b47458497176e118446c4037802a00cc13e851f001e027405a819d005600dc111865d0cae194414a8ba7014a046406580bd095a0b52019c00f013a00cc05a80bf006f00545cc80d10cba195c328829517ba2f7c304803708b63a2c2f04037802a0144027803716fe2f5c0ca8e8b04f200ac06540d185d60c041b8819516fd02fe00a800f0066088c32882a3175102f65d48ba31d1619245d08b350956118424b88d8816b01646c58b9c812702940684033805a0054019865d177100ce00a8657002a003c02c802d17662e544e281f1013a0a541108bbd014a19445df860900660dc41b782eb0302392473086dd176d) (q (ReplayFast.packedGroup 6 0x74019802f035e020c07e802d032e08740be898f06da13dc02783a10222029a00bc14b003201b40088001004a009c01981cb009e0e6c2608105002e03cc0b980f70226040438b4033856e0092013c00100da0094004801308b2123c008898f0139005e01e8039028100460178011002e065c016401784c200640088001004a1944013804d007e005c15d8ef518920e5c0d64017807e195c2e180270ca20984000802500aa016408080170066027c0388290807f00443288027009a0dac32b85c304c2006401282bb007e015402c8101002e00cc186829100e20462026c369078e02e46dd40338002029401980ba807f00641cb803e8023009413082bb004a004400c8261072e17e44658539007e15cc2c387750ece366c45380af004e000464086510df239dc36a81071a4100fe46580250976130403988c6804f04140124011804a04143288011000236fc29580a4802301540008011004e0f844798103067e195c04d4027807e194401380110002009432b804d017e051a026c033132a358a01fc00100d200fc1428112807f1944013863b007e0a3a019c06d000a00cc01fc08d007d009e328801100aa00042cb85cd0b92171c2e5807701360004012805302ba02fc61882608023009c32880550ab6040c2bd8291055e000405086370b620044047806d00be123c4db804d00e9028602a81030522169401fc7df0149009e3288291055e009401380a1029a1f4400c87db03721fb2013c291055e01540818026802300441c1402780aa02942938693026500060128261055601c415d865d000217f455e4001804a000401380c5019a098424085c309960aac32e8071057600bc05984b1001e00fc1718157005a00640cb81170f8a1b9c35b871f02a500be0798024800f00bc003413b86e604ea096c12d000d05861b981bc82bf0dcc0b5405b80b6001a0adc3731e8905661f1800682af07f4003415586e606a2023c373008d05460b280068287050c003414f86e627920a6c3c1000d00460088006819f033c003401f803e001a0a4c3731295051610a8006826f0dcc3cb41338e3a001a098cf6b000d049e363800682430dcc136411d86e63aca089cb6f000d04366b78006821320ac00341039e0a001a07dc3730c3d03de205800681d3347400340e78d8a001a06fcde9000d032e6bd8006819335c400340a59a7e001a050c7d7000d02261b9838a80bf096400340598d5e001a02ac1b7000d01161c78006802f0e34003400f9dee003a000c0250556009c00b863d04c201c42658001052a175c00c82bb0942015408c4001804e005c31e82950002009c00b8203040a18f42ce802509420784136825303f9000600b82610b9a000200bc017005900be6ac864f00be03d200ec08901e5005e01281e1002e0aac32a80190d8e39dc00e4017899600940178027008a005c155863b0caa221c00c84a11b76061412a801d800e0e5c12688a6802f005c00e402780b20284021804b004e196c04382aa8143196c058405980b2196c0138025055601b408680878226035420e865d02790166013805908f6120444281090cb207fc15540598942009400c82b708b20e84050827109961e72013c059007a009415b8019010e009c05284810eb6132c13883a10f39029632d84a0804f01640518025026a1fac265805503c205cc0cc802707ca195413d405987221fac02c4087810e196c0fc4087804a11640528481092500961968087004a01a4036848f1ac6027405180c3825e26b40684087804a021c034c63b00d102a604880fb068604ba048c09104c1023612a8006810f0094036848f010e195c47b80e50c9a1e0c4d683430d8e077c0984087804a01b46b1808706d90096054802501960a444db86570161009601280a90196195c4ca8146804b02a4065808d023600641d080250ca234da046c0a90196030c09989990119030e065806d0032030c06480db13ca052c1d0804f0fb600942b980eb01d2217c011840b05ae20cc0bd816908d60eb469340a9819601b405440d1839609a408540a984c202a415981ca817b06bc1a182e680d301a424740b1809a052a054c125005902760a081cd08322c12049c253000d021e04382d306b501f60f080b080cb17442e5865e80af01f40034045808a196c02b405d87720ed442d4053851e0dfc2c0404980c20362022c1d7000a0124022812900b1011600280450151012600285df000a0124022c04500b1012603280530092001402e80570fce175418f82fd05de138c6d4805d03e212c41ee832b052a02cc55b812701b20ccc3c481d5012615147018db707be008a049c91b01263abc3b98757013a06ac06f882e813b218c432857108d9024e465885f01be20ca032c00500ca011447b406580ba0a3a029c00b0125012603280530092024e02e80050152030414a4065809211e427f82ee80a7012402e8057009202f46d4805d012612c4002832b052a2adc093800500a60d2406c80490fce1674176828f052a02cc16a82ef09f2138c19f801907ba056404e806700ca14c4347853d123639cc7bf87730eae1ad45a3846f0f6902f600285de8153017402bc0050bbe015a049c04900ba0014049847d0fce3b04147409d82a21ee2049c04900ba01a6002829480bb174404e4057852a0a3c022809280ab02a4015c05701e9009646584b7118d) (ReplayFast.packedGroup 6 0x6c0258010801b000400c88c501fe003c0dd84b50bf2231c1308131001900a600080270502002c00481290236010c27b88c50032125401488c70c961032013c02b004e0004015800b0012195c32d864d006a174431f86150c2623dc270811b09560c0c463403583ee030a015c00111da002c0958125023e028c007865711ee19345828615136601bc31f809900ca073405b8ec912160ac4117823b15f5009e00082fb0cb6195c4ac80d08017009c0ed80090a72000c01585710b121df43a2800b00ba0c1a015c001004e076c004800310c606ac455800b8196002a013c0010012000c0ef802b006a009c41b88ab01560b1c0df872f0e5634d437887a51d5e373420f8d98804f00240ef802b000615d43b88759004e0d0449280db0c82049a013c009005615d43b8872b006a077c0018037004e20e40df82c7015500de1a688ac806b000c0ac81de8057000c0ef8159000200240ef853900060b6c0158837115602ac1638189003100ae00482db0056075c25a826106de1c6a017cccf1b9a0b1c1c2402b83be000c0ac8009004e22b41c38838804f0d340ef4025811a18cc250401b8256021c0eb4009801221a400d88b1119600d4130401b8012077c00180cb1196002e0d983d08013076c41e8003119602ac163815911620ed40df872b0e7e0c1a001c14f0006197432886570012006400581db004a0a5400d811b02a6000419e828f0c3a09d401383971189009e2b985f9004e162c3ba86b50ece378416d86a0804f12d4056402580320e5c13085f900320e6400680ed07a1002e00080190006195c2e1865d0ca217e40ef800b0036001407088c51196217c48e80310ee21dcc10080f908ba098471488c9001a036c2a285090d320be4206401b867a0a5422a811b0955002e1cb8001118a232c42f8155118e0ef4071850d0385002600080030cba194432b85ed043a019c004821b1d92002c1e381df00320e641e8814901161b3c30280bc801717b40f78dbb02c217343ee40038006002c09282950c9a006a00ec8c5096a231a00dc0010006002c09288f7003203ec08f812b0956006c2d082611d9219cc1cb88c5118e12d40a9401b8006002c092829511ee056c00d83d9003a21b447383d10076383c178400b804a000c01585a509ce166419e80270236031c3268001067a0a2406c800b07fe16143f382650a5a1bb2005c0e503960b44085400380161684001400b805e00940054003800a00bc0728037007204a432a84a1005e000c09040398002006432f839702a6190432588c5186e231a01bc0010032001407281f50cb60a2c097839702a6348446284bd04c208d4550402f800a07b40958125023e00f401783430102014413080370066197c1648633050e3d1c43686ab0fbe04e41b2807b04be2caa01bc03d03da16542d0801d041900ce36087d3012100be095812103da052400e80010b423b2413085a5007a07b403186ab0fbe0e5c09c8153118a12f42fe8cae804b04ac094865b004a1282015c00b025223dc012c0250241002e070800103262314005886d0cbe011c002813b0396042c250829b02360c5c1848b7708c22dc2005c1930b2a002c39e865e8017002c0904027816a04ba005c0190d52064c0058001118a00642bc86230b2a064c39e88cb123a1dc43b987590f6e1ae43388791004e036447b85f50236161425680e50396042c0f588c6804f001413080e51c32339a00ec00b0256049425088f710da00641cb800100321aa413080050c4623142bc88cb123a1dcc3ba87b70d7219c43c88e1910662ca413280fc8017052439e8001004a047c092812b0292197c436815b05f600640058099004e000407d84ab05d600ac01985b91dde00bc1548e69003a2b9a017cb1d005e2b8a019c033184600bc5a5403380020aa415182a716a22d3456f8b49103a1e242db80d300ee18645a7402b85d609840198c2916aa0a84152802a806708ec2dc8eef164500ae122823b186a304c40e8c3a804f03ec25582eb0056090413080270066327462182a1054a08dc6308cbd103a32d2013c2eb16a6267c5b28027044608dc1358b5916da1efc7a7403385523254017c497015900ae00087e7004e00ac1548001003a330a015c001003a3252013cb5316e22ba42e28eee804b00940178003800200ac013814901e2197c3f3812902460984000865f000607246608cc716660ae40194003806e3c7458f8003191d00de00082a905722dc45748b77006711a4462402b80560982017c0950512196c097402b8bfa009e0eb80e50cbe0014144815e804b022408e80c10caa04ba00ec397006d005e000829508320354008c5d90fcd003e000820902820bec1654001801e005c0008068801f004401380170c76170c00e80c5019a0094017802b017e1b0401980d704c233540074033826a075406e891b16762d0425d83cd118d00be325801c802300743258017005e001431d801d0022036402385f1008211dc24280270b86000406280cd004a02fc3608299019e0424030805500f900be0138011000200940e5835b09820af44654027803a1b040128105002e0314066863b0b86215c000801d004a192c35d802f0112098415d8027191100be00b80c5002200940868055008a00ac07a82850091009e67a8112803b0004008865f0c76005e0088001004a01b400c801706b6))) (q (q (ReplayFast.packedGroup 4 0x4409780db002a231445385710a721a442c487710eea03e439587671a96004c42f81db10660b6c0558d4d02da00bc6cc4015801e004409780050016002400080db118a229c2ba877101f21d641a088c701d6217c009c3bf1ce10046000800300160024258832b03ae048c74c87710eb223144638341186e038c320812710bd00160078003001a00940098005052a18e400840138002000c00588c5001204c400a88c70c82194461b80e48023043c0a8400f801a003c31c8003004a00440ef810102a10046000800b118a0f6400680090006062c03f8191068602140cb826101ce15d43ba87670022050c011809301d223ea008c947114d003e000812b07b200340058003052a128411080050126003c03f8191032e231407380230286074407b834b07a1003e000800f023e01ac0058009000623140ef88330aea03243ba88a71a963732007c00d00061284049811f025601ac005800906860204008800f00022314054883304c215c40648d01114d00460008081068600340018295000a047c00581e71d7e23140ef883304c203240d6876b06de0c3a007c00b0012000400e400d80020a04013800d0256049408f8221001e0a5425089990cbe04f44c8801700260d0c4ac80510065003601380b1004e002c004800300520034000802703ae) (ReplayFast.packedGroup 3 0x6bc00582e103a6192c193813f0c8a073c077855f0aca06147368291004201e40d6819718a5002e0008009114e00144658539118a000c0b38e7f0d221dc43ac872b0f3a231c6de851704c201e40d68961065e0b1c09b80aa80130004462800302ce001446585391cfe1dc43ac83c702fe1a6404b879d118e12741a08dbd0c82100437c8779035e04d2002c105000700b4005800500060024006811b0192077c42f80cb0061003600080090016003400288c50ae21f6c06080c7023604a42bf8003114e055c42f83bf02de14e434885890ee21dd407c81c11cea1544463851b0c960f2a002c001000a003c00580090006)) (q (ReplayFast.packedGroup 2 0x14e47c1877d0dd215cc002800b0202001c0b9810d00b2036c0898009000612fc1d0808d00b60af408a823d00d602cc13084c7035e04b414a4007800a000c09a800b0006015c32580068017002c00c4007828a040402c801f000d002e1cb8009805a00244538003049a00040028003026a05cc00487db02ce) (ReplayFast.packedGroup 1 0x90032105c002800b01560b1c02a80090006037c00088b1100e0ed40bc40018002002c002805501be00640048003000e06e445540078032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23767 : (runProg 6 (evenMask 217) (s23767,get4 s23767 0) p23767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h64 h78 h84 h87 h88 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s23767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4735 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z6382,Z926,Z926⟩,⟨Z1784,(R Z7374 u16 16),Z1784,Z1784⟩,(R u120 Z2660 120)⟩,⟨⟨Z174,(R (R Z5090 u14 14) u78 78),Z174,Z174⟩,⟨Z1114,Z6758,Z1114,Z1114⟩,⟨Z1985,(R Z7646 u88 88),Z1985,Z1985⟩,Z2982⟩,⟨⟨Z356,(R (R Z5353 u84 84) u96 96),Z356,Z356⟩,⟨(R u30 Z1324 30),Z6939,(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2201,Z3464⟩,⟨⟨(R u107 Z558 107),Z6062,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,(R Z7180 u16 16),Z1506,Z1506⟩,(R u45 (R u43 Z2393 43) 45),Z3769⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4851,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z988 u87 87),(R Z6462 u88 88),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1861,(R Z7427 u88 88),Z1861,Z1861⟩,Z2731⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1154 23),Z6787,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2022,(R Z7683 u88 88),Z2022,Z2022⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z386,(R (R Z5615 u96 96) u126 126),Z386,Z386⟩,⟨(R Z1359 u94 94),(R Z6978 u88 88),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u107 Z2229 107),Z3553⟩,⟨⟨Z613,Z6154,Z613,Z613⟩,⟨(R u30 Z1534 30),(R Z7300 u16 16),(R u30 Z1534 30),(R u30 Z1534 30)⟩,(R u113 Z2512 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4940 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,Z6550,Z1005,Z1005⟩,⟨Z1885,Z7475,Z1885,Z1885⟩,Z2787⟩,⟨⟨Z276,(R (R (R Z5146 u14 14) u78 78) u126 126),Z276,Z276⟩,⟨Z1213,(R Z6826 u88 88),Z1213,Z1213⟩,⟨Z2067,Z7824,Z2067,Z2067⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z5777 u96 96) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R Z7060 u16 16),Z1409,Z1409⟩,(R u60 (R u43 Z2252 43) 60),Z3616⟩,⟨⟨(R Z747 u16 16),Z6226,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1610,(R Z7318 u16 16),Z1610,Z1610⟩,(R u49 Z2530 49),(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5064 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1093,Z6678,Z1093,Z1093⟩,⟨Z1955,Z7558,Z1955,Z1955⟩,Z2893⟩,⟨⟨(R u23 Z310 23),(R (R Z5172 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1299,Z6887,Z1299,Z1299⟩,(R u45 (R u43 Z2115 43) 45),Z3378⟩,⟨⟨Z509,Z5998,Z509,Z509⟩,⟨(R u60 Z1431 60),(R Z7110 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2323 109),Z3708⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z6302 u88 88),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1752,(R (R Z7341 u16 16) u88 88),Z1752,Z1752⟩,(R u49 Z2578 49),(R (R Z4154 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4755 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z931 u84 84),(R Z6402 u88 88),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1819 107),(R Z7390 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2682 49)⟩,⟨⟨Z182,(R (R Z5094 u14 14) u78 78),Z182,Z182⟩,⟨Z1131,(R (R Z6767 u16 16) u88 88),Z1131,Z1131⟩,⟨Z1989,(R Z7661 u88 88),Z1989,Z1989⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z363,(R (R Z5374 u84 84) u96 96),Z363,Z363⟩,⟨Z1331,(R Z6947 u88 88),Z1331,Z1331⟩,Z2205,Z3491⟩,⟨⟨(R Z590 u16 16),Z6086,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1513 u94 94),Z7200,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R (R Z2458 u16 16) u64 64),Z3795⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,(R Z6482 u88 88),Z993,Z993⟩,⟨Z1867,(R Z7431 u88 88),Z1867,Z1867⟩,(R Z2756 u56 56)⟩,⟨⟨(R u65 Z232 65),(R (R Z5129 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1158 23),Z6796,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z2044 u111 111),Z7748,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u45 Z3115 45)⟩,⟨⟨Z394,(R Z5638 u112 112),Z394,Z394⟩,⟨Z1382,Z6997,Z1382,Z1382⟩,(R u107 Z2234 107),Z3564⟩,⟨⟨Z617,Z6174,Z617,Z617⟩,⟨(R u30 (R Z1544 u14 14) 30),(R Z7304 u16 16),(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,(R u113 Z2517 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4954,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,Z6605,Z1009,Z1009⟩,⟨Z1889,(R Z7506 u88 88),Z1889,Z1889⟩,(R u120 Z2819 120)⟩,⟨⟨Z286,(R (R (R Z5151 u14 14) u78 78) u96 96),Z286,Z286⟩,⟨Z1275,Z6843,Z1275,Z1275⟩,Z2076,Z3321⟩,⟨⟨(R Z484 u14 14),(R (R Z5855 u112 112) u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1413,Z7068,Z1413,Z1413⟩,(R u45 Z2298 45),Z3632⟩,⟨⟨Z751,(R (R Z6246 u16 16) u88 88),Z751,Z751⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7324 u16 16),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u113 Z2550 113),(R (R (R Z4127 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5068 u14 14) u78 78) u112 112),Z139,Z139⟩,⟨(R u30 Z1097 30),Z6702,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1962,(R Z7572 u88 88),Z1962,Z1962⟩,(R u113 Z2924 113)⟩,⟨⟨Z333,(R (R (R Z5181 u14 14) u78 78) u126 126),Z333,Z333⟩,⟨Z1306,Z6896,Z1306,Z1306⟩,(R u109 (R u107 Z2141 107) 109),Z3399⟩,⟨⟨(R u43 Z519 43),Z6007,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1442,Z7129,Z1442,Z1442⟩,(R u109 Z2327 109),Z3733⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6322,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,(R Z7350 u16 16),Z1768,Z1768⟩,(R u113 Z2603 113),(R (R Z4166 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4759 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z6422,Z936,Z936⟩,⟨Z1837,Z7406,Z1837,Z1837⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z190 u84 84),(R (R (R Z5100 u14 14) u78 78) u126 126),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1144 u88 88),(R Z6773 u16 16),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1993,(R Z7669 u88 88),Z1993,Z1993⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z372,(R (R (R Z5380 u84 84) u96 96) u126 126),Z372,Z372⟩,⟨Z1342,Z6964,Z1342,Z1342⟩,(R u43 Z2214 43),Z3501⟩,⟨⟨Z602,Z6110,Z602,Z602⟩,⟨(R Z1517 u94 94),Z7249,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2499 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4910 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,Z6510,Z997,Z997⟩,⟨Z1876,Z7447,Z1876,Z1876⟩,(R u120 Z2763 120)⟩,⟨⟨Z244,(R (R (R Z5133 u14 14) u78 78) u112 112),Z244,Z244⟩,⟨(R u23 Z1167 23),Z6811,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2049,Z7755,Z2049,Z2049⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z403 u88 88),(R (R Z5670 u96 96) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1387,Z7027,Z1387,Z1387⟩,(R (R u107 Z2241 107) u111 111),Z3585⟩,⟨⟨(R u45 Z634 45),Z6190,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u23 Z1574 23),(R Z7309 u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2521 113),Z3864⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5019 u96 96) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1067,Z6634,Z1067,Z1067⟩,⟨(R u109 Z1924 109),Z7524,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R Z295 u78 78),(R (R Z5158 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1281,Z6861,Z1281,Z1281⟩,(R u120 Z2085 120),Z3326⟩,⟨⟨Z495,Z5962,Z495,Z495⟩,⟨(R u60 Z1420 60),Z7076,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2308 45),Z3641⟩,⟨⟨(R Z772 u111 111),(R Z6262 u16 16),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7332 u16 16) u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2554 113),(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5076 u14 14) u78 78) u84 84),Z160,Z160⟩,⟨(R u30 Z1104 30),(R Z6719 u88 88),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1969,Z7591,Z1969,Z1969⟩,Z2946⟩,⟨⟨(R Z347 u87 87),(R Z5301 u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1312 30),(R (R Z6920 u16 16) u88 88),(R u30 Z1312 30),(R u30 Z1312 30)⟩,Z2177,Z3418⟩,⟨⟨(R u107 Z542 107),Z6022,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z7153,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,(R u45 Z2331 45),Z3758⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6338,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,(R Z7356 u16 16),Z1772,Z1772⟩,(R u113 Z2614 113),(R (R (R Z4182 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z6438,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1849,Z7418,Z1849,Z1849⟩,(R u113 Z2719 113)⟩,⟨⟨Z194,(R (R Z5118 u14 14) u78 78),Z194,Z194⟩,⟨(R u23 Z1150 23),Z6779,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2017,(R Z7676 u88 88),Z2017,Z2017⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z380,Z5458,Z380,Z380⟩,⟨(R Z1354 u94 94),(R Z6972 u88 88),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u43 Z2224 43),Z3517⟩,⟨⟨Z609,Z6130,Z609,Z609⟩,⟨(R u30 Z1526 30),(R (R Z7295 u16 16) u88 88),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u113 Z2508 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4914 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,Z6526,Z1001,Z1001⟩,⟨Z1881,Z7464,Z1881,Z1881⟩,(R u120 Z2773 120)⟩,⟨⟨Z270,(R (R Z5140 u14 14) u78 78),Z270,Z270⟩,⟨(R u23 Z1206 23),(R Z6822 u88 88),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2056,Z7798,Z2056,Z2056⟩,(R Z3179 u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z5709 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1395,(R Z7055 u16 16),Z1395,Z1395⟩,(R u60 (R u43 Z2248 43) 60),Z3603⟩,⟨⟨(R u109 Z663 109),Z6210,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1580 23),(R Z7314 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u49 Z2526 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5060 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1088,Z6654,Z1088,Z1088⟩,⟨Z1939,Z7528,Z1939,Z1939⟩,(R u120 Z2878 120)⟩,⟨⟨(R Z299 u78 78),(R (R Z5165 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1287,Z6871,Z1287,Z1287⟩,(R u120 Z2094 120),Z3372⟩,⟨⟨Z505,Z5978,Z505,Z505⟩,⟨(R u60 Z1426 60),Z7090,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2315 109),Z3680⟩,⟨⟨(R Z776 u111 111),(R Z6278 u16 16),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7337 u16 16) u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2558 113),(R (R (R Z4149 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5082 u14 14) u78 78) u84 84),Z165,Z165⟩,⟨(R u30 Z1110 30),(R Z6736 u88 88),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1980,Z7618,Z1980,Z1980⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z351 u87 87),(R Z5343 u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1318 30),(R Z6928 u16 16),(R u30 Z1318 30),(R u30 Z1318 30)⟩,Z2196,Z3439⟩,⟨⟨(R u107 Z551 107),Z6046,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1471 30),Z7164,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u45 Z2337 45),Z3762⟩,⟨⟨Z905,Z6362,Z905,Z905⟩,⟨Z1779,(R Z7370 u16 16),Z1779,Z1779⟩,Z2628,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4751 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z927,Z6386,Z927,Z927⟩,⟨(R u43 Z1789 43),(R Z7375 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2666 120)⟩,⟨⟨Z176,(R (R Z5091 u14 14) u78 78),Z176,Z176⟩,⟨(R u30 Z1115 30),(R Z6764 u16 16),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1986,(R Z7647 u88 88),Z1986,Z1986⟩,Z2992⟩,⟨⟨Z357,(R (R Z5363 u84 84) u96 96),Z357,Z357⟩,⟨(R u30 Z1325 30),Z6940,(R u30 Z1325 30),(R u30 Z1325 30)⟩,Z2202,Z3465⟩,⟨⟨Z565,Z6074,Z565,Z565⟩,⟨Z1507,(R Z7183 u16 16),Z1507,Z1507⟩,(R u45 (R u43 Z2395 43) 45),Z3773⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4860 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,(R Z6466 u88 88),Z990,Z990⟩,⟨Z1862,(R Z7428 u88 88),Z1862,Z1862⟩,Z2734⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5125 u14 14) u78 78) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1155 23),Z6788,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2032,Z7695,Z2032,Z2032⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z388,(R Z5623 u126 126),Z388,Z388⟩,⟨Z1360,(R Z6979 u88 88),Z1360,Z1360⟩,(R u107 Z2230 107),Z3557⟩,⟨⟨Z614,Z6158,Z614,Z614⟩,⟨(R u30 Z1537 30),(R Z7301 u16 16),(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R u113 Z2513 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4941 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1006,Z6554,Z1006,Z1006⟩,⟨Z1886,Z7480,Z1886,Z1886⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z277,(R (R (R Z5148 u14 14) u78 78) u96 96),Z277,Z277⟩,⟨Z1218,(R Z6827 u88 88),Z1218,Z1218⟩,⟨(R Z2072 u56 56),Z7834,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z455,(R (R Z5809 u112 112) u126 126),Z455,Z455⟩,⟨Z1410,(R Z7062 u16 16),Z1410,Z1410⟩,(R u107 Z2270 107),Z3618⟩,⟨⟨(R Z748 u16 16),(R Z6234 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 Z1611 127),(R (R Z7320 u16 16) u88 88),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u49 Z2531 49),(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5065 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1094 u87 87),Z6682,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1956,Z7561,Z1956,Z1956⟩,(R u49 Z2898 49)⟩,⟨⟨(R u23 Z320 23),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1301,(R Z6889 u88 88),Z1301,Z1301⟩,(R u109 (R u107 Z2129 107) 109),Z3380⟩,⟨⟨(R Z510 u78 78),Z6002,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1432 60),(R Z7112 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2324 109),Z3712⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z6306,(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1754,(R Z7343 u16 16),Z1754,Z1754⟩,(R u49 Z2579 49),(R (R Z4158 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4756 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z932 u84 84),Z6406,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1827 107),(R Z7399 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2688 49)⟩,⟨⟨Z185,(R (R Z5095 u14 14) u78 78),Z185,Z185⟩,⟨Z1140,(R Z6768 u16 16),Z1140,Z1140⟩,⟨Z1990,(R Z7663 u88 88),Z1990,Z1990⟩,(R Z2996 u124 124)⟩,⟨⟨Z365,(R (R Z5375 u84 84) u96 96),Z365,Z365⟩,⟨Z1335,Z6949,Z1335,Z1335⟩,Z2206,Z3493⟩,⟨⟨Z596,Z6090,Z596,Z596⟩,⟨(R Z1514 u94 94),(R Z7232 u88 88),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R (R Z2459 u16 16) u64 64),Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4906 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z994,(R Z6486 u88 88),Z994,Z994⟩,⟨Z1870,(R Z7432 u88 88),Z1870,Z1870⟩,(R Z2757 u56 56)⟩,⟨⟨(R u65 Z233 65),(R (R Z5130 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1161 23),Z6800,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z2046 u111 111),Z7750,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z397,(R Z5641 u126 126),Z397,Z397⟩,⟨Z1383,Z6998,Z1383,Z1383⟩,(R u107 Z2238 107),Z3572⟩,⟨⟨Z618,Z6178,Z618,Z618⟩,⟨(R u30 (R Z1545 u14 14) 30),(R Z7305 u16 16),(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,(R u113 Z2518 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4992 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1013,Z6610,Z1013,Z1013⟩,⟨Z1890,(R Z7507 u88 88),Z1890,Z1890⟩,(R u127 (R u120 Z2821 120) 127)⟩,⟨⟨Z289,(R (R (R (R Z5152 u14 14) u78 78) u96 96) u112 112),Z289,Z289⟩,⟨Z1276,Z6856,Z1276,Z1276⟩,(R u120 Z2078 120),Z3322⟩,⟨⟨(R Z485 u14 14),Z5903,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u60 Z1417 60),(R Z7070 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2299 45),Z3635⟩,⟨⟨Z752,(R Z6250 u16 16),Z752,Z752⟩,⟨(R u30 Z1626 30),(R Z7327 u16 16),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u113 Z2551 113),(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5071 u14 14) u78 78) u126 126),Z141,Z141⟩,⟨Z1098,Z6713,Z1098,Z1098⟩,⟨Z1964,(R Z7573 u88 88),Z1964,Z1964⟩,(R u113 Z2928 113)⟩,⟨⟨Z335,(R (R (R (R Z5185 u14 14) u78 78) u112 112) u126 126),Z335,Z335⟩,⟨Z1307,Z6898,Z1307,Z1307⟩,Z2155,Z3412⟩,⟨⟨(R u43 Z521 43),Z6010,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z7131,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,(R (R u109 Z2328 109) u111 111),Z3735⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6326,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1769,(R Z7351 u16 16),Z1769,Z1769⟩,(R u113 Z2604 113),(R (R Z4168 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4760 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z941 23),Z6426,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1838,Z7408,Z1838,Z1838⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z191 u84 84),(R (R Z5115 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z6774 u16 16),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1994,(R Z7670 u88 88),Z1994,Z1994⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R Z377 u16 16),(R (R Z5388 u84 84) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1347,Z6965,Z1347,Z1347⟩,(R u43 Z2218 43),Z3506⟩,⟨⟨Z603,Z6114,Z603,Z603⟩,⟨(R u30 Z1520 30),Z7255,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u49 Z2505 49),Z3814⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4911 u14 14) u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,Z6514,Z998,Z998⟩,⟨Z1877,Z7448,Z1877,Z1877⟩,(R u120 Z2764 120)⟩,⟨⟨Z247,(R (R (R Z5136 u14 14) u78 78) u126 126),Z247,Z247⟩,⟨(R u23 Z1202 23),Z6812,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2050,Z7756,Z2050,Z2050⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z404 u88 88),(R Z5678 u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1388,Z7028,Z1388,Z1388⟩,(R u43 Z2243 43),Z3598⟩,⟨⟨(R u109 Z657 109),Z6194,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,(R Z7310 u16 16),Z1575,Z1575⟩,(R u49 Z2523 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5042 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1076,Z6638,Z1076,Z1076⟩,⟨(R u109 Z1925 109),Z7525,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2872 120)⟩,⟨⟨Z296,(R (R Z5159 u14 14) u78 78),Z296,Z296⟩,⟨Z1283,Z6863,Z1283,Z1283⟩,(R u120 Z2087 120),Z3328⟩,⟨⟨Z499,(R Z5966 u16 16),Z499,Z499⟩,⟨Z1421,Z7077,Z1421,Z1421⟩,(R u45 Z2310 45),Z3654⟩,⟨⟨(R Z773 u111 111),(R Z6266 u16 16),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7333 u16 16) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2555 113),(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5077 u14 14) u78 78) u84 84),Z161,Z161⟩,⟨(R u30 Z1106 30),Z6725,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1970,Z7592,Z1970,Z1970⟩,(R u60 Z2947 60)⟩,⟨⟨Z348,(R (R Z5317 u84 84) u96 96),Z348,Z348⟩,⟨(R u30 Z1313 30),(R Z6922 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,Z2178,Z3432⟩,⟨⟨(R u107 Z545 107),Z6034,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1466,Z7155,Z1466,Z1466⟩,(R u45 Z2332 45),Z3759⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6350,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,(R Z7357 u16 16),Z1774,Z1774⟩,(R u113 Z2616 113),(R (R (R Z4183 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4766 u14 14) u78 78) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z984 u84 84) u87 87),Z6442,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1850,Z7419,Z1850,Z1850⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z5119 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1151 23),Z6780,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2018,(R Z7678 u88 88),Z2018,Z2018⟩,(R u60 Z3061 60)⟩,⟨⟨Z381,Z5482,Z381,Z381⟩,⟨(R Z1355 u94 94),(R Z6975 u88 88),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u43 Z2225 43),Z3521⟩,⟨⟨Z610,Z6138,Z610,Z610⟩,⟨(R u30 Z1528 30),(R Z7296 u16 16),(R u30 Z1528 30),(R u30 Z1528 30)⟩,(R u113 Z2509 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4915 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,Z6538,Z1002,Z1002⟩,⟨Z1882,Z7465,Z1882,Z1882⟩,(R u120 Z2776 120)⟩,⟨⟨(R Z271 u14 14),(R (R Z5141 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u23 Z1207 23),(R Z6823 u88 88),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2058,Z7803,Z2058,Z2058⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u1 Z414 1),(R Z5711 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R (R Z7056 u16 16) u88 88),Z1397,Z1397⟩,(R u43 Z2249 43),Z3604⟩,⟨⟨(R u109 Z664 109),Z6214,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1583 23),(R Z7315 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u49 Z2527 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5061 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1089 u87 87),Z6658,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1943,Z7542,Z1943,Z1943⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z300,(R (R Z5166 u14 14) u78 78),Z300,Z300⟩,⟨Z1290,Z6872,Z1290,Z1290⟩,(R Z2097 u112 112),Z3373⟩,⟨⟨(R Z506 u78 78),(R Z5982 u88 88),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1428 60),Z7091,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2316 109),Z3683⟩,⟨⟨Z808,(R Z6286 u16 16),Z808,Z808⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7338 u16 16) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2575,(R (R (R Z4150 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨Z166,(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),Z166,Z166⟩,⟨Z1111,Z6741,Z1111,Z1111⟩,⟨Z1981,Z7619,Z1981,Z1981⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z352 u87 87),(R Z5346 u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1319 30),Z6932,(R u30 Z1319 30),(R u30 Z1319 30)⟩,Z2197,Z3460⟩,⟨⟨(R u107 Z554 107),Z6050,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1472 30),Z7167,(R u30 Z1472 30),(R u30 Z1472 30)⟩,(R u109 Z2360 109),Z3763⟩,⟨⟨Z906,Z6370,Z906,Z906⟩,⟨Z1780,(R Z7371 u16 16),Z1780,Z1780⟩,(R u60 Z2636 60),Z4592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,Z6390,Z928,Z928⟩,⟨(R u107 Z1815 107),(R Z7388 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z178,(R (R (R Z5092 u14 14) u78 78) u96 96),Z178,Z178⟩,⟨Z1127,(R Z6765 u16 16),Z1127,Z1127⟩,⟨Z1987,(R Z7648 u88 88),Z1987,Z1987⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z359,(R Z5367 u84 84),Z359,Z359⟩,⟨(R u30 Z1326 30),Z6941,(R u30 Z1326 30),(R u30 Z1326 30)⟩,Z2203,Z3488⟩,⟨⟨Z579,Z6078,Z579,Z579⟩,⟨Z1509,Z7191,Z1509,Z1509⟩,(R Z2456 u64 64),Z3774⟩⟩,⟨⟨⟨Z35,(R (R Z4866 u96 96) u126 126),Z35,Z35⟩,⟨Z991,(R Z6470 u88 88),Z991,Z991⟩,⟨Z1864,(R Z7429 u88 88),Z1864,Z1864⟩,Z2742⟩,⟨⟨(R u65 Z226 65),(R (R Z5127 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1156 23),Z6789,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2038,Z7744,Z2038,Z2038⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z390,Z5625,Z390,Z390⟩,⟨Z1362,Z6994,Z1362,Z1362⟩,(R u107 Z2232 107),Z3560⟩,⟨⟨Z615,Z6162,Z615,Z615⟩,⟨(R u30 (R Z1540 u14 14) 30),(R Z7302 u16 16),(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,(R u113 Z2515 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4942 u84 84) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1007,Z6558,Z1007,Z1007⟩,⟨Z1887,Z7484,Z1887,Z1887⟩,(R u120 Z2816 120)⟩,⟨⟨Z283,(R (R (R Z5149 u14 14) u78 78) u96 96),Z283,Z283⟩,⟨(R Z1227 u56 56),Z6833,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2074 u56 56),Z7835,(R Z2074 u56 56),(R Z2074 u56 56)⟩,Z3317⟩,⟨⟨Z459,(R Z5826 u126 126),Z459,Z459⟩,⟨Z1411,(R Z7063 u16 16),Z1411,Z1411⟩,(R u107 Z2272 107),Z3619⟩,⟨⟨(R Z749 u16 16),(R Z6238 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1614 127),(R Z7321 u16 16),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u49 Z2532 49),(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5066 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z6690,Z1095,Z1095⟩,⟨Z1959,(R Z7568 u88 88),Z1959,Z1959⟩,(R u49 Z2902 49)⟩,⟨⟨Z328,(R (R (R Z5176 u14 14) u78 78) u126 126),Z328,Z328⟩,⟨Z1304,Z6891,Z1304,Z1304⟩,(R u109 (R u107 Z2139 107) 109),Z3394⟩,⟨⟨(R Z511 u78 78),Z6005,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1433 60),(R Z7113 u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2325 109),Z3716⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6310,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R Z7345 u16 16),Z1755,Z1755⟩,(R u49 Z2588 49),(R (R Z4162 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4757 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z6410,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1828 107),Z7401,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z188 u84 84),(R (R Z5096 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6769 u16 16),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1991,(R Z7667 u88 88),Z1991,Z1991⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z366,(R (R Z5376 u84 84) u96 96),Z366,Z366⟩,⟨Z1337,Z6956,Z1337,Z1337⟩,(R u43 Z2212 43),Z3495⟩,⟨⟨Z597,Z6094,Z597,Z597⟩,⟨(R Z1515 u94 94),Z7238,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R (R Z2460 u16 16) u64 64),Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4908 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,Z6494,Z995,Z995⟩,⟨Z1873,Z7434,Z1873,Z1873⟩,(R Z2758 u56 56)⟩,⟨⟨(R u65 Z237 65),(R (R Z5131 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1164 23),Z6801,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2047 u111 111),Z7751,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5645 u112 112) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1384,Z7018,Z1384,Z1384⟩,(R u107 Z2239 107),Z3575⟩,⟨⟨(R u45 Z631 45),Z6182,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1572,(R Z7307 u16 16),Z1572,Z1572⟩,(R u113 Z2519 113),Z3862⟩⟩,⟨⟨⟨Z87,(R Z5000 u126 126),Z87,Z87⟩,⟨Z1014,Z6618,Z1014,Z1014⟩,⟨(R u45 Z1892 45),(R Z7508 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z292,(R (R (R (R Z5155 u14 14) u78 78) u96 96) u126 126),Z292,Z292⟩,⟨Z1278,Z6857,Z1278,Z1278⟩,(R u120 Z2081 120),Z3323⟩,⟨⟨Z488,Z5954,Z488,Z488⟩,⟨Z1418,Z7074,Z1418,Z1418⟩,(R u45 Z2301 45),Z3637⟩,⟨⟨Z753,(R Z6253 u16 16),Z753,Z753⟩,⟨(R u30 Z1627 30),(R Z7328 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u113 Z2552 113),(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5073 u14 14) u78 78) u84 84),Z158,Z158⟩,⟨(R u30 Z1100 30),(R Z6715 u16 16),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1965,(R Z7574 u88 88),Z1965,Z1965⟩,(R u113 Z2934 113)⟩,⟨⟨Z341,Z5241,Z341,Z341⟩,⟨(R u30 Z1308 30),(R Z6918 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,Z2175,Z3415⟩,⟨⟨(R u43 Z522 43),Z6014,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1462 u96 96) u124 124),Z7132,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,Z2329,Z3741⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6330,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z7354 u16 16),Z1770,Z1770⟩,(R u113 Z2605 113),(R (R (R Z4170 u14 14) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4761 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z954 23),Z6430,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1843,(R Z7411 u88 88),Z1843,Z1843⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z192 u84 84),(R (R Z5116 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z6775 u16 16),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1995,(R Z7673 u88 88),Z1995,Z1995⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z378 u16 16),(R (R Z5395 u84 84) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1348,Z6966,Z1348,Z1348⟩,(R u43 Z2222 43),Z3510⟩,⟨⟨Z605,Z6118,Z605,Z605⟩,⟨(R u30 Z1521 30),(R Z7293 u16 16),(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R u113 Z2506 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4912 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,Z6518,Z999,Z999⟩,⟨Z1878,Z7450,Z1878,Z1878⟩,Z2770⟩,⟨⟨(R Z268 u14 14),(R (R (R Z5138 u14 14) u78 78) u96 96),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u23 Z1203 23),Z6813,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2051,Z7760,Z2051,Z2051⟩,(R u30 Z3176 30)⟩,⟨⟨(R Z405 u88 88),(R Z5685 u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1391,(R Z7053 u16 16),Z1391,Z1391⟩,(R u60 (R u43 Z2245 43) 60),Z3601⟩,⟨⟨(R u109 Z659 109),Z6202,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1577 23),(R Z7312 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u49 Z2524 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1077,Z6642,Z1077,Z1077⟩,⟨(R u109 Z1930 109),Z7526,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5160 u14 14) u78 78) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1284,Z6869,Z1284,Z1284⟩,Z2088,Z3339⟩,⟨⟨Z500,Z5970,Z500,Z500⟩,⟨(R u60 Z1422 60),Z7079,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 Z2312 45),Z3656⟩,⟨⟨(R Z774 u111 111),(R Z6270 u16 16),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7335 u16 16) u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2556 113),(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z5078 u14 14) u78 78) u84 84) u96 96),Z162,Z162⟩,⟨Z1107,Z6727,Z1107,Z1107⟩,⟨Z1975,Z7612,Z1975,Z1975⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z349 u87 87),(R Z5340 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1314 30),(R Z6926 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,Z2193,Z3434⟩,⟨⟨(R u107 Z547 107),(R Z6038 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1467 30),Z7158,(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u45 Z2334 45),Z3760⟩,⟨⟨Z883,(R Z6354 u88 88),Z883,Z883⟩,⟨Z1775,(R Z7358 u16 16),Z1775,Z1775⟩,(R u113 Z2617 113),(R (R (R Z4184 u14 14) u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4790 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z6450 u88 88),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1853,(R Z7424 u88 88),Z1853,Z1853⟩,(R u113 Z2725 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z5120 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1152 23),(R Z6781 u88 88),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2020,(R Z7679 u88 88),Z2020,Z2020⟩,(R u60 Z3067 60)⟩,⟨⟨Z383,Z5590,Z383,Z383⟩,⟨(R Z1356 u94 94),(R Z6976 u88 88),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u107 Z2226 107),Z3546⟩,⟨⟨Z611,Z6142,Z611,Z611⟩,⟨(R u30 Z1530 30),(R Z7297 u16 16),(R u30 Z1530 30),(R u30 Z1530 30)⟩,(R u113 Z2510 113),Z3843⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,Z6542,Z1003,Z1003⟩,⟨Z1883,Z7470,Z1883,Z1883⟩,Z2779⟩,⟨⟨(R Z272 u14 14),(R (R Z5142 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u23 Z1209 23),(R Z6824 u88 88),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2060,Z7809,Z2060,Z2060⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u65 Z437 65),(R (R Z5715 u96 96) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R Z7057 u16 16),Z1403,Z1403⟩,(R u60 (R u43 Z2250 43) 60),Z3613⟩,⟨⟨Z724,Z6218,Z724,Z724⟩,⟨(R u23 Z1586 23),(R Z7316 u16 16),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u49 Z2528 49),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5062 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1090 u87 87),Z6666,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1949,Z7544,Z1949,Z1949⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R u23 Z308 23),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1292,(R Z6885 u16 16),Z1292,Z1292⟩,Z2102,Z3375⟩,⟨⟨(R Z507 u78 78),Z5986,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1429 60),(R Z7095 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2317 109),Z3684⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z6294,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1731,(R (R Z7339 u16 16) u88 88),Z1731,Z1731⟩,(R u49 Z2576 49),(R (R (R Z4151 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨Z167,(R (R (R (R Z5086 u14 14) u78 78) u84 84) u126 126),Z167,Z167⟩,⟨(R u30 Z1112 30),Z6742,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1982,(R Z7637 u88 88),Z1982,Z1982⟩,(R u60 Z2962 60)⟩,⟨⟨Z353,(R (R Z5350 u84 84) u126 126),Z353,Z353⟩,⟨(R u30 Z1320 30),Z6933,(R u30 Z1320 30),(R u30 Z1320 30)⟩,Z2198,Z3462⟩,⟨⟨(R u107 Z556 107),(R Z6054 u88 88),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1473 30),(R Z7174 u16 16),(R u30 Z1473 30),(R u30 Z1473 30)⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3764⟩,⟨⟨Z907,Z6374,Z907,Z907⟩,⟨Z1781,(R Z7372 u16 16),Z1781,Z1781⟩,(R u60 Z2648 60),Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4753 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z930 u84 84),Z6394,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1818 107),(R Z7389 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2681⟩,⟨⟨Z180,(R (R Z5093 u14 14) u78 78),Z180,Z180⟩,⟨Z1128,(R Z6766 u16 16),Z1128,Z1128⟩,⟨Z1988,(R Z7649 u88 88),Z1988,Z1988⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z360,(R (R Z5371 u84 84) u126 126),Z360,Z360⟩,⟨Z1327,Z6942,Z1327,Z1327⟩,Z2204,Z3489⟩,⟨⟨(R Z588 u16 16),Z6082,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1510,Z7192,Z1510,Z1510⟩,(R Z2457 u16 16),Z3794⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4881 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R Z6478 u88 88),Z992,Z992⟩,⟨Z1866,(R Z7430 u88 88),Z1866,Z1866⟩,Z2754⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5128 u14 14) u78 78) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1157 23),(R Z6794 u88 88),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R Z2043 u111 111),Z7746,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z392,(R Z5627 u112 112),Z392,Z392⟩,⟨Z1381,Z6995,Z1381,Z1381⟩,(R u107 Z2233 107),Z3561⟩,⟨⟨Z616,(R Z6170 u16 16),Z616,Z616⟩,⟨(R u30 Z1541 30),(R Z7303 u16 16),(R u30 Z1541 30),(R u30 Z1541 30)⟩,(R u113 Z2516 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4950 u84 84) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,Z6562,Z1008,Z1008⟩,⟨Z1888,(R Z7502 u88 88),Z1888,Z1888⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z285,(R (R (R Z5150 u14 14) u78 78) u96 96),Z285,Z285⟩,⟨Z1254,Z6842,Z1254,Z1254⟩,⟨(R Z2075 u56 56),Z7843,(R Z2075 u56 56),(R Z2075 u56 56)⟩,Z3318⟩,⟨⟨(R Z480 u14 14),(R (R Z5830 u112 112) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1412,(R Z7064 u16 16),Z1412,Z1412⟩,(R u107 Z2277 107),Z3620⟩,⟨⟨Z750,(R Z6242 u16 16),Z750,Z750⟩,⟨(R u127 Z1617 127),(R Z7322 u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u113 Z2549 113),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5067 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z6694,Z1096,Z1096⟩,⟨Z1961,(R Z7571 u88 88),Z1961,Z1961⟩,(R u49 Z2908 49)⟩,⟨⟨Z331,(R (R (R Z5178 u14 14) u78 78) u112 112),Z331,Z331⟩,⟨Z1305,Z6895,Z1305,Z1305⟩,(R u109 (R u107 Z2140 107) 109),Z3395⟩,⟨⟨Z512,Z6006,Z512,Z512⟩,⟨Z1434,(R Z7114 u88 88),Z1434,Z1434⟩,(R u109 Z2326 109),Z3719⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6318,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R Z7348 u16 16),Z1756,Z1756⟩,(R u113 Z2602 113),(R (R Z4164 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4758 u14 14) u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z6418,Z934,Z934⟩,⟨Z1833,Z7405,Z1833,Z1833⟩,(R u113 Z2708 113)⟩,⟨⟨Z189,(R (R (R Z5097 u14 14) u78 78) u112 112),Z189,Z189⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z6771 u16 16),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1992,(R Z7668 u88 88),Z1992,Z1992⟩,Z2999⟩,⟨⟨Z369,(R (R (R Z5377 u84 84) u96 96) u112 112),Z369,Z369⟩,⟨Z1341,(R Z6959 u88 88),Z1341,Z1341⟩,(R u43 Z2213 43),Z3496⟩,⟨⟨Z599,Z6102,Z599,Z599⟩,⟨(R Z1516 u94 94),Z7246,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2491 49),Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4909 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,Z6506,Z996,Z996⟩,⟨Z1875,Z7442,Z1875,Z1875⟩,(R Z2760 u56 56)⟩,⟨⟨(R u65 Z239 65),(R (R Z5132 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1166 23),(R Z6806 u88 88),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2048 u111 111),Z7754,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R Z402 u88 88),(R Z5653 u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1385,Z7023,Z1385,Z1385⟩,(R u107 Z2240 107),Z3578⟩,⟨⟨(R u45 Z633 45),(R Z6186 u88 88),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1573,(R (R Z7308 u16 16) u88 88),Z1573,Z1573⟩,(R u113 Z2520 113),Z3863⟩⟩,⟨⟨⟨Z88,(R Z5002 u96 96),Z88,Z88⟩,⟨Z1042,Z6630,Z1042,Z1042⟩,⟨(R u109 Z1918 109),Z7523,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z294 u78 78),(R (R Z5157 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1279,Z6858,Z1279,Z1279⟩,Z2082,Z3324⟩,⟨⟨Z489,Z5958,Z489,Z489⟩,⟨Z1419,Z7075,Z1419,Z1419⟩,(R u45 Z2306 45),Z3639⟩,⟨⟨Z758,(R Z6254 u16 16),Z758,Z758⟩,⟨(R u30 Z1636 30),(R Z7329 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u113 Z2553 113),(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5075 u14 14) u78 78) u84 84),Z159,Z159⟩,⟨(R u30 Z1103 30),Z6718,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1966,Z7590,Z1966,Z1966⟩,Z2942⟩,⟨⟨Z344,(R Z5245 u126 126),Z344,Z344⟩,⟨Z1310,(R Z6919 u16 16),Z1310,Z1310⟩,Z2176,Z3417⟩,⟨⟨(R u43 Z531 43),Z6018,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z7152,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,(R u45 Z2330 45),Z3756⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6334,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,(R Z7355 u16 16),Z1771,Z1771⟩,(R u113 Z2612 113),(R (R (R Z4172 u14 14) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4762 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z6434,Z960,Z960⟩,⟨Z1847,Z7417,Z1847,Z1847⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z193 u84 84),(R (R (R Z5117 u14 14) u78 78) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u23 Z1149 23),(R Z6777 u16 16),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2006,(R Z7674 u88 88),Z2006,Z2006⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R Z379 u16 16),(R (R (R Z5410 u84 84) u112 112) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1353,Z6967,Z1353,Z1353⟩,(R u43 Z2223 43),Z3512⟩,⟨⟨Z608,Z6126,Z608,Z608⟩,⟨(R u30 Z1523 30),(R Z7294 u16 16),(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R u113 Z2507 113),Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4913 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,Z6522,Z1000,Z1000⟩,⟨Z1879,Z7451,Z1879,Z1879⟩,(R u120 Z2772 120)⟩,⟨⟨(R Z269 u14 14),(R (R Z5139 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u23 Z1204 23),(R Z6819 u88 88),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2054,Z7797,Z2054,Z2054⟩,(R u30 Z3178 30)⟩,⟨⟨(R u1 Z408 1),(R Z5696 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,(R Z7054 u16 16),Z1394,Z1394⟩,(R u43 Z2247 43),Z3602⟩,⟨⟨(R u109 Z660 109),Z6206,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1578,(R Z7313 u16 16),Z1578,Z1578⟩,(R u49 Z2525 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5058 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1078,Z6646,Z1078,Z1078⟩,⟨(R u109 Z1931 109),Z7527,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5163 u14 14) u78 78) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1286,Z6870,Z1286,Z1286⟩,(R u120 Z2091 120),Z3357⟩,⟨⟨Z501,Z5974,Z501,Z501⟩,⟨(R u60 Z1423 60),Z7085,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2314 109),Z3672⟩,⟨⟨(R Z775 u111 111),(R Z6274 u16 16),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7336 u16 16) u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2557 113),(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5080 u14 14) u78 78) u84 84),Z164,Z164⟩,⟨(R u30 Z1109 30),(R Z6732 u16 16),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1976,Z7613,Z1976,Z1976⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z350 u87 87),(R (R Z5342 u84 84) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1317,(R Z6927 u16 16),Z1317,Z1317⟩,Z2195,Z3437⟩,⟨⟨(R u107 Z548 107),Z6042,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1468 30),Z7163,(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u45 Z2335 45),Z3761⟩,⟨⟨Z904,Z6358,Z904,Z904⟩,⟨Z1778,(R Z7359 u16 16),Z1778,Z1778⟩,Z2626,(R (R Z4307 u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4849 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z986 u84 84),(R Z6454 u88 88),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1856,(R Z7426 u88 88),Z1856,Z1856⟩,(R u113 Z2726 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z5121 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1153 23),Z6783,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2021,(R Z7682 u88 88),Z2021,Z2021⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z384,(R Z5611 u96 96),Z384,Z384⟩,⟨(R Z1358 u94 94),(R Z6977 u88 88),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u107 Z2228 107),Z3548⟩,⟨⟨Z612,Z6150,Z612,Z612⟩,⟨(R u30 Z1532 30),(R Z7299 u16 16),(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R u113 Z2511 113),Z3845⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4919 u14 14) u78 78) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z6546,Z1004,Z1004⟩,⟨Z1884,Z7474,Z1884,Z1884⟩,(R Z2785 u126 126)⟩,⟨⟨(R Z273 u14 14),(R (R (R Z5143 u14 14) u78 78) u112 112),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1212,(R Z6825 u88 88),Z1212,Z1212⟩,⟨Z2064,Z7810,Z2064,Z2064⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5766 u96 96) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R Z7058 u16 16),Z1404,Z1404⟩,(R u43 Z2251 43),Z3614⟩,⟨⟨(R Z746 u16 16),Z6222,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1589 23),(R Z7317 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2529 49),(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5063 u14 14) u78 78) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u87 87),Z6674,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1950,Z7552,Z1950,Z1950⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z309,(R (R (R Z5170 u14 14) u78 78) u126 126),Z309,Z309⟩,⟨Z1293,Z6886,Z1293,Z1293⟩,(R u45 (R u43 Z2103 43) 45),Z3376⟩,⟨⟨(R Z508 u78 78),Z5990,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1430,(R Z7108 u88 88),Z1430,Z1430⟩,(R u109 Z2322 109),Z3694⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z6298,(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1742,(R (R Z7340 u16 16) u88 88),Z1742,Z1742⟩,(R u49 Z2577 49),(R (R (R Z4152 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨Z172,(R (R Z5089 u14 14) u78 78),Z172,Z172⟩,⟨(R u30 Z1113 30),Z6745,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1984,(R Z7644 u88 88),Z1984,Z1984⟩,Z2971⟩,⟨⟨Z354,(R Z5352 u84 84),Z354,Z354⟩,⟨Z1321,(R Z6934 u88 88),Z1321,Z1321⟩,Z2199,Z3463⟩,⟨⟨(R u107 Z557 107),Z6058,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,(R (R Z7176 u16 16) u88 88),Z1503,Z1503⟩,(R u45 (R u43 Z2383 43) 45),Z3765⟩,⟨⟨Z908,Z6378,Z908,Z908⟩,⟨Z1782,(R Z7373 u16 16),Z1782,Z1782⟩,(R Z2651 u56 56),Z4624⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23767 ok23767)
