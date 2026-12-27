import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s37073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114800321) (lf 8707610890496253411364) (lf 57349)) (node (lf 4094042155) (lf 107212987924510) (lf 4094042155) (lf 4094042155)) (node (lf 44535120437257) (lf 7527172388865490616350) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 122607358148656) (lf 1990891) (lf 1990891))) (node (node (lf 9740061028098481635332) (lf 3195179) (lf 9002893904764476096550) (lf 9740061028098481635332)) (node (lf 16308986035) (lf 10200875032) (lf 16308986035) (lf 16308986035)) (node (lf 8707854109071898132620) (lf 136347764326440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117020816129425608) (lf 738665109706276872) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14295441557) (lf 3318163) (lf 8781713125362212110384) (lf 14295441557)) (node (lf 11511308765289750265880) (lf 131954281152576) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 102762974726248130400632852) (lf 9371864829330008408128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 6789140486433576091660) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10551960965571011592206) (lf 10939990040) (lf 8707908152260916215888) (lf 10551960965571011592206)) (node (lf 9371810785588751548574) (lf 7527109335172172431384) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1007643) (lf 1004396184921784334) (lf 1007643) (lf 1007643)) (node (lf 16712130803) (lf 738668408241160206) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1335431) (lf 3219847) (lf 8560081973902582349860) (lf 1335431)) (node (lf 7315365925) (lf 900822190994817082) (lf 7315365925) (lf 7315365925)) (node (lf 128107132035209) (lf 9150666011339979096094) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778560549) (lf 1044957721445335096) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3522871) (lf 801734196187250730) (lf 11476770955)) (node (lf 134152768077972) (lf 105563719991326) (lf 134152768077972) (lf 134152768077972)) (node (lf 131405666967751) (lf 7527172402059630149686) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 6494019600652427411464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546515) (lf 3260777) (lf 7674701319752812838968) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 136353133035596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974919) (lf 1117002667073142856) (lf 974919) (lf 974919)) (node (lf 16175177961) (lf 765688906493804556) (lf 16175177961) (lf 16175177961))) (node (node (lf 352291) (lf 13087752250) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 8265060162915189489688) (lf 1581247) (lf 1581247)) (node (lf 9224371956932425629850) (lf 1004399484933111844) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466033208) (lf 1044913185855340558) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 8560145024297365651492) (lf 4630683653)) (node (lf 11476983951) (lf 1144019869408149568) (lf 11476983951) (lf 11476983951)) (node (lf 13893197963) (lf 1008908577555300392) (lf 13893197963) (lf 13893197963)) (node (lf 7449927719) (lf 130856849883196) (lf 7449927719) (lf 7449927719))) (node (node (lf 1216014781350232070) (lf 3522881) (lf 8707718980185845383210) (lf 1216014781350232070)) (node (lf 101717107957911) (lf 14227767336) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843418185) (lf 8855301948771138011194) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957302001868) (lf 7674674271766769500168) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 101715094462601) (lf 3178869) (lf 936853181466918972) (lf 101715094462601)) (node (lf 68723839311931) (lf 15033401440) (lf 68723839311931) (lf 68723839311931)) (node (lf 1630359) (lf 1004399483054063624) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 8781442889593360089100) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282290311) (lf 15033983072) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 927828389891735582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 950352991003951142) (lf 1040479) (lf 1040479)) (node (lf 8389615731) (lf 765693304540315668) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 7231952430489609371686) (lf 2617368583)) (node (lf 4362477609) (lf 1008922877850550356) (lf 4362477609) (lf 4362477609)) (node (lf 114912724082829) (lf 927853678659469352) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 6272523563778688778248) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013756563) (lf 3440975) (lf 882802288551755824) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 139650191573046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008921229322191048) (lf 9371954898024021098554) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114734831) (lf 9002947931467330224136) (lf 17114734831) (lf 17114734831))) (node (node (lf 1532059) (lf 3375485) (lf 1099005860212703292) (lf 1532059)) (node (lf 11732696719070832541726) (lf 9371657641756916432920) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 14564368537) (lf 950352989259120652) (lf 14564368537) (lf 14564368537)) (node (lf 13724936103172250566740) (lf 1071933684510588940) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 26940786647049) (lf 900827138058944536) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 7379535385880762466334) (lf 5302198343) (lf 5302198343)) (node (lf 942181) (lf 116009885728810) (lf 942181) (lf 942181)) (node (lf 14020088509751603462204) (lf 1044916484390223892) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 548871) (lf 16712081601) (lf 765702100633337892) (lf 548871)) (node (lf 2885984269) (lf 116561319460904) (lf 2885984269) (lf 2885984269)) (node (lf 99135754527527676485877828) (lf 900806795214782494) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 1004417077924724784) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 3391789) (lf 8707908129171172032550) (lf 110511187370119)) (node (lf 12416606373) (lf 109961363914776) (lf 12416606373) (lf 12416606373)) (node (lf 61028331806791) (lf 7379535399074901999670) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 8560027915313891016712) (lf 7449976939) (lf 7449976939))) (node (node (lf 1745045) (lf 3473761) (lf 1062947375842558002) (lf 1745045)) (node (lf 16711622839) (lf 112163608428616) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 954868682440998976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129454063665) (lf 8560027917512914272268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546511) (lf 10603749406) (lf 9003074071839315427408) (lf 10671546511)) (node (lf 35738356228145) (lf 837753101896597528) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810635) (lf 1004407180038225934) (lf 1810635) (lf 1810635)) (node (lf 17114783987) (lf 7231871352502177021966) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597579) (lf 3293443) (lf 828752495416639524) (lf 1597579)) (node (lf 11068532865974057336844) (lf 1008913531397734458) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 8560262138234951729288) (lf 864791188308672552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 116011227922492) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3277113) (lf 7674674290458467172394) (lf 11476885643)) (node (lf 34638441930803) (lf 116558836432926) (lf 34638441930803) (lf 34638441930803)) (node (lf 8191291231262545068174) (lf 7600977392753112088630) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389533805) (lf 7674611221371986198536) (lf 8389533805) (lf 8389533805))) (node (node (lf 12282159239) (lf 3162479) (lf 8707746009480191049784) (lf 12282159239)) (node (lf 138001528610995) (lf 123159127523406) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777875) (lf 1008918475039309900) (lf 1777875) (lf 1777875)) (node (lf 16175177905) (lf 8560054939110678544396) (lf 16175177905) (lf 16175177905))) (node (node (lf 1400995) (lf 13087801408) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 8855392002071987912728) (lf 565315) (lf 565315)) (node (lf 8389402717) (lf 122606552842276) (lf 8389402717) (lf 8389402717)) (node (lf 16712130793) (lf 8707908115977032499214) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 11074084997) (lf 3178773) (lf 8707908128071660404772) (lf 11074084997)) (node (lf 16040419471) (lf 1008916280780783688) (lf 16040419471) (lf 16040419471)) (node (lf 59928551710789) (lf 1144016568389681192) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 1044957721847988286) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 3227973) (lf 8707908131370195288106) (lf 113810124955787)) (node (lf 135802102669479) (lf 1015848) (lf 135802102669479) (lf 135802102669479)) (node (lf 12396716465226540220488) (lf 8855337977568157040698) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826572574799) (lf 855758700152324104) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12416393353) (lf 3309941) (lf 1098982770468175932) (lf 12416393353)) (node (lf 1564735) (lf 139654083887216) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 1004407179635572744) (lf 6510288981) (lf 6510288981)) (node (lf 9224480056519836713138) (lf 828739301277106188) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1035927981061849222) (lf 16644333688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 1116979577059868702) (lf 125908377215173) (lf 125908377215173)) (node (lf 2089183) (lf 122606687060006) (lf 2089183) (lf 2089183)) (node (lf 17114816755) (lf 8707655917696434176020) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 855775192826740774) (lf 10134560903)) (node (lf 1369155863667154984) (lf 1144030866671910996) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 130306155323589) (lf 1144027563506122792) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807456308923179341512744) (lf 7674476113383164837896) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46730922074117) (lf 3375445) (lf 1071953475719888944) (lf 46730922074117)) (node (lf 35737953558553) (lf 113262180548666) (lf 35737953558553) (lf 35737953558553)) (node (lf 696403) (lf 7600959383852160712768) (lf 696403) (lf 696403)) (node (lf 16040943823) (lf 6789041407241773760524) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550627475) (lf 3473789) (lf 8560172060188781084734) (lf 12550627475)) (node (lf 12953575607) (lf 954846689523728408) (lf 12953575607) (lf 12953575607)) (node (lf 14564270233) (lf 950360685840629772) (lf 14564270233) (lf 14564270233)) (node (lf 16712114405) (lf 8707718963693170966540) (lf 16712114405) (lf 16712114405))) (node (node (lf 57727112224777) (lf 1080971123154092056) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 9150422816960100646942) (lf 15503794375) (lf 15503794375)) (node (lf 942187) (lf 950367284923760682) (lf 942187) (lf 942187)) (node (lf 14093884496544902529118) (lf 8560145015501272629268) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139654621692096) (lf 8707628904894762926116) (lf 77978150488493595035746308)) (node (lf 7315218445) (lf 900827140072210486) (lf 7315218445) (lf 7315218445)) (node (lf 99135754527527676485861384) (lf 927828392979054622) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726437) (lf 1098994319367241776) (lf 7315726437) (lf 7315726437))) (node (node (lf 109960357789828) (lf 3162419) (lf 6567833617236861780010) (lf 109960357789828)) (node (lf 16443138213) (lf 123155503644696) (lf 16443138213) (lf 16443138213)) (node (lf 43435743043599) (lf 9371783759039157452854) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 6272640657369000624136) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691192343) (lf 3162467) (lf 855785088431390776) (lf 3691192343)) (node (lf 16711688377) (lf 131954818023496) (lf 16711688377) (lf 16711688377)) (node (lf 9003002017000365523092) (lf 9372026958916594040896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312604388730732592) (lf 6494001588452941152268) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1843359) (lf 1597480) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702584) (lf 9150449835259330035736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056415) (lf 950356288330924052) (lf 2056415) (lf 2056415)) (node (lf 16577781943) (lf 8707628892800135020558) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8707691955289546227748) (lf 872488965)) (node (lf 16040468651) (lf 900827140743299136) (lf 16040468651) (lf 16040468651)) (node (lf 5302231115) (lf 1008906378532012072) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 114354779979836) (lf 16443547845) (lf 16443547845))) (node (node (lf 1207006482449645572) (lf 3195197) (lf 9002839863767970807850) (lf 1207006482449645572)) (node (lf 65424767508519) (lf 10604216350) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630988) (lf 7674638242969750470664) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 31337759285257) (lf 3309935) (lf 8707800052675719594040) (lf 31337759285257)) (node (lf 138001260109995) (lf 139651802185806) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777815) (lf 1144030862041382996) (lf 1777815) (lf 1777815)) (node (lf 132506789224625) (lf 6567833600744187363340) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15369281669) (lf 13691805772) (lf 15369281669) (lf 15369281669)) (node (lf 1630403) (lf 9371954879332323426328) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 950373881590972452) (lf 15101305045) (lf 15101305045)) (node (lf 16712114393) (lf 738671706776043540) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 13221601413) (lf 3326229) (lf 765703200144965670) (lf 13221601413)) (node (lf 16040583311) (lf 109964250021960) (lf 16040583311) (lf 16040583311)) (node (lf 59928551661581) (lf 1116998268757737512) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1062965523690389572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706439) (lf 3424585) (lf 828759092486406192) (lf 13892706439)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178595533) (lf 8265060181606887161914) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541540430) (lf 1062924286098374664) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 7969822186296669536392) (lf 3408249) (lf 1071964470836232252) (lf 7969822186296669536392)) (node (lf 35738356211743) (lf 711652306692849688) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120967257) (lf 1004417075240370184) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 8707691942095406694412) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 57727112241189) (lf 1335420) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 7084369466302363254814) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 1062965521677123622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16846250171) (lf 7674674278363839266836) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 1062940778772791334) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 123153624596547) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 130306155323533) (lf 116556554731560) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803303) (lf 6789068426640514777096) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1243039678052057092) (lf 3490133) (lf 8781505959779352690736) (lf 1243039678052057092)) (node (lf 66524279136281) (lf 136351925076026) (lf 66524279136281) (lf 66524279136281)) (node (lf 1745107) (lf 900825486912454720) (lf 1745107) (lf 1745107)) (node (lf 17114718415) (lf 6493920523659648335884) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094669) (lf 3383707) (lf 8781695118660283990078) (lf 10403094669)) (node (lf 140200551866551) (lf 7084369463003828371480) (lf 140200551866551) (lf 140200551866551)) (node (lf 761931) (lf 950367282910494732) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 8707800028486463782924) (lf 2023543) (lf 2023543))) (node (node (lf 57728185999369) (lf 89620801191966) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503777927) (lf 7527136360068471586846) (lf 15503777927) (lf 15503777927)) (node (lf 1925349) (lf 1062965521945559082) (lf 1925349) (lf 1925349)) (node (lf 17114816759) (lf 8707908119275567382548) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 1335429) (lf 136355549806784) (lf 792723698397610020) (lf 1335429)) (node (lf 4094042125) (lf 107214598537270) (lf 4094042125) (lf 4094042125)) (node (lf 114912455598217) (lf 9371900839435329765406) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 1071979318806954034) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3309875) (lf 7231916403891613597738) (lf 1006739467)) (node (lf 16443187349) (lf 139648178307096) (lf 16443187349) (lf 16443187349)) (node (lf 100948774286038799349235726) (lf 8855301946572114755638) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 7674593206973476683784) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893331) (lf 3342691) (lf 1062950674377441336) (lf 10268893331)) (node (lf 34638710399027) (lf 113263388508236) (lf 34638710399027) (lf 34638710399027)) (node (lf 729111) (lf 8265096218100487585864) (lf 729111) (lf 729111)) (node (lf 16175194345) (lf 8707610877302113878028) (lf 16175194345) (lf 16175194345))) (node (node (lf 1843393) (lf 13087719478) (lf 1843393) (lf 1843393)) (node (lf 106115691389105) (lf 900803496679899160) (lf 106115691389105) (lf 106115691389105)) (node (lf 1728667) (lf 1004393987374891044) (lf 1728667) (lf 1728667)) (node (lf 66528306077753) (lf 8707691943194918322190) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 1044925280483246116) (lf 1409392645)) (node (lf 12819243151) (lf 1008913531800387648) (lf 12819243151) (lf 12819243151)) (node (lf 13893214411) (lf 1144014369366392872) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 129749620514876) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3375425) (lf 1044928579018129450) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 12885426216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750412361) (lf 7379562422871689527354) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957302051044) (lf 7674647250169005228040) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10330573028832560988168) (lf 3457393) (lf 8781713129760258621496) (lf 10330573028832560988168)) (node (lf 1126004372998013082) (lf 14228095060) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827015) (lf 1144046255204171888) (lf 1827015) (lf 1827015)) (node (lf 8255348851) (lf 7231916387398939181068) (lf 8255348851) (lf 8255348851))) (node (node (lf 10847144912192706764834) (lf 14228414548) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 55531042054213) (lf 819741997224230942) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810645) (lf 1062972118612672548) (lf 1810645) (lf 1810645)) (node (lf 136904835801273) (lf 8707610881700160389140) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7231862348606289805445) (lf 3424537) (lf 7674638259462424887334) (lf 7231862348606289805445)) (node (lf 1071961176731369614) (lf 1117004870861127756) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100344827939109294114947084) (lf 1008916274136809512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642341) (lf 1099005866588143720) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3422724115) (lf 3440973) (lf 8560118009296671146032) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556937) (lf 8265096210403906191418) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 8707745983091911983112) (lf 16175194347) (lf 16175194347))) (node (node (lf 3959676955) (lf 3506553) (lf 1071971067906097212) (lf 3959676955)) (node (lf 69823216705591) (lf 7526983234382605828120) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901657) (lf 1004380791624548364) (lf 8120901657) (lf 8120901657)) (node (lf 68727329300565) (lf 882782497342455820) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 31338833174537) (lf 17046683715) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 9150404802561591132190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843417) (lf 1004399485335765034) (lf 1843417) (lf 1843417)) (node (lf 14020088513050675347548) (lf 9002839851673342902292) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7305658333200028598407) (lf 3227943) (lf 7674728331454972461094) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 131954482577520) (lf 12550856883) (lf 12550856883)) (node (lf 130306960629901) (lf 1144037459110920232) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899593) (lf 6272631650169745866760) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220755) (lf 3539287) (lf 8707800048277673082928) (lf 1220755)) (node (lf 66524279021593) (lf 112163071557696) (lf 66524279021593) (lf 66524279021593)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 8707529812508821061644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14832279693) (lf 3506559) (lf 8560226106682844512324) (lf 14832279693)) (node (lf 12819292319) (lf 8264961083723387158552) (lf 12819292319) (lf 12819292319)) (node (lf 1007699) (lf 1098994316951322636) (lf 1007699) (lf 1007699)) (node (lf 8121147447) (lf 6789068429939049660430) (lf 8121147447) (lf 8121147447))) (node (node (lf 15772115115) (lf 878304192522305566) (lf 15772115115) (lf 15772115115)) (node (lf 40136939708425) (lf 8855301933377975222302) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 1098994318964588586) (lf 1925351) (lf 1925351)) (node (lf 17114718399) (lf 747687702123823140) (lf 17114718399) (lf 17114718399)))))) (node (node (node (node (node (lf 90117) (lf 17114734817) (lf 8781397866791225835556) (lf 90117)) (node (lf 3288686605) (lf 1144021518340046878) (lf 3288686605) (lf 3288686605)) (node (lf 57730333745221) (lf 7822320294045380313118) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 1004407182319927344) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143286557491204) (lf 3244331) (lf 8560226090190170095654) (lf 9740205143286557491204)) (node (lf 102816619585683) (lf 100065759117336) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854107422429315212) (lf 1144050653250650152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117024664621465800) (lf 7010501413119470108680) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14295441557) (lf 3375457) (lf 9003074054247129382960) (lf 14295441557)) (node (lf 11511308769138242289688) (lf 136352327729216) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 134705007206597) (lf 8265069192104676802624) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722695761) (lf 738667308729532428) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399830) (lf 10201096216) (lf 8781695128555888640080) (lf 10551960982613777399830)) (node (lf 1581121) (lf 7822257240352062128152) (lf 1581121) (lf 1581121)) (node (lf 104576584825608356753915930) (lf 116008006680590) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114800375) (lf 8560027918612425900046) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597575) (lf 3227907) (lf 8707655926492527198244) (lf 1597575)) (node (lf 7315169293) (lf 900827140340645946) (lf 7315169293) (lf 7315169293)) (node (lf 8560262142083443769540) (lf 1080950780309930014) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 1062965522885083192) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3178809) (lf 8707664936990316838954) (lf 13624254603)) (node (lf 134152365310100) (lf 109961766567966) (lf 134152365310100) (lf 134152365310100)) (node (lf 131405532717199) (lf 7822320307239519846454) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 6789167505832317108232) (lf 1941613) (lf 1941613))) (node (node (lf 12282159251) (lf 3309929) (lf 8707718987882426777656) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 13691224140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 581655) (lf 1144024264971616328) (lf 581655) (lf 581655)) (node (lf 132507057856721) (lf 7010528436916257636364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 417827) (lf 12885426211) (lf 417827) (lf 417827)) (node (lf 12953526449) (lf 9150503878454858579992) (lf 12953526449) (lf 12953526449)) (node (lf 1810525) (lf 950360687451242532) (lf 1810525) (lf 1810525)) (node (lf 13872496543862660726840) (lf 1062927584633257998) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 8707718976887310499876) (lf 4630814725)) (node (lf 16040419495) (lf 1144021520621748288) (lf 16040419495) (lf 16040419495)) (node (lf 8634004080183119200394) (lf 1080966172666970152) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 6912794663) (lf 134154579509308) (lf 6912794663) (lf 6912794663))) (node (node (lf 1216014782356905994) (lf 3547567) (lf 8707746001783609655338) (lf 1216014782356905994)) (node (lf 135802102669491) (lf 15033172008) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192781) (lf 9150449853951027707962) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999))) (node (node (lf 10268876937) (lf 3195253) (lf 1044939574134423612) (lf 10268876937)) (node (lf 8389107771) (lf 139653010145376) (lf 8389107771) (lf 8389107771)) (node (lf 2023575) (lf 1004403881100640264) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 9002803818478277361676) (lf 16846332147) (lf 16846332147))) (node (node (lf 15503646887) (lf 16107044899) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 954849988058611742) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 1004399485067329574) (lf 778271) (lf 778271)) (node (lf 8389615723) (lf 8707628896098669903892) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 7674674288259443916838) (lf 4764852231)) (node (lf 7583703081) (lf 1080980471888609364) (lf 7583703081) (lf 7583703081)) (node (lf 130305886871749) (lf 1008918473160097832) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500509225) (lf 6493884492663606050824) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 936845484885508144) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898670284) (lf 9372026955618059157562) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194319) (lf 8707908112678497615880) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671579283) (lf 3391869) (lf 1071986461069115452) (lf 10671579283)) (node (lf 106115691405495) (lf 819738698689347608) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272265) (lf 950356287794053132) (lf 15101272265) (lf 15101272265)) (node (lf 16712114419) (lf 1098955282677465100) (lf 16712114419) (lf 16712114419))) (node (node (lf 57727649128485) (lf 918841536568459288) (lf 57727649128485) (lf 57727649128485)) (node (lf 6912860231) (lf 7527109338470707314718) (lf 6912860231) (lf 6912860231)) (node (lf 876647) (lf 122606955495466) (lf 876647) (lf 876647)) (node (lf 2089087) (lf 1062930883168141332) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548875) (lf 16711950529) (lf 7010528450110397169700) (lf 548875)) (node (lf 7315218469) (lf 123151745089571) (lf 7315218469) (lf 7315218469)) (node (lf 99135164195684672269221896) (lf 8265060166213724373022) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1597603) (lf 1044957720908464176) (lf 1597603) (lf 1597603))) (node (node (lf 110511187370117) (lf 3178801) (lf 8781695105466144456742) (lf 110511187370117)) (node (lf 12416606357) (lf 112160387203096) (lf 12416606357) (lf 12416606357)) (node (lf 44535523106831) (lf 8264979114614571089974) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315742763) (lf 8707601867903835865096) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295408773) (lf 3490145) (lf 1098976173398392882) (lf 14295408773)) (node (lf 136902151184567) (lf 113263120072776) (lf 136902151184567) (lf 136902151184567)) (node (lf 8117540287063797563540) (lf 9371900858127027437632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992464) (lf 8707601870102859120652) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8191210140077751713934) (lf 13087522846) (lf 9003083079038570184784) (lf 8191210140077751713934)) (node (lf 35738222010417) (lf 9371783742546483036184) (lf 35738222010417) (lf 35738222010417)) (node (lf 2056413) (lf 1062965520066510862) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 6789167509130851991566) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7010591500505180471332) (lf 1597587)) (node (lf 11879669927) (lf 1080971125435793466) (lf 11879669927) (lf 11879669927)) (node (lf 8560262142083443769480) (lf 900819985864507432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 122608297689148) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 3309881) (lf 8560118005998136262698) (lf 13624500363)) (node (lf 31339772796967) (lf 123155906297886) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092566125297806) (lf 918834387863830582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194637) (lf 8707628889501600137224) (lf 7584194637) (lf 7584194637))) (node (node (lf 6715326495144419672198) (lf 3211631) (lf 8781532985775163473976) (lf 6715326495144419672198)) (node (lf 105015911211163) (lf 131955220676686) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827033) (lf 1144027563506499662) (lf 1827033) (lf 1827033)) (node (lf 132507057660081) (lf 8707628891700623392780) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1466531) (lf 13422362691) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 9371900836136794882072) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 950363985986175012) (lf 6241820749) (lf 6241820749)) (node (lf 16712130745) (lf 9003056021156922195982) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 13221568645) (lf 3195157) (lf 8781695104366632828964) (lf 13221568645)) (node (lf 12819161231) (lf 1080973872671359048) (lf 12819161231) (lf 12819161231)) (node (lf 59928820162629) (lf 900825483422728232) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 1062965523287736382) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706443) (lf 3260741) (lf 8781713122063677227050) (lf 13892706443)) (node (lf 105015642841255) (lf 17046683688) (lf 105015642841255) (lf 105015642841255)) (node (lf 12396716473473078771788) (lf 9150485882748046737466) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 13503584177088541573222) (lf 882780298319200264) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14563877001) (lf 3342709) (lf 936856480001851452) (lf 14563877001)) (node (lf 35738356244535) (lf 16644014200) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901717) (lf 936823494854443016) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 7231952416195958210572) (lf 2007157) (lf 2007157))) (node (node (lf 26940786663461) (lf 16643981379) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 86869740421150) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826975) (lf 950363986120392742) (lf 1826975) (lf 1826975)) (node (lf 17114816747) (lf 828743699323617300) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 882796790993616934) (lf 11208302727)) (node (lf 16174817457) (lf 1080987068958376032) (lf 16174817457) (lf 16174817457)) (node (lf 114912724033677) (lf 1008922871206674472) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751456828358694338600) (lf 8707493781512778776584) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1243006692703223812) (lf 3391829) (lf 1098975073886765104) (lf 1243006692703223812)) (node (lf 66524816023607) (lf 116560715481146) (lf 66524816023607) (lf 66524816023607)) (node (lf 680003) (lf 7822320312737077985344) (lf 680003) (lf 680003)) (node (lf 140203773452495) (lf 639588116927201292) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627467) (lf 3506557) (lf 8707746012778725933118) (lf 12550627467)) (node (lf 140200686117047) (lf 1008889885857480728) (lf 140200686117047) (lf 140200686117047)) (node (lf 16711884953) (lf 116007872462860) (lf 16711884953) (lf 16711884953)) (node (lf 16712114389) (lf 9002866868873060663308) (lf 16712114389) (lf 16712114389))) (node (node (lf 31339370061833) (lf 89620399226904) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490512007) (lf 837756400431480862) (lf 13490512007) (lf 13490512007)) (node (lf 876611) (lf 950373881993625642) (lf 876611) (lf 876611)) (node (lf 14093884496544902398014) (lf 8707718968091217477652) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1106053) (lf 139654621561024) (lf 8781415881189735350308) (lf 1106053)) (node (lf 4094042149) (lf 918841538581725238) (lf 4094042149) (lf 4094042149)) (node (lf 110514274869385) (lf 8265096195010743402526) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852597349) (lf 1099000916437008432) (lf 7852597349) (lf 7852597349))) (node (node (lf 109961364447366) (lf 3195187) (lf 6789194546121779052586) (lf 109961364447366)) (node (lf 16443138197) (lf 131951596797976) (lf 16443138197) (lf 16443138197)) (node (lf 61028197556239) (lf 7527136373262611120182) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 6494001586253917896712) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080563219) (lf 3195235) (lf 882806686598266936) (lf 2080563219)) (node (lf 16711622809) (lf 136352864600136) (lf 16711622809) (lf 16711622809)) (node (lf 729171) (lf 1116998269026631744) (lf 729171) (lf 729171)) (node (lf 132507192107241) (lf 6789149493632830849036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12953313433) (lf 12214255651) (lf 12953313433) (lf 12953313433)) (node (lf 1441187619047702576) (lf 9371810764144247308312) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826971) (lf 1004399483859370004) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968363702) (lf 792711603769704462) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 855774093315112996) (lf 1409359877)) (node (lf 12819243175) (lf 918841539252813888) (lf 12819243175) (lf 12819243175)) (node (lf 7181279307) (lf 1080963973643681832) (lf 7181279307) (lf 7181279307)) (node (lf 16443547813) (lf 122609505796156) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758472331) (lf 3244349) (lf 855777391849996330) (lf 13758472331)) (node (lf 34638307680295) (lf 139648580960286) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535523156041) (lf 1008906380411404342) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873101) (lf 8560081958509419560968) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10330428896601853558792) (lf 3342703) (lf 9002947957855609290808) (lf 10330428896601853558792)) (node (lf 855786745484361882) (lf 123159530176596) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728711) (lf 1117015861212676192) (lf 1728711) (lf 1728711)) (node (lf 16174948529) (lf 6789194529629104635916) (lf 16174948529) (lf 16174948529))) (node (node (lf 125355399856260) (lf 13825065027) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663171) (lf 1116976278794076184) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 1004417077119418404) (lf 15101305037) (lf 15101305037)) (node (lf 16712114361) (lf 747678906030800916) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 11074183301) (lf 3277079) (lf 6789194543922755797030) (lf 11074183301)) (node (lf 855780697633505422) (lf 954875284275494988) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100344827939109294114947140) (lf 1144019866924613672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1062977069569114216) (lf 1908841) (lf 1908841))) (node (node (lf 13892837519) (lf 3457353) (lf 7010591507102250238000) (lf 13892837519)) (node (lf 135801968418983) (lf 112162400469046) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085573321) (lf 918836586887086138) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584176538450182222) (lf 1098953083654209544) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1269787) (lf 3424633) (lf 1098986069003108412) (lf 1269787)) (node (lf 69823350956087) (lf 6862900447727854010392) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288921) (lf 1044957718224109576) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867109) (lf 8781478918390379118604) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31339370061863) (lf 1015875) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907840311429) (lf 7379517371482252951582) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348696) (lf 1071979318001647654) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1144052310303654074) (lf 8560117993903508357140) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 1071947978161750054) (lf 13355835527)) (node (lf 11289920815357227327522) (lf 123158389555296) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 130306960629957) (lf 1144030862041055272) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789404873) (lf 666607515668217864) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1243039678253408260) (lf 3359063) (lf 9002866888664269963312) (lf 1243039678253408260)) (node (lf 35737953443865) (lf 12483264570) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728707) (lf 9371846814931498893376) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 6789068428839538032652) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1220749) (lf 3408255) (lf 9003056047545201262654) (lf 1220749)) (node (lf 12819325087) (lf 7379517368183718068248) (lf 12819325087) (lf 12819325087)) (node (lf 1007709) (lf 950373879980359692) (lf 1007709) (lf 1007709)) (node (lf 8121147507) (lf 8707908114877520871436) (lf 8121147507) (lf 8121147507))) (node (node (lf 1400875) (lf 107212987236382) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 7600923336363444011038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 1062972119015325738) (lf 1990885) (lf 1990885)) (node (lf 17114816751) (lf 6272640672762163413028) (lf 17114816751) (lf 17114816751))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 7010555471708161441828) (lf 1597573)) (node (lf 7315365937) (lf 1144021519950659638) (lf 7315365937) (lf 7315365937)) (node (lf 119310502109321) (lf 9150593953745941037086) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 116010825252920) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3359031) (lf 8560081977201117233194) (lf 2885804043)) (node (lf 16443023509) (lf 10603528222) (lf 16443023509) (lf 16443023509)) (node (lf 100949364644900102929465358) (lf 9150449851752004452406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 8560036922513145774088) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671562903) (lf 3178857) (lf 1071957873766400056) (lf 10671562903)) (node (lf 34638710399019) (lf 116561923440716) (lf 34638710399019) (lf 34638710399019)) (node (lf 680007) (lf 9150539933640156676168) (lf 680007) (lf 680007)) (node (lf 132507192074417) (lf 6494019602851450667020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 123158188507288) (lf 12482723875) (lf 123158188507288) (lf 123158188507288)) (node (lf 12953575609) (lf 9371846792941266337816) (lf 12953575609) (lf 12953575609)) (node (lf 2056395) (lf 950352990869733412) (lf 2056395) (lf 2056395)) (node (lf 66527500640313) (lf 9002839848374808018958) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 1062939679261163556) (lf 2483134469)) (node (lf 16040583345) (lf 1116999922857476160) (lf 16040583345) (lf 16040583345)) (node (lf 15772262603) (lf 864793387331960872) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 129756532932668) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794827) (lf 3408193) (lf 1062942977796046890) (lf 43432789794827)) (node (lf 93696104730988573316399126) (lf 13422362664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 62127843434569) (lf 7527136375461634375738) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152652) (lf 828737102253850632) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10330573028832560971784) (lf 3482023) (lf 9003074058645175894072) (lf 10330573028832560971784)) (node (lf 1126002723126591642) (lf 139652204838996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023647) (lf 1004392885984198664) (lf 2023647) (lf 2023647)) (node (lf 7852679219) (lf 7674638245168773726220) (lf 7852679219) (lf 7852679219))) (node (node (lf 10847144904496058220550) (lf 14227767363) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55531042086981) (lf 837756396002148382) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810637) (lf 1071972720797663268) (lf 1810637) (lf 1810637)) (node (lf 9187586568371679461560) (lf 9002758786880050085908) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1105927) (lf 3473689) (lf 8560081975002093977638) (lf 1105927)) (node (lf 1071961176731336846) (lf 112163273277516) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939107644646129676) (lf 1117002666804314152) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500738633) (lf 1071986467847127148) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 3457357) (lf 8707691961886615994416) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 131953610063926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178579145) (lf 954865383906115642) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 8560226073697495678984) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302683) (lf 3539321) (lf 1098992666072973372) (lf 1302683)) (node (lf 69823216705567) (lf 8264852997332330070040) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272277) (lf 950349690724188172) (lf 15101272277) (lf 15101272277)) (node (lf 13724936103172250681444) (lf 936825693676208140) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 57728185999399) (lf 17047249022) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 819742001921966110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843409) (lf 950357389318963242) (lf 1843409) (lf 1843409)) (node (lf 14020088513050675347516) (lf 855765297222090772) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1122313) (lf 3260711) (lf 8560172046994641551398) (lf 1122313)) (node (lf 12282388627) (lf 136352529088632) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 1117024657037197352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 6493992579054663139336) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14295408787) (lf 3359067) (lf 8781587024572645507120) (lf 14295408787)) (node (lf 11511056563710617518104) (lf 113262583201856) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 64327135043605) (lf 8855355995265201438784) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 6125057699778824273932) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 120956615032972) (lf 3539327) (lf 8707800059272789360708) (lf 120956615032972)) (node (lf 17114325175) (lf 9150404799263056248856) (lf 17114325175) (lf 17114325175)) (node (lf 679963) (lf 950349690858405902) (lf 679963) (lf 679963)) (node (lf 8523800691) (lf 666610814203101198) (lf 8523800691) (lf 8523800691))) (node (node (lf 15771984011) (lf 900809546275553310) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874311) (lf 9150449838557864919070) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990887) (lf 950360688256548912) (lf 1990887) (lf 1990887)) (node (lf 9408965512754617893054) (lf 7010510435711887654948) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 90119) (lf 17114734785) (lf 6494019616045590200356) (lf 90119)) (node (lf 7315267627) (lf 105564055535656) (lf 7315267627) (lf 7315267627)) (node (lf 57729259970569) (lf 8855337962174994251806) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 950367285326413872) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152082650513412) (lf 3260715) (lf 8707800042780114944038) (lf 9740205152082650513412)) (node (lf 133603213631667) (lf 102264782405656) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854109071898083468) (lf 139646433460264) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117024664621449416) (lf 7231862342004387381256) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1220741) (lf 3408225) (lf 882803388063383602) (lf 1220741)) (node (lf 12953526455) (lf 12885917760) (lf 12953526455) (lf 12953526455)) (node (lf 134705007206549) (lf 927847084676726848) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695729) (lf 7010501415318493364236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613777399822) (lf 13087473688) (lf 9003056057440805912656) (lf 10551960982613777399822)) (node (lf 35738356260921) (lf 8264979098121896673304) (lf 35738356260921) (lf 35738356260921)) (node (lf 1827037) (lf 122605076447246) (lf 1827037) (lf 1827037)) (node (lf 16712130791) (lf 8707601871202370748430) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1204363) (lf 3252619) (lf 8781442902787499622436) (lf 1204363)) (node (lf 7315365901) (lf 918841538850160698) (lf 7315365901) (lf 7315365901)) (node (lf 7969930299079227113608) (lf 1144001175227432990) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 1062972119954849848) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3211577) (lf 828755793951522858) (lf 11476787339)) (node (lf 134152767963284) (lf 112160789856286) (lf 134152767963284) (lf 134152767963284)) (node (lf 131405532684431) (lf 8265042165009354391606) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389501035) (lf 765686707470549000) (lf 8389501035) (lf 8389501035))) (node (node (lf 10671546503) (lf 3342697) (lf 7674728341350577111096) (lf 10671546503)) (node (lf 94905178115550791936065562) (lf 139651667968076) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 974871) (lf 9150512914241415659596) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 7231889365801174908940) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1351843) (lf 12886237248) (lf 1351843) (lf 1351843)) (node (lf 1581241) (lf 918817895189413912) (lf 1581241) (lf 1581241)) (node (lf 6510321749) (lf 1004403882979688484) (lf 6510321749) (lf 6510321749)) (node (lf 13872496542763149099064) (lf 1071934784022216718) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 9463472261) (lf 3293455) (lf 8560226089090658467876) (lf 9463472261)) (node (lf 12819193999) (lf 918844288233209928) (lf 12819193999) (lf 12819193999)) (node (lf 1679437) (lf 1116994970222805032) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 1004417078864248894) (lf 16040927463) (lf 16040927463))) (node (node (lf 1216014782356905990) (lf 3178821) (lf 8707800044979138199594) (lf 1216014782356905990)) (node (lf 105015777091751) (lf 16107044904) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192777) (lf 864793391358541882) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929871) (lf 8707691939896383438856) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12416393365) (lf 3228021) (lf 1062953972912341052) (lf 12416393365)) (node (lf 8389140541) (lf 136355548954736) (lf 8389140541) (lf 8389140541)) (node (lf 9076798002143725928598) (lf 116007604027400) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 801717703512834060) (lf 16443662515) (lf 16443662515))) (node (node (lf 15503515783) (lf 16107044931) (lf 15503515783) (lf 15503515783)) (node (lf 125907840344261) (lf 1008893184392364062) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 1004403883113906214) (lf 1843423) (lf 1843423)) (node (lf 8389615675) (lf 6789194534027151147028) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 8560118003799113007142) (lf 4765048839)) (node (lf 7583834161) (lf 1117009268907638868) (lf 7583834161) (lf 7583834161)) (node (lf 112713566560397) (lf 1117004865827602472) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205487820872) (lf 6789032397843495747592) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1220629) (lf 3211601) (lf 1044931877553012784) (lf 1220629)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (node (lf 1080987069898670280) (lf 1116994970491748410) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773485263) (lf 8781695088973470040072) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579275) (lf 3416479) (lf 1099008059235991612) (lf 10671579275)) (node (lf 12953575611) (lf 864774695634141208) (lf 12953575611) (lf 12953575611)) (node (lf 16711950553) (lf 1004399483322499084) (lf 16711950553) (lf 16711950553)) (node (lf 16443662549) (lf 7231979437793722482700) (lf 16443662549) (lf 16443662549))) (node (node (lf 31338833158153) (lf 954870333587488792) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302181895) (lf 7822257243650597011486) (lf 5302181895) (lf 5302181895)) (node (lf 942183) (lf 950363986388828202) (lf 942183) (lf 942183)) (node (lf 69827243663423) (lf 1071938082557100052) (lf 69827243663423) (lf 69827243663423))))) (node (node (node (node (lf 286739) (lf 16175079617) (lf 7674611236765148987428) (lf 286739)) (node (lf 4093992973) (lf 123158389325864) (lf 4093992973) (lf 4093992973)) (node (lf 99135754527523827993837576) (lf 9150503881753393463326) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8929278100447367282850) (lf 1062965522348212272) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83572078723204) (lf 3244337) (lf 9003074048749571244070) (lf 83572078723204)) (node (lf 16443187379) (lf 113259898847256) (lf 16443187379) (lf 16443187379)) (node (lf 61028331806735) (lf 9150422830154240180278) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960491) (lf 8781388844198808289288) (lf 7449960491) (lf 7449960491))) (node (node (lf 1237015) (lf 3514795) (lf 8707718984583891894322) (lf 1237015)) (node (lf 136901614297241) (lf 116561655005256) (lf 136901614297241) (lf 136901614297241)) (node (lf 9003002018649834406036) (lf 9371954901322555981888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510795824) (lf 8781388846397831544844) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302681) (lf 1335336) (lf 8781713156148537688168) (lf 1302681)) (node (lf 11806208975238779568176) (lf 8265006119719660945432) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810587) (lf 1062972117136277518) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 765690006005432334) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7674674287159932289060) (lf 7158066364012550996100)) (node (lf 12819243179) (lf 1116999922454822970) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443753096) (lf 927841584031383592) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 116011630624828) (lf 15906676933) (lf 15906676933))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 8707691958588081111082) (lf 7453250302387237781643)) (node (lf 34638441930791) (lf 131951999451166) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092566125265038) (lf 8265096208204882935862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501029) (lf 6789194527430081380360) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253401) (lf 3244399) (lf 9002893914660080746552) (lf 1253401)) (node (lf 138001528610987) (lf 136353267253326) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777863) (lf 1008922873085821012) (lf 1777863) (lf 1777863)) (node (lf 16175145169) (lf 8781415867995595816972) (lf 16175145169) (lf 16175145169))) (node (node (lf 1351717) (lf 13423370312) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 9150593950447406153752) (lf 614467) (lf 614467)) (node (lf 8389369941) (lf 1004407181514620964) (lf 8389369941) (lf 8389369941)) (node (lf 136905775456441) (lf 6125057704176870785044) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 8781713118765142343716) (lf 10000375941)) (node (lf 16040583335) (lf 1080973874818842696) (lf 16040583335) (lf 16040583335)) (node (lf 44535388872717) (lf 927847081589604392) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 1062972120357503038) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480967) (lf 3293509) (lf 9003074050948594499626) (lf 10671480967)) (node (lf 105015642841239) (lf 102266795671606) (lf 105015642841239) (lf 105015642841239)) (node (lf 114912858317001) (lf 900822188377571386) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666995278) (lf 936823494652952584) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14564139161) (lf 3252619) (lf 1044942872669356092) (lf 14564139161)) (node (lf 35738356244511) (lf 139654620758136) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385241) (lf 950373879711924232) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867123) (lf 7674674273965792755724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 31338833174565) (lf 16644595832) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907571875973) (lf 1144001175226744862) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843297) (lf 1004407181648838694) (lf 1843297) (lf 1843297)) (node (lf 17114816699) (lf 7010591491709087449108) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 936839987327369254) (lf 13355786375)) (node (lf 16107700401) (lf 123153624596515) (lf 16107700401) (lf 16107700401)) (node (lf 130306960662733) (lf 1080980466318344232) (lf 130306960662733) (lf 130306960662733)) (node (lf 108807751488355205487591464) (lf 6051171642093026263048) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1243039678253408274) (lf 3424597) (lf 8560145030894435418160) (lf 1243039678253408274)) (node (lf 31339772715033) (lf 123157785346106) (lf 31339772715033) (lf 31339772715033)) (node (lf 942163) (lf 8265042170506912530496) (lf 942163) (lf 942163)) (node (lf 17114718439) (lf 8707502790911056789516) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269909) (lf 3539325) (lf 8707800055974254477374) (lf 1269909)) (node (lf 12819325111) (lf 1116976278524985368) (lf 12819325111) (lf 12819325111)) (node (lf 9150593986187708924056) (lf 122604942229516) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16443547861) (lf 8707745985290935238668) (lf 16443547861) (lf 16443547861))) (node (node (lf 57728186064937) (lf 107212585271320) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503843527) (lf 9371783745845017919518) (lf 15503843527) (lf 15503843527)) (node (lf 106994141370981130044981282) (lf 1004417077522071594) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544365527102) (lf 8560226080294565445652) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138821) (lf 139654084690112) (lf 6567833613938326896676) (lf 1138821)) (node (lf 3288637453) (lf 1008906383028650038) (lf 3288637453) (lf 3288637453)) (node (lf 114912455614601) (lf 8855392005370522796062) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 116010422599730) (lf 7047258181) (lf 7047258181))) (node (node (lf 109961364447364) (lf 3227955) (lf 792726996932493354) (lf 109961364447364)) (node (lf 12416491669) (lf 136349643374616) (lf 12416491669) (lf 12416491669)) (node (lf 61028197523471) (lf 7600923349557583544374) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 6789149491433807593480) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691241495) (lf 3228003) (lf 936849882932019256) (lf 3691241495)) (node (lf 1116998273120780440) (lf 13422788680) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 729159) (lf 1144019866925105216) (lf 729159) (lf 729159)) (node (lf 16175194349) (lf 747674507984289804) (lf 16175194349) (lf 16175194349))) (node (node (lf 1581209) (lf 12215148598) (lf 1581209) (lf 1581209)) (node (lf 1441187619047669808) (lf 7822320290746845429784) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1728715) (lf 116008409333780) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 828740400788733966) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 882795691481989156) (lf 2483101701)) (node (lf 11879637135) (lf 954868685058244672) (lf 11879637135) (lf 11879637135)) (node (lf 5167996939) (lf 1116992771199516712) (lf 5167996939) (lf 5167996939)) (node (lf 15369543845) (lf 127557509644348) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758472325) (lf 3277119) (lf 882798990016872490) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 12214255656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750412365) (lf 9371954895824997842998) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 8707655911099364409352) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330573011789929414664) (lf 3375473) (lf 8707908139066776682552) (lf 10330573011789929414664)) (node (lf 1126004372998078634) (lf 131955623329876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023635) (lf 9372063005305799114848) (lf 2023635) (lf 2023635)) (node (lf 8892402629997261095088) (lf 792710504258076684) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1368103) (lf 13826023502) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9372062965723380514840) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 1044957720103157796) (lf 1843421) (lf 1843421)) (node (lf 16712016057) (lf 7674593213570546450452) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 792724797909237798) (lf 13221666949)) (node (lf 1071961176731369638) (lf 1008918479804039244) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100344237589254090412032012) (lf 918844280247222312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642343) (lf 1062977070374420584) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927828394254614662) (lf 3375437) (lf 7231952435987167510576) (lf 927828394254614662)) (node (lf 105015642742935) (lf 113261912113206) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178595529) (lf 927843786141843514) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735787) (lf 7674701293364533772296) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080595987) (lf 3449251) (lf 1044949469739221052) (lf 2080595987)) (node (lf 69823350956063) (lf 7084261376612771282968) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901705) (lf 1062965519663857672) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867093) (lf 9002839847275296391180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26940786663433) (lf 1597564) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377182341) (lf 7527091324072197799966) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348688) (lf 1098994318696153126) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 68727732084845) (lf 8707691946493453205524) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 1098969576328626214) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 1144037463741677664) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121509793800333) (lf 1117015860944044072) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803301) (lf 7674512142180183867400) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10268876947) (lf 3424599) (lf 8707746005082144538672) (lf 10268876947)) (node (lf 66524816023593) (lf 139650460008506) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990867) (lf 7600977398250670227520) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 666609714691473420) (lf 1974385) (lf 1974385))) (node (node (lf 1810581) (lf 3441023) (lf 8781713133058793504830) (lf 1810581)) (node (lf 17114325179) (lf 7527091320773662916632) (lf 17114325179) (lf 17114325179)) (node (lf 761883) (lf 1044951121422778380) (lf 761883) (lf 761883)) (node (lf 8523817079) (lf 8781713105571002810380) (lf 8523817079) (lf 8523817079))) (node (node (lf 10994736881380117200906) (lf 819744752982736926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1646665) (lf 7822284265248361283614) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 1071972721200316458) (lf 1876163) (lf 1876163)) (node (lf 17114816703) (lf 6494001601647080685604) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 7231916400593078714404) (lf 1138823)) (node (lf 7315267597) (lf 864793393975787578) (lf 7315267597) (lf 7315267597)) (node (lf 128106595131529) (lf 1008893186271871006) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 122607895019576) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3424567) (lf 8707655929791062081578) (lf 9597722763)) (node (lf 101167016476820) (lf 100066161770526) (lf 101167016476820) (lf 101167016476820)) (node (lf 100949364644900102929432590) (lf 864791192335286326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 8707610875103090622472) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893319) (lf 3211625) (lf 1098979471933276216) (lf 10268893319)) (node (lf 33539064487979) (lf 123158993305676) (lf 33539064487979) (lf 33539064487979)) (node (lf 974931) (lf 954873080487510088) (lf 974931) (lf 974931)) (node (lf 16175194321) (lf 6567806579146423091212) (lf 16175194321) (lf 16175194321))) (node (node (lf 303139) (lf 12483584058) (lf 303139) (lf 303139)) (node (lf 12953575601) (lf 7600977376260437671960) (lf 12953575601) (lf 12953575601)) (node (lf 1663131) (lf 1004396186398179364) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 882783596854083598) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 1071946878650122276) (lf 4630618117)) (node (lf 16040468623) (lf 105564056027200) (lf 16040468623) (lf 16040468623)) (node (lf 13758980235) (lf 900822184887795752) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 129749620613180) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794823) (lf 3440961) (lf 1071950177185005610) (lf 43432789794823)) (node (lf 105015777091763) (lf 13690830888) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192783) (lf 7822284280641524072506) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051020) (lf 7010591485112017682440) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10268893321) (lf 3506545) (lf 9003083065844430651448) (lf 10268893321)) (node (lf 9224227823600260169882) (lf 131956428636256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826967) (lf 1004393985495842824) (lf 1826967) (lf 1826967)) (node (lf 7986896947) (lf 8560081960708442816524) (lf 7986896947) (lf 7986896947))) (node (node (lf 88859811120682653817520134) (lf 14228676692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 864777994169024542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 1071979317867429924) (lf 794719) (lf 794719)) (node (lf 2056315) (lf 6494019607249497178132) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 8707655927592038826022) (lf 1006706695)) (node (lf 1071961176328683662) (lf 1144026468625399884) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100344827939109294114897932) (lf 109959484866600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 1099008065611399276) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 3490125) (lf 9002839867066505691184) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353741) (lf 9150593969139103825978) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 8707800026287440527368) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269907) (lf 3187075) (lf 1062977062656868412) (lf 1269907)) (node (lf 69823216672799) (lf 9150296712871999160344) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368585) (lf 1004392886252634124) (lf 14564368585) (lf 14564368585)) (node (lf 13724918087124272316500) (lf 1044912086343712780) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 57727112241161) (lf 878288798956634136) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 9371765731446508404766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 950360687853895722) (lf 843877) (lf 843877)) (node (lf 14020088513050675216444) (lf 882786895388966932) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 22541666164741) (lf 3309863) (lf 8707745999584586399782) (lf 22541666164741)) (node (lf 16308953267) (lf 139651063988348) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 131949717749800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063176) (lf 6567779555349635563528) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268876933) (lf 3391835) (lf 8707908134668730171440) (lf 10268876933)) (node (lf 11511308769138242404392) (lf 116561118134336) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 102762974726248130400632900) (lf 9150503900445091135552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 6272631652368769122316) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 1335363) (lf 9002947964452679057476) (lf 1302559)) (node (lf 140200551833759) (lf 7084387477402337886232) (lf 140200551833759) (lf 140200551833759)) (node (lf 1007691) (lf 1004392886386851854) (lf 1007691) (lf 1007691)) (node (lf 8523800679) (lf 6125057700878335901710) (lf 8523800679) (lf 8523800679))) (node (node (lf 1053944578863022218) (lf 954870333990141982) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259986953) (lf 864777998195752990) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 1004403883784994864) (lf 1892547) (lf 1892547)) (node (lf 17114800369) (lf 7674593222366639472676) (lf 17114800369) (lf 17114800369)))))) (node (node (node (node (node (lf 155655) (lf 16712081633) (lf 6789167521225479897124) (lf 155655)) (node (lf 4093992997) (lf 113260637044776) (lf 4093992997) (lf 4093992997)) (node (lf 57729796874249) (lf 9150485867354883948574) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 1004410480854859824) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869319544422404) (lf 3326251) (lf 9002947947960004640806) (lf 79791760605869319544422404)) (node (lf 8929061901273685835922) (lf 105563317338136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1695823) (lf 7084387493895012302902) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 7674584199774221926408) (lf 1925227) (lf 1925227))) (node (node (lf 14295408773) (lf 3440993) (lf 936846584397135922) (lf 14295408773)) (node (lf 12416639129) (lf 139650862661696) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 8855392024062220468288) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722499121) (lf 7674584201973245181964) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613777367054) (lf 10940039198) (lf 8781713142954398154832) (lf 10551960982613777367054)) (node (lf 35738356260913) (lf 9150422813661565763608) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810643) (lf 950363984509779982) (lf 1810643) (lf 1810643)) (node (lf 16712130743) (lf 747675607495917582) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335435) (lf 3285391) (lf 9002803831672416895012) (lf 1335435)) (node (lf 11068532859376584917004) (lf 954870335869190202) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 8560226109437932765320) (lf 837769590141796392) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 1071979319209607224) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3227961) (lf 7231952432688632627242) (lf 13624270987)) (node (lf 1499191) (lf 113260301500446) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297862) (lf 900819989354315830) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 7231889363602151653384) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282224791) (lf 3195245) (lf 8560172056890246201400) (lf 12282224791)) (node (lf 105015911276715) (lf 116562057658446) (lf 105015911276715) (lf 105015911276715)) (node (lf 103367511432038938879508502) (lf 927853681746493516) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16175177937) (lf 7674611223571009454092) (lf 16175177937) (lf 16175177937))) (node (node (lf 1368227) (lf 12885450816) (lf 1368227) (lf 1368227)) (node (lf 1581233) (lf 8265096191712208519192) (lf 1581233) (lf 1581233)) (node (lf 6510321741) (lf 116009483075620) (lf 6510321741) (lf 6510321741)) (node (lf 16712130805) (lf 1098956382189092878) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 10000343173) (lf 3326223) (lf 8707800041680603316260) (lf 10000343173)) (node (lf 16040583339) (lf 954873085252239432) (lf 16040583339) (lf 16040583339)) (node (lf 59928820162635) (lf 102262903357480) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577798375) (lf 1044951124778221630) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 3195205) (lf 9002947950159027896362) (lf 10671480971)) (node (lf 101717107859607) (lf 16643981352) (lf 101717107859607) (lf 101717107859607)) (node (lf 101553901350691461298487368) (lf 9371810782835944980538) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856897103) (lf 9002839845076273135624) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 101715094446217) (lf 3277173) (lf 1071961172301299772) (lf 101715094446217)) (node (lf 1423205656265465914) (lf 16107143280) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1777753) (lf 122604673794056) (lf 1777753) (lf 1777753)) (node (lf 16846315699) (lf 7674647252368028483596) (lf 16846315699) (lf 16846315699))) (node (node (lf 127005875298439) (lf 16107724912) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 1080950779504033822) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827023) (lf 116009617293350) (lf 1827023) (lf 1827023)) (node (lf 8523833403) (lf 792714902304587796) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 8707691956389057855526) (lf 9597689991)) (node (lf 62126769446953) (lf 116561319788628) (lf 62126769446953) (lf 62126769446953)) (node (lf 130305886871693) (lf 1008919572671741992) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487820840) (lf 630578718649188360) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 46730922074131) (lf 3293521) (lf 1062946276330930224) (lf 46730922074131)) (node (lf 35737953558569) (lf 112162668904506) (lf 35737953558569) (lf 35737953558569)) (node (lf 1080987069898653896) (lf 1144016568390221882) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718443) (lf 6051171644292049518604) (lf 17114718443) (lf 17114718443))) (node (node (lf 12550660251) (lf 3441021) (lf 1099009158747635772) (lf 12550660251)) (node (lf 140200686117051) (lf 900803493189976088) (lf 140200686117051) (lf 140200686117051)) (node (lf 16711885001) (lf 950357387305697292) (lf 16711885001) (lf 16711885001)) (node (lf 136905641205973) (lf 7674701295563557027852) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 57728185999397) (lf 1008913529116033048) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893181639) (lf 8264979101420431556638) (lf 13893181639) (lf 13893181639)) (node (lf 843843) (lf 1004407181917274154) (lf 843843) (lf 843843)) (node (lf 69826975227967) (lf 1098959680723976212) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 548883) (lf 139654621692128) (lf 8560054952304818077732) (lf 548883)) (node (lf 7315365931) (lf 13087244328) (lf 7315365931) (lf 7315365931)) (node (lf 99135754527527676485877768) (lf 918821193724297246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876069) (lf 1062972119417978928) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3309873) (lf 9003083055948826001446) (lf 900803497552822404)) (node (lf 12013838485) (lf 116558433779736) (lf 12013838485) (lf 12013838485)) (node (lf 61028197556295) (lf 837769594571014198) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 9002749773083725561864) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3539297) (lf 8707800049377184710706) (lf 2080579607)) (node (lf 12953526425) (lf 123158724870216) (lf 12953526425) (lf 12953526425)) (node (lf 9002984002601856041108) (lf 1080969472007602240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488242360368) (lf 9002749775282748817420) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1581215) (lf 548904) (lf 9003083092232709718120) (lf 1581215)) (node (lf 11806208975238779568176) (lf 8855301930079440338968) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827019) (lf 950352989795991572) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 8560054940210190172174) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1089541) (lf 3449251) (lf 8560118002699601379364) (lf 1089541)) (node (lf 11879669903) (lf 900825489529700416) (lf 11879669903) (lf 11879669903)) (node (lf 1663051) (lf 954863182198259752) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 122608700391484) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 3391803) (lf 8781478934883053535274) (lf 1155085)) (node (lf 31339772698647) (lf 136350046027806) (lf 31339772698647) (lf 31339772698647)) (node (lf 8781650092016033906830) (lf 954863184882860086) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389501005) (lf 792708305234821128) (lf 8389501005) (lf 8389501005))) (node (node (lf 31337759301653) (lf 3285391) (lf 8560226100085774745656) (lf 31337759301653)) (node (lf 102816351084699) (lf 13825441870) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023641) (lf 9371954912317672259668) (lf 2023641) (lf 2023641)) (node (lf 16175145137) (lf 9002776796880513089548) (lf 16175145137) (lf 16175145137))) (node (node (lf 10773348921001831055364) (lf 13690830915) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1614019) (lf 1008889887736987672) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 1004410480049553444) (lf 8389369933) (lf 8389369933)) (node (lf 16712114409) (lf 6493992585651732906004) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 11074117765) (lf 3293461) (lf 9003074047650059616292) (lf 11074117765)) (node (lf 16040386703) (lf 1117002671837872200) (lf 16040386703) (lf 16040386703)) (node (lf 59928820162573) (lf 954868679756480552) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1071979319612260414) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955783) (lf 3342661) (lf 801737494722134064) (lf 113810124955783)) (node (lf 135802505322675) (lf 105565330604086) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085573325) (lf 9371846811632964010042) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584177088541573198) (lf 1044909887320457224) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 119309428007049) (lf 3375481) (lf 1062957271447273532) (lf 119309428007049)) (node (lf 69823350956091) (lf 17046683772) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288969) (lf 936823495659749384) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159701) (lf 8560117989505461846028) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 22542605918217) (lf 1015843) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 6863008537417445982238) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 1044957720237375526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16846315707) (lf 7231952420594004721684) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 1044926379994873894) (lf 10134610055)) (node (lf 1466419) (lf 123156242071648) (lf 1466419) (lf 1466419)) (node (lf 121510062301325) (lf 1117009263874179112) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807751488355205353373736) (lf 7674485120582419595272) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10182981044251920580612) (lf 3473749) (lf 8707718983484380266544) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 131953878499386) (lf 66524279136297) (lf 66524279136297)) (node (lf 679955) (lf 9150485886046581620800) (lf 679955) (lf 679955)) (node (lf 16040911055) (lf 6272559594774731063308) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269901) (lf 3359103) (lf 8707908142365311565886) (lf 1269901)) (node (lf 105015911309471) (lf 6863008534118911098904) (lf 105015911309471) (lf 105015911309471)) (node (lf 761939) (lf 1004407179904008204) (lf 761939) (lf 761939)) (node (lf 1117027414004498644) (lf 8560226075896518934540) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 57727649128457) (lf 1144021517937393688) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165191) (lf 7379562407478526738462) (lf 13893165191) (lf 13893165191)) (node (lf 1892581) (lf 1044951123436044330) (lf 1892581) (lf 1892581)) (node (lf 14093884494345342271550) (lf 8707800032884510294036) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1204357) (lf 1144050660901912768) (lf 6789194542823244169252) (lf 1204357)) (node (lf 7315267621) (lf 1008913531129298998) (lf 7315267621) (lf 7315267621)) (node (lf 128107132035269) (lf 954849990743326750) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 1062965522482430002) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3277107) (lf 7010555475006696325162) (lf 1138699)) (node (lf 16443187365) (lf 10201563160) (lf 16443187365) (lf 16443187365)) (node (lf 100949364644900102929465414) (lf 7822284278442500816950) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 747672308961034248) (lf 16846282987) (lf 16846282987))) (node (node (lf 84022336846697872777953286) (lf 3309923) (lf 1044936275599523896) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 139651399532616) (lf 1531963) (lf 1531963)) (node (lf 974937) (lf 927851482723237960) (lf 974937) (lf 974937)) (node (lf 132507192107185) (lf 7674593209172499939340) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1843353) (lf 12214362166) (lf 1843353) (lf 1843353)) (node (lf 1441187618913452080) (lf 9150485864056349065240) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2056403) (lf 1062965520469164052) (lf 2056403) (lf 2056403)) (node (lf 66528440393785) (lf 7231952417295469838350) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 936838887815741476) (lf 4630585349)) (node (lf 16040468647) (lf 954870336271843392) (lf 16040468647) (lf 16040468647)) (node (lf 7181295691) (lf 100063880069160) (lf 7181295691) (lf 7181295691)) (node (lf 9003074085041038983332) (lf 127558314950716) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112159649513604) (lf 3350935) (lf 936842186350624810) (lf 112159649513604)) (node (lf 93696104703966975552176150) (lf 12482723880) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62127843434573) (lf 1116992771468492854) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218402152652) (lf 801715504489578504) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10330573028832560988180) (lf 3441009) (lf 9003056044246666379320) (lf 10330573028832560988180)) (node (lf 1126004372998078618) (lf 136353669906516) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728663) (lf 1144037459111149664) (lf 1728663) (lf 1728663)) (node (lf 1990771) (lf 7010555458514021908492) (lf 1990771) (lf 1990771))) (node (node (lf 10846928731713944436742) (lf 14227767331) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 46734412161093) (lf 1143997876692549656) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 1062965521542905892) (lf 14832804045) (lf 14832804045)) (node (lf 16711884985) (lf 8560036929110215540756) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 7231916401692590342182) (lf 13221798021)) (node (lf 1071953479747289230) (lf 1080976073842098252) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344827885064449117683724) (lf 954873077803057192) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500755017) (lf 1071984269629177960) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 3391821) (lf 7674674293757002055728) (lf 1204243)) (node (lf 135802505322663) (lf 116560447045686) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353743) (lf 9371873833230728282170) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 7674728314962298044424) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080595979) (lf 3473785) (lf 1062963868517138492) (lf 2080595979)) (node (lf 34638576148511) (lf 7379409281792660979736) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973286937) (lf 1071979315988381704) (lf 5973286937) (lf 5973286937)) (node (lf 66528306045013) (lf 855760899175579660) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 57727649128487) (lf 17046986878) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 8264961087021922041886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457315920) (lf 950356289807319082) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 68727329366077) (lf 8781478922788425629716) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 7231979452087373643814) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 1117024662070427760) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 130305886822541) (lf 123153624596520) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388489) (lf 6125057697579801018376) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10268876947) (lf 3490135) (lf 8560226095687728234544) (lf 10268876947)) (node (lf 66524816023577) (lf 109964048269376) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728659) (lf 7822338327135587500096) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 7010429357724455305228) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1810573) (lf 3473791) (lf 9003074061943710777406) (lf 1810573)) (node (lf 140200551866527) (lf 7822239225953552613400) (lf 140200551866527) (lf 140200551866527)) (node (lf 680011) (lf 1062965519932293132) (lf 680011) (lf 680011)) (node (lf 8121147495) (lf 9003074034455920082956) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550758539) (lf 878301993499017246) (lf 12550758539) (lf 12550758539)) (node (lf 57729259987013) (lf 8265006123018195828766) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 1071979318270083114) (lf 1876131) (lf 1876131)) (node (lf 17114783935) (lf 6789149506826970382372) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 7674638258362913259556) (lf 1204359)) (node (lf 4093943821) (lf 878307492936286266) (lf 4093943821) (lf 4093943821)) (node (lf 119311039013001) (lf 9371954882630858309662) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564517) (lf 1004407182856798264) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 3506487) (lf 9002803834970951778346) (lf 10403029131)) (node (lf 134152768077988) (lf 102265185058846) (lf 134152768077988) (lf 134152768077988)) (node (lf 114912858300559) (lf 9371810780636921724982) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 8781397851398063046664) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282175639) (lf 3228009) (lf 7231979461982978293816) (lf 12282175639)) (node (lf 34638576115755) (lf 131955086458956) (lf 34638576115755) (lf 34638576115755)) (node (lf 778263) (lf 9371900862525073948744) (lf 778263) (lf 778263)) (node (lf 16175194289) (lf 6789167508031340363788) (lf 16175194289) (lf 16175194289))) (node (node (lf 319523) (lf 12482797626) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 7822338305145354944536) (lf 12953575601) (lf 12953575601)) (node (lf 2056347) (lf 950356289404665892) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164280) (lf 936826793187835918) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 1098968476816998436) (lf 2483200005)) (node (lf 12819194023) (lf 107215269625920) (lf 12819194023) (lf 12819194023)) (node (lf 15772278987) (lf 954865381221548072) (lf 15772278987) (lf 15772278987)) (node (lf 7047274535) (lf 129757338239036) (lf 7047274535) (lf 7047274535))) (node (node (lf 1215988393071165446) (lf 3506497) (lf 1098971775351881770) (lf 1215988393071165446)) (node (lf 101717107957927) (lf 13825065000) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750395977) (lf 8265006138411358617658) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307833233612) (lf 7231952413996934955016) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12416393367) (lf 3391859) (lf 882809985133166652) (lf 12416393367)) (node (lf 4362575931) (lf 136354475212896) (lf 4362575931) (lf 4362575931)) (node (lf 2023623) (lf 950352988990685192) (lf 2023623) (lf 2023623)) (node (lf 111830139851395719213236274) (lf 8707655913298387664908) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10847144912192639614982) (lf 15033172035) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 900806791724859422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 1098994318561935396) (lf 778319) (lf 778319)) (node (lf 8523849851) (lf 6789167512429386874900) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 828753594928267302) (lf 2617319431)) (node (lf 1450033) (lf 113258019799107) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 1144024264971190312) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642281) (lf 6051162634893771505672) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013723795) (lf 3359055) (lf 855780690384879664) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 12214829110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353737) (lf 1008908579434659898) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735759) (lf 8781587002582412951560) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269899) (lf 3219847) (lf 1071984262045827132) (lf 1269899)) (node (lf 11732417495893935570974) (lf 711652312329994264) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 16711885013) (lf 950350790235832332) (lf 16711885013) (lf 16711885013)) (node (lf 13724936101522781798484) (lf 1062926485121630220) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 31339370061861) (lf 878301993096364056) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 7084387480700872769566) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1004403883382341674) (lf 876645) (lf 876645)) (node (lf 14020088513050138345532) (lf 936830091722719252) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 40134926082057) (lf 3326247) (lf 8781532975879558823974) (lf 40134926082057)) (node (lf 12550824083) (lf 86871619387416) (lf 12550824083) (lf 12550824083)) (node (lf 8707800064226900869260) (lf 1144046255204073512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1117024664621465828) (lf 6789140484234552836104) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1253525) (lf 3440987) (lf 8781695110963702595632) (lf 1253525)) (node (lf 11511308769138242404376) (lf 123158187999296) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 102762089264516544363790356) (lf 918839885421969472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 6493992581253686394892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 34636696870927) (lf 10200834072) (lf 8707908145663846449220) (lf 34636696870927)) (node (lf 17114325151) (lf 7379535382582227583000) (lf 17114325151) (lf 17114325151)) (node (lf 614427) (lf 950352989393338382) (lf 614427) (lf 614427)) (node (lf 8523800631) (lf 6272631653468280750094) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288686629) (lf 1008913529518686238) (lf 3288686629) (lf 3288686629)) (node (lf 57729796874309) (lf 9371810767442782191646) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 116010288382000) (lf 1892515) (lf 1892515)) (node (lf 17114800353) (lf 8560036937906308562980) (lf 17114800353) (lf 17114800353)))))))
set_option maxRecDepth 524288 in
private def p37073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7440d781bb242b213c4355213800e3a1c908cea9040e3b32907c46708f21682906c4650b41482e0d580071d0e3b3410f8207044239a47548edd240b0284902520987d600b273ac3a909f60efa1eec62b000e3a1c0178043007e00ec76b8e751cd20ebc28383dca3fb3ac40038e8723f7084c76651f78aba15124a5c077039120b6416894a923f253448f51f58d1e1ae28f9c16b02d200b241dc95f107547be3468ede9037206c00851ed82d20cda8f3c19f055609ca40fc81f0021477e31786b89a9f1bfc3334d4b88ee1afa4a4c69d0b41250e4a1895f12391ce639c8268928f0ebc1eec47707b925161d4861d09f60f02239c47308c61682003c0071d6206944a281b3009e39a410c8ecc928b001c758862f1dba086c7664941909222464ae889090bf04e4418c83110bd24662cd848091c31d7c07888b3a4022522039c0730a8922c61d783dc910301dc2a24879919624bc4a3484f92ba21d2417c6450f5e19fa412c82510f120ae2f6882d1231209e34886930b411ce643a895d1115071e306802d038e1834016879102520b821a3c95f1101001e00391ef000e0d1c39c831b1d990d1e8f691e51dae209c77091e71d820694415804f036618a43178edb1dba1e647668e7509f6187476083850fae1d844a2882511660d1a415cecd23fa47d240ec891103a21240784827800e069431981b3009e39a4766820d0e7308ac7544007800e3b321cfc0d904e1001e1cf8ea9000e3b8431987391cd2089476e86950e521ae2410c161066d1ce60038ee10e6f18cc369c1a505610e7e0038ee10c6606941068e690563013c0d942af9122257445140079d32479c76081a523ee0ab476a8ecd000e3b6c31481b3009e39a411691fa800f479c76082ad1daa3b340cf863f03b6001c3eb8edd0c5e1ca435c86870d2a3aa411c8e6f0136477c43b882111020d0c0fa4007a3ce3b040ed863f0f32184c8f68e750e6e19ac1fa88b10ec2250440e887523ce3b043cc861323da39d40ed863f0e6e19ac1fa88b10ec22524415884f128e209c4658945104a22cc33382b1055e0ab48f98eb90e96001c201839f1dad100e1d780570c6a0f621cfd1ed1cea0fd445891e71d82076c3098d4f1a960ea4020840307ee0f0429388f5105e23844ba839f0d563b721cfc92912221bd431f8613033e353c31786bb0d0e1a3c34a85ed1dbe3aa439c91df0fd61b4c2188498800f47b473a8445000e3b5c1d480410781001e37a91e71d820ab476a91ed1cea06946a683af00ae18d41ed85b70a1a157c2ad839f1dba001c903c6010d710e7e37a86f71dbe0e7c3fc8816916313e427d8ed70eb70ebc02b863507b51cde8f38ec10f32184c1568ed523e63ae48f68e75034a246c48e881d104221d442588b112861d843ad84f909f61cdc76b83af00ae18d41ee8ecd000e3b74107822d1d51001e76682a708ee39a40038347062e08341438ea9004a481634a81fc800f00e476081db0c7e067c17480eb000e06ea8fbd1f71d3147fe2af850ea3ef47b473a91e71d82479476b83a90c3a010427d91f71db61e6431f81db23fe1d849028875103a231448d83c10cce111437a86a70d7a3b72902cec103b618fc901c19f03714806415884ea3ff076c31f819f1282207443a81b8a3fb39a4317872923f947de0d286290366013c76691f723eb47d473451f78c5206940d9804f1cd23b348fb91fda3f247ee1068ea8a3f31a5435c51f79d9a39a439291f5844a3b728f9c19f23da39d48f38ec101b21cec155827511222074462894123ca3b5c1d4861d008213ec3ae83bf0f2a1e641fa8edb0e5e1a0a8f6c1a500a647b476e862f036547c643b889392be224a8f7c2331da947b68f681731cd147b61128ecc890b14c4170447f890a162423f51eba37a05ea8f4c55d119316e4286483d907a253446451e7a3ca3b5c8f4802f00a639d414482971d723b8476681a301b21cec27d80f123ce21228f4d1e51dae06940d9829505120a5c307862f1cea3ae47708ecd1dba036427d81a30e761f5c3af894123cf20744488277063a0c64754822d1da947960d280570c6a06ca8f1c69f015607f28f0c04f02f51b0641289150bd91af635e85f10d81477e0d08061037547764b8886096c70bd417582f716c52dc617782f916e1476e02f863f0375476605585a0a3af1d14312876ea3ab1dd43d191d3872a47464a9895511791a1649d88d28d071a142f78682a39f075c0e58e88a39b171426784390951472e2e391aca393408c225901ea38f067c0ce81a11fe547168e287090e0e44d28e2d0d90e06436a8e1c6990de547063e887cf0c1905968cd818b02ca00b2216c63f0379109e216852d084d1a6634c86970b4146fe2b48150a37b05740af802ca3772414337c96511d519b633785dd0cd946e64b28904a36f10c422a51b5888212ba8d9c5c90a8a1fc42d0451f8a4a147c3f551b18b8e0f9c21c84cd095146be2e284d3235b0f9c25651ab87ce171426984a8a35310e423d51a78b921e3c3e687fb234b092419c51a39d263ab40ed8eb2a34321844b88854a33f1fac472c867121a25e219ac8c712be2392199c3350b3e0cca8cec63b0d1a1b328cdc12102c6062a8ccc3a9098a130c1de51978ab20bc43d0519586a2173a8c9c6fd0df245728c8c5bd0a9216942e945cf822a060a051c5530b9d027e04f80a30b41) (ReplayFast.packedGroup 6 0x103e1f0840e926f1c444a98955126d4b360d2829e9d3f0a7c74f82a0a5530d543ba82f50b86043c2ac92cd255120a6008890110514b4e1b892d2a4eb170c93a525f821e04da2e7c5c306ba173a74fc05303653a361f3925e91e3243447848df9dca3a340e88e9e827725c446f41338276146409952dba45624d296cc13724da22f2929c4f124a522562788894a5af23041cb4939927624e296ac65f0f454b4e13c894aa5a322e41ca51a3a0b607c48d152cf80f610aa966c9711172253c42a83950f4607bc09c52cb89aa472a964c111056e077409c4e698f8a1dd496149638b8639a24a5c30712950b6e16d89629aa30d3408783911aa247ba963d1f911754abe3e692aea58b0dc40b391a725754b0e1ad919f8b82467a953c559254d4b0694a87a0a437170490d52bf84860b6295ec105005949960859264a577172c093816703154ae62a0853f05b94ad63c785c925694ade21c85a0a56b0dc43e692ad0ff54ace1da83e10cba1022958c2a5057e0a8a957c16124714ab63708818a55702d40bd52818b7a16a43df9280a55321844b781830b021faa158c2b1054218cc14e52a7826e18e43d042db92ca254216cc2d90a860b6a8cfd19f03054a962c5858d066d4a8e27487550a014a861a08390a53f1dd41a7921aa53b060c6a88394a53735341c9529984f20c1c15052978dee1f6294ac66f12a14a4e3ba8ee09dab16f42a885a91da947a627891e8915f2594457529189d20edc27e528f808a02da44dc97111354a364a887a0a51748ac4a748f392e223cc29352898f121e3430648c989e22322943c5812449230e3a587a09183230c4604edf92160d0476f528592ee238e49d88e2a4cf170c1ae9266a50716f43bc87c706b24a063f5922d0ba549fe32e86a722b9488e8e09222a4fb0db4754527b89ea1682911c36d066e0ce41429222a4f3027c01652778f7e4892933c7bf24ce173a921c8b9117e25c448688611216490c0c15275a43e043c487818310d3230c434527384f21e1c1b682dca4e30ad444ec955113949be483926d92aa2162935c7850f021832934c5b524a9499e4729224a4cb03ec0164e699cd2060a76fcedf0721498e4b289630fbd498645c88bf12e22434430890b030615d42e9521786a6485c9134d4d9a9a25ba92fc6df094d48de91b8860a4bb1f2c3e4860ca4b713d43e48748a3ff13c48ff486790ce3b7c1c952598b921f341bb87faa4af13c42db850ca4ab13c4286525387861422928c11523dd493e2d485bd1172240c4b083930baa1c1c3ef524d8c461ae2925c42f090549262788508a48f24344855245a34204da04ac10f23dd024e04980130129490e28c85d2a4831b9c376860ca47f1d8c3b4860ca47b09e4199523b8f8a0d043ee523984f20cda76bc5c11dad48de4b889029daf174c481897110c225bc76b520b8b82482a91ac36d066d3b762a684e91db90ac60bd82b10539228646188a0a46746441c8923192163b7e48688be91d73b7c475522f8f7e4644912922d920648ae4b8896ea4531e1c093827906120b72913c5c10efe0d4c3f552258b821dfc1ae87eaa44707e4306522183860b8a90fc5530ba5486e3f5921792de25c445c8390a4270d542e1920b8b52245477089630a2e259448285d281fb03f407a802ca3fb0f9c21551fb9d721f728fcc96512c547be2e1834d02b2060a8dcc8f1121a25ac3ee48ed92aa23b2770c5c10f7e24543f589631dbf25944b94edd8a0204dc475896510ad3b5e0c185250fd53b563ee85d31d7346e44b14eb186e23aa613c82dc9d3324344334e878f4239be485890d12b139a61c88d5190c235364b888b89297047c3c782dc922b1efc3ee48978aba16e428548958b6e0f0c285488585ee156409c4883810a21d643a895d1065193e327864d0a891ee60d3864f1295003e0038e87001e3ac231cc959085b243442e43dd8c4619fa0cec6250cfd01de0d4921a801f47ec76a8e691d723b5c7348eb907ba3b8439d80071d0e187c8fd8ed5033a35346a891ef1d52221474c81a7046e08d42168edf1cde026c0fa8883129a225448a827304ee0a9c154800f1d8217b410586390c763b740e48edb242e01dc03a87ad0f721512442d1ef1d5239a475c83dd1dc21cec0038e8723f63b540ce82b304e6225c497887b110a47e4737823d1dbe1a34320920aa3f3026c03091fd03e947be7348eb907ba3b8439d80071d0e47ec76a819d045e08ac1188e6f1d323b7c15980610c8209cc8f881be87bb001c74383dd0c1e186c30b8edd1db61c948fc9212885b08ac11b91ef1d510f761ee842d1db93b5e18c8ecc885b001c76b8e8687bb0f7490f8edb085a3b320d7c19d035d10b68fd8ed51cd23ae40038e87033a081c754822f045639bc74c8061056607442169215035d487e392921d874e09b2905c1bf000a07d28fdcecd23f6482c75451fb800e3a1c1168eb1a3f63ac290dc0a103f906e615686410371486605485a0a42f1c94311864b0cfd4846426892f10dd06e60ce81cd0371482e00382071d0d47f62f181be9cd3001c7438e691dba3b5e1108ecc9cd3482c76b81611cd13b5e90580071d0e0cc49084e699a9a354476b920f23fa39a2466c901119947f60038e87043e3b3276bd2130d2a47f40038e87033a08ac118822f1d323b7c737864100c21ca435d860f0c5a188c76b8edb0086)) (q (ReplayFast.packedGroup 6 0x1d2c28883b508224d6c205538f8b36120a3b3c04b011d0f262ae8767079249229c6c78f06fa1fea9c5c07b08514e2605c818a9187230c92a532d82b24cb29c3c067011d4e164ba811110a54e0e3df87e8a70315740848894a6ff14943d0537d8096011423f537b88f64de602883daa6ef10ec30653758f1609f43a4485d876a21729b9c5810fd54dc60fb8338a6df027c05b536da3ba48ac943d2870b9d4dae21f86d7094d4da60508332a6cf1b5c30653658f7e1dd43f45363a44a4a2c8cb536182ce062a9afc047011d4cd62fd876e8247048c99a535d81664d4231cd34f0c72465a46ec54d09d2043c2e18779232e253c4a888f30cde0f7c46e84fca68f0d749a39224a6b7148c3cc8138a6b31f1c9abc7750fd54bce3a592f289471a642518442a5bf0bc496f535587ce12a29a9c3b723754d4621e847ca69f04441788138a69b1dd49405301a6021f629a5c62b0d714d2621d85a092ab04a44aa534792f23a640c353458dc612aa8ddc5a50eaa46448dd84fca45b48b42e953438cde24142e9534189fe19bc48285d0a67f04243b7533d824200b299dc77526731efc3f553378aa6175a8d3d1a708514cd613d80e2a66718c41ec5331a52a13f2997c439094d4a362a687550b5a140476e866f0a4a4a32996c7c706ae467a1fcc7790a9a13a43aa85ad232e253c4a888f30cde0fe427e532b8b4a1d54994c5d123761402993c12101c54c96288840305494c8e41488faa6430ff447952c98c4e0f62941d2c90f394986480926125060ed43a585109093206c424530f8d3607f2971c755232d4b262908408a50719743d2526191a2240432e84090a421e8a921d201111d476e2188496a39f09e416c51a78a7e1eea746c05507b12dc63b887ba92e31a8c240445f88be168240fc03301ce021440f883492cb0f9c21140a385da028a4afc0470096142a4aec12912af01b42a24955824600b24a9c6a708a5253617692c88b7f16fc987493f8b7a498249dc5bd248505962e58164926705644ab492f82b24b8a494c5512505249e1b691a6924b1354746491785ea2dc2489c1d5239d0e7e0d1839e921b07748ed41858b8606120dbc19f036d175e2de85d684eb068c13a4273834609ca13bc1a304ed09c60d182708377067c0dd41bf833e06fa0fac1a103e90ef61d483bc877f0ea41df43c187520f0224cc5bf09311406274850089fb13a427e45d58b7a17523f5c5c10fd506062e18180830f170c0c347ed8b821fb23f4c5c10fd112762df849c892f16fc24b449b8b7e126a411c90d104500464a68010906f253441b48a7929a229a47cc95f11f1207e4af881e918f257c463484b92be212a436c95f10d924464af892691b724ec46d485392aa214a480c95512a51cfe4b2873e91eb259447a48d792ca235a444c965111123de4b888f6915b25c445648b7916e24ca47fc8b71249233e45b88ce91cf240447348459202211241cc9011071045e4978116916b24bc45a48a9925e22a2426c92f109917b64ae85ec9037257440d48fd92ba24a241fc95d107d1cfe49f873e8bdb24442f648fb922e17b247cc9130bd9160e47f858291ef23ec2c148f591fa160a293c8f90a4d214e47a8526904723dc293411790a6045a008c82300214c7e3ba92c38f8e0564961531d8c7e06f60cf81bca63704540c1c5c303054c662a985d18b7a1742929c55d0b6e494a3f7c5c10fdd465e3bc9196a32b170c8ca51ad89aa46b244bc4f1112d25160208944a36b171c8da43db875e0f6a3a4c4f50e91038e27b80e2836706940d941c9834e0722288c4f10a21142e278850a8a1f13c428744438766110a1ebc3af07ad0f661d783d88953171c25443f387620fca0fec1a903f912ae2e384aa894f171c25344ad8b8e12b2257c5c7095d1fee2e487fa850f06ac14352bb86de4aea92dc78924b548160d49204a3c706a48f1519b8b96466a98bc04b01194c562b3867b0f754c4e09383790317172c0c5450d8abe16e427881090a194c461f48544a61f06042bf8498a61b10c4229450d8ed61432051c1110aa616f409c926f0145217e2a9885f23214c2e21c848090bf217c4875309808a0232983c6250ede17ec33f41338cc604ca982c5c707ce1512981c7e30f7e20543ee867b26031d2c3dd527383ba3fe290fc8af10c5242e03d88dd876a1092469c4fb1c212176329842290b7243446e485991e225aa284c313023e49ca206c5bd243e242c483890d12aa256442c92dc826713c403f855905f204cc29285210272216c42e893b121a234c4ac840d0f4a0ed43a58508a5bb156417c807f0cc64b722e9c5bd0ba54bfe17787790f4139a616d87dc92af043c734413389e2156417c866325fa1e8c291895712b224ec48688d310ba103409983b501ca142a97ec55905f201fc33181390c721e8a97dc5b3099e11ea97cc5c3021e060a97bd1d1071d4bd66a68394a5e7039492a48618a322182978c8b9072523464aa88d0a5df155c09c52ed90b2255445e8390a5bb4b7409c51ad8dc646b294fc5c10f8e4a7a4b7c9710b8225bc3f552eb9cde1e8a974c7b90a894b9e3e385c106b21dfc3f54ed79dae4b9628c8517233d492e351924aa5c715443e3835b1dad4b8617792df8ef21e8a8d6c5cb01a646b227fc4e909fd4a762e1929c90c3170c1ca88b9117a25c44aa886112a6060c96ec5250f45) (q (ReplayFast.packedGroup 6 0x2f32a74c35d06b22f7aa73c05f299953961ab8cc6a9c71eec40954e1870208cc16f54df8b92171440a54dd8b8e172ca6054db82e60a72a6cc38707123872a6bc6ff0c7619a2a6ac0612999534e03081b6977730ec5dd94d186aa3122a67c06103751c4e32285c70b921a3c38986f2a99b19040dd54cb813a0352a64c0610c7e06eaa63c30505c1531614a817aa987164c2c2817aa9830274a5954bf8baa175c2b88515093152f62a49404a46f48dc0c353b18b4e4ec2a5dca9b15962b0c55a8ac1245e2b22a5cc1bb296f19a4a5ac8ff10fd52ce03380d4a96352c47108dfd03c6369215dc11506ba4fdc15d54b1a962382c0f38da0a963077c0f68db4a95f0a7c283829c907b00f41de883d016152b61f084b909311b6e36d83ed094d52ae2db843909a21ad41e7847aa9531074313804b07b5469e2b391a6a94f153c25c85d0a8e7153ca3953a78a9e175a4bbc5550cba4f0a471c4bd0d92238c3f485170a4217449d3849691c725dc4bc88e3248e125c28a85d0a94b3cd480c822321cd479e39d91e6a94744c486b8705225d528634a862f0d75527e080850aa93b52748178fff03b23a22a4ed49d039a079474d549d9d86073c83254758aa251d42eb548392722422a3ad47512113a4e74981e303ae07bc73b4e93a90607a40e88e92a907520c73d549ba04e087c7a15499a93240e47ae821521c95266a4c8f3d04263c22a4cc21f04324082a4bc2a501ba0a1aa43d497290e3c841058f02a90f0844a4354979ebe40ec10490baa21f443c106821f2021443e79582071e153d1e8838f47044a443aa4ac21122ad524ea499495218208347b45495841e08947915493a28a42cc1088f56a92311c4271548f82860232a46d48d291e410c10d9032a91f084c10b9144a91b406c877822121bd522e31781b2a6531524994548985de4baaa43c2232011521627d90a6a86f50dc3d1548383ba3fd2975c5510cbe4bac2e954819526130c545547f8b4e1742067c5a709861742064c0cf019200b2a3ec0530a2151ee02980570a1551e62dc9248a86704543bc855106ba50cca0ad4150ba551de0b0817a909300cc97c81870af6055c0aa805d10a603c41d58848a5e7240493692f2a8eb24e438654738b521742a38c559026d4bce2ac919725e604daa37c58b0b1a0ce2461c7790ab24e8c0ac8865248a240407288c2a8db139444a84e2a8d711040165469895a12ac2a0859d031522562ae8894a8cf0134028850a929307f48f18948a8cb1f143ee54638aa6174aa30c7c72851517e2cd847aa8bb18c430654018a621504214531ba8024c6a9a1c77f25014c9e2d2934282c7058c993545b8f420b6c3f04e879d0e174aa2cc669010a515e41c8922a8ab12d4218849aa67b049499e4b958a9615545ca5453a7b21e8a960c7552581514635387c50fbd513e03d8424a5834b0427e5245822a491498d544d8ef250c2a25c6af0fbd5116a22944d2896425410f8f1aa89b07fc10a82131e41512e10382091e695116a2290191dfe08348025445a88a3bf410c9008a89307fc10b82132175511e103820b21cd511610182011e05510e8758f43041a427a324c5510c91510602a88b0a87f15cc2e946498a9615645d346478c92191c2a2543d8efe50a6a1485d0a8771dd43bc8ae09a63044409b4caf995e305c1ae8d30a873491c2e854379cde1742a1ac7750ef232d29cec755273950ce2ba8573233d50c62a587550b5a4e72a17d19725164b9a938c77f24e225d2a16c3e709aa10aaa15c351022a24fc1c853f182c24faa1e5d3f10ba5041e1e58107112d503ea078422a85325bc48154278eaa1e82a12c5670cf6108aa11d1f90fb95086052802ca83f034c257541d8d2a477aa0dc78706163aa413c87bb05420a7c02994198c5206caa0bd191282b4db4481541389a212aaa08c06b2611503e02588b0a81b0ecc2d0540b853a1f3ca04c6330edd501e9718e6f232150162d285d0a8071b7c2535401a46e464231cc7550c714ffe2a1818aa7fb07dc0e0802ca7d34fa401653fba3224fe61ab81591206477498d4ea98a6214bc1b18ea88b9f465c9b1894f0b0247742e753f7913e227474c93f592ea4a1a9f9c15906b61f1c76b53f19cde465a9f7c8fb119a0ef29f6c01527d14fae3e68336a7d316ec05991eaa7cf1efc3ba87d90f3a1bdc3f453e585f2197c3d253e383f20ce29f0c5bb0b414e663de92388dd705649cc46e58dd61b9430653df87e61512996c11526594f764b087d8a7b71f1447b53d9904625629ebc11524ee1dfc4298974a7ab0fbc06891cca7a721a44ad53d1a48e174a9e7c9010f414f363e687faa7970f640bd53c987ce129a9e3c5b724ae142c3a583b525054f162be8458a78724044689282a6b71a9c9ad8452a78302d401653bf8b3a12029dec63107b54d0e9a18500a7770f6c3168480a773062c9dbc0c7019a00b29dac4d108724d128d4c4d123514ece1b887faa76348dc2e853af850a1d229d6c52d0a8205429d5c63511614ea614e91d705494e9e4718908a74b12d48ed53a386ae056498d53a187ce138a24ed22b02761efc36487e90a4212729cfc91b11fa1b2a9ced2c10a014e6e36187e8a7330d6c97c43d980a20f6242cc8590fb14e5e2e081110efe208c4bc87e8a50b125c94287e8a72b027405b539391a2102a9c8c45926b715f43ec44118aae) (ReplayFast.packedGroup 6 0x34f61d38d3c9a8f076c0e681d91c9236b4a998d489a7b0ac46c24bbb85620e9c6c283a71a8e0d2415885c70b2616442e58bbb046e08d411583391b0237dc5718d5906b62fcc399848d1bd92eee1d38bbb0b960ac45504bbb874e0d24158853b0b8a14f42c2852b06b6363491c82e105c632fc1728bbb06120c1c144828b051a330c5be92550eea043c65e85a510be4bac03d8d3d198136361ae8ace9adb0d6c1ae8acc9abb2bd41ab8ae09aaf07640e681db1aae36f4a998e569a8f0e9c2c98591069207cc19c853b0a7a53d45dd8d8d05c20b8c18482891b4a09746ae8d471b5253741048d6c9abb081c107820d1b723574a7e94dd1a7536960f985c90b8a3694103820f1b721c5c40b4da59b9236a46f981d10e2638da6c6c2b10b2616441a481f30672171c2e58237046a163c571831b1c8209b46c2835b17e612343998e329b0b17245834d598b8e172c1ad8bf30d922fe22c7cd85040e083c1068d7d1b1a553c6ac42cb9ade0b2c715438b851e0cda165c2251c990ac6158945d059654941c185c50a7a172c295858f29b2548c6d2819b29e254540a88279064e0114a6e950b04ae07242f785f92a2206cc05986bf07153696165858f29b20ac41c1952f2a26545c19394e305220e2ea8e8df31b4a0e2c6d05523856254942c9853d04fe05cc071545d8b2616446e7c1ab03520cea15dc77f0575163e16583830b8a14f42e5852b033653c40a89525008a0b2c158838304da373c0d582810e521c7c39787332a420a442c78df32a45163e2c785390a761614050822b03f202dc328847b075e51726f9cdf31bc6082c71f4df3840e08846f955239b5236e4a91820f045a3672486c19f1219351e6a38da9039e37226e7c5930b22354a6ccc5930b220a246a9d52d066d34f63978d3b9a7a36646da81dd1a7534f66e78d3d03a2354a6e7c1cf03d2373aa9cc4071575543e035808c9b87370ca8755278b26164419b823f0675382670482131c650b2ea9e83130595538649f83949c430d145644ddf835207f4301802c9a8307fc6d442b18b9617241c18ddf07020ac418382cb870654e2158c3832a4a350471094e105620b2c90294e30522549ca8ece3f1c02085c6d442b18b9617241c18ddf0702549429d853d05be069c0b985930b0a0ac2a8ac5930b0a53c415842cb9c4235042e585c90706377c1c085c50a7a14ac16594f103360544a8a82572a4e545c6f18e3f040a3802a8bc71529bd5386a929541070617242e288132a4a1ebc712c173054938861c18e210e5e537a710c3832a2e14ec6ef8383046614e411d865129c206ac7108ddf0b920e0c116858f0b2208ec35095250b8a1614409951d247e00a400d83af08f602da710c3832a41387614895209a83172c2e483831bbe0e04a928e1d1a820b2c710954129e20a72710d4b1009e06cc31994e29a83172c2e483831bbe0e0429d853d05be540c6a095330522538a70ec3831bbe5384119826d07061cbca9082911b8b371470e8db5039a373a70ec1db03ce36626e2cdc51c4207446d24ddf870614ec29e95451c3a54eca6c9553070a53d4170822b04da377c394820f1c49554ea6c9525070614f42958e1f2a7253c413681510e5e0114a718e4903ce548caa8c633036554ee70e95252a765536aa68e4d240a379c1038dad2a9f013ca45554d841e08846f38dad2a9702840fe804f2a9317c40d9553b870654eca7a4e1daa8a0e0c2e285cb1c5653d41308e011c3a0c1c0cd4e1d870614ec29e8e1d05ba09b43978e3729c6079c1488da8aa7f380c10d82012a7d551e2a49414aa8b0e0c5dd95271c55484690880eaaa4f0cfc55b54d9a9b2549aaa1d23f0f75550631486d2aa7f39349028de6aa7b0e0c2e485c5102554ee18395398b8a172c0cd4d65aa7235946b682131ab954e6a9c8da1043236a2a9cc215043e3802a9bc5c50b9605240cd553582b24be2a99c6292a61538e29d85c90b8a14aca715531809206caa97c5910b26091c19d552d845a0ceaa70c53b0b9214f42e594e0aa5723f448d552986aa0d3c5f155279c06387c1c58e2aaa4b0e0ca7955239b5a0e146d255218a7617242e2852b1026205439787baaa3f1cc4136551d8b9217143998814aa2f17242e28729102953f6392826c9bfb123457d4dc39b86354c0f08db49b87078ca7e4d41aa2e37f46a081d91b85546e21887bf11c5350e6a1951b1b4207946a0551b83d6077c69d4d439bfa36940f08d42aa3310840485517aa2e074c0ea8d42aa2f37140f58d3caa2b5374a7955138e32537aa88c5fd038a00b2a87cda11a8207a4705550d8c960722391c5390a56192c39184250d01542e035806704ad5426559834d15e953d62e485cb29ea5424a7494e5a9ca2ffaa84d4f50b92172c5e88c9f2a0f0d6c64355058bc209d2a81d5031bfa36840e68dc2aa07540c6cc81df1b89540e0e981cb1b49540632594ff80d60722a7ec1ef1a75531e29d853d298d4676246919ca473164c2c892389c330c7470c54fb8e4e3822a7cc05d01094cb63bf932ca42b4854a6a54d9a9b238041c28dfca9ef16a49f954f58b9653d45e7c35506a60d3c5e754f58b92172ca7a8c91069a2f72a7ac5c90b960d2c1a88beca9e7164c2c2817b29e317142e594ef81fe066aa75c5a527e52eee2e485cb177617242e594eb177a53b61ad8c52a9d717242e5834d069e)))) (q (q (ReplayFast.packedGroup 6 0x496aa2ec22d04560b82a28c27f28713d0e7a184fb1de1511e2f885f90d0150e608c80e2a03b438480e822121e9509608e8078a80b06ac0d382dea7cb438487584fb1f8d3f6e7ed913f09f645225eec34d17b94f6e033935d808a02429a9c375255a4f329a7c4c3096e2ca29a3c4e90b5623d23cfc79f0a2e1e92998c6e327914cae2d5854b0cba0edc994d3310f494bee0ac93da90b3152c42c52df854a0a743a2828693eb27d44fb802ca55f0d341a88acca4b7040446452398dc6472a8fbc33f04ca0e3a770c7750b561d5477051e18b5e0edc96051bb83ee02da8ccc74b211716d484551838b6a1d2c3aa8b3b2117156c0849254a0971b2425b870c97bb0d2c1a78bdc9dcb1de4a444eb1a38a528a754c54f26a53a4e2ac93e49caf04549a34e4f834e5442726c35329d120be312882e9c8b011ca474e418b4a4ca271bc1ff288d38ce2a491ba9c5f156496f4e278ab24d3a39fc4ed0e7d37362e48dcc8fc318c43f04e1f8f7e489a5cac559172938761828ea89c3316ec9ae4e0f86e24aba492c5c9124930ce2ad8c329c171f1c1a793569c130a0492d4e038f7e0d5476b4e0190ce06126fbc4ad09560fbca3544a389e247da053c5a1014e128a6f9c78f1d6137b6036841307e5379e152829d0e8a1dba6f1c3af0b723766084850a9ba710c4a564dcd89e60ec42b587830a8937261a094509b8b44647a48451222536f62a9854d14c136e62a187ba9b5f36bc52d86ab14f136d6a1c896a9b67157ca3c4daf8d5e1aa452b4dad92e647e43ec4d818b7236026d4c3af07664bea6acc55b0b62492246fcd5911be07740f490029b4b0ebc6c04da18fa6168242cc75510b136768c090f70df6460a6accee52116073c82549139d2635644898fff03c23a6a6ccc35b1b1b1fac6c4c525030536160d694870442443a195c32b0b4135063c78d409b031584a4f4d7d91b624226b7c569084935667498eb32042073c82d4d57875e0ec4a124d4b8abe35262dc850a9a8f15ac27983b10f0e350608f85449a77049c1704c9585ee51c242cc5ad10b21402633c4d512c931661488332986716c428547e18a0e0f6a3edc7db0ae61f825ddc6a90e19230e2a8932a8e270d5c17888c28db315cc2c092748d7721a44bd87ec8a730f6c23d43dd85960e746b287231a7a34ec5dd920524720f7435d853918661af46d087231aca171c2e2844508e211dc36c8e070c42010c0d78871119a46641de84bb18cd14e6165839d07ba1c8c6b28d3d240a34ec91c8c950d761a5429c85c90b8a172c29587210e4e2024a7d8e0b1a8e11dc2118c591c0d1aee6b287231a7a34ec5dd86951a92084c35d87210e4e202436c8d4b1c6e14e42e485c50b9614ac2118c591c5d1aee3918d3d0d2a35942e385c91866350472087130de61aec71b4d499aca1c8c69e8d3b17761a542e385c91a9230cc6a08dbd0e261bcc6da86bb8bde1c2435d84710db135263918d3d0d2a3594390872710121b646a48d4b8c5a352a6a4cdb50a7217242e285cb0a56108c6d78c5987fe317c5df8c5b18b250cc6154d478d7e350e0b9862b054935063918d650b8e1714619870129221b62619c5c90b9630cc5e3835d18fd34f669e8d411bc6084c6ce4d418402350269ece011b42081c6ec4d3b86ca481264ac3a507390f761ce82cb07ba0e94a814c4d85160cda5fac6250f5e1a021eec39d0596359439183dd060a350ca58836929ba1c4c91c920504b10f7616587231aca0e745fa8dc31a86192c18881c907ba2fde009801d016d2fd61ce82cb008a01aca80808d061e52c2391d51d0e46084c1108e0e8e47368410d8db887bb192c31183dd08ee1c8a1cec2b10b922c1c1ce8acf0b8a2bfc2e58aa128662c0c2868afd245e2c124a3c0510c5a251a1cec2cb073a35945fb8e011b42081c1108dd917ea383a5fbc2cb073a35945fb8da90402086c6ce8bf51b712fde165839d1aca084c0ff951d1bc62fd6902836d24712eee6d68e2b0426380a36cce091b65163e36e86d90c1916162468c94873b06941ce858f05120a542c281b30be217d4a9b853d0b26038c5dd80a129852eee2c985910a7214f401681fd066e549c12280788b0b16142c782950b2647821cec39d0b1f163c0d986330c52538a2c7c04f00a6530a1cec5930b2217242e2828906760e746a4839929e90e762c882890b260cec2e485c50b960e041ccc30910250b2e62682cb047608cc15885cb0b1e39046e98bbb0732389c6ab839d17790e6611d822d1bee0ac42e583991b320a2470c8bde97770b2c1ce8d3a8b1f0b2c1ce82cb047208b415885c70b96163c69d8bf3091a172c2e282b11a762fdc62691e51a7a2eec2c2852b033653c4a79850b009e2fd40d98549280a18cc481922b17fa4cec5fd83132a4134ee69e82cb0b8a0ac457f8d3b1a8e0db45714d47a7e616a45824d3b989a0b2c11685930b2217242e583810676366470e4c4d85960e74a6f82cb045a31343948df28b1f163c6c04c4d859608b411d82b11a8e08e411985c71b3a36a46be820f1b7209b439587251b6612346268d3b2a6e37126a3ce411bee081c6de42cb85620e9c2e38afb05962eec1d38d49045e36241188e4f091a3914395826c85972eec6a38e1f1c56393416582212a9a36646d64d4785620e9c5dd8d49045637346a38ab89a9338ac2c985911bce0ce4aa6820d1add) (ReplayFast.packedGroup 6 0x4240728aed1266558e1ad8b42926716bc2ac956312661f140ac85c31a5e11244319534a86b0b941829435273a32b2ab1cce119b24cec47592a287970f2c555956307962ea45489581100a0bc42ac81150ef234dc1ae93f727ea0ae4480926d1c5e55f409c5581900a0bc408a8779088a2d0c1ae92770f7e25d49b1889d0e961d5415a826f05462ccc201c5b923d2100aabfc62b0edd4fd643293f4aafb077463b557b85e21de4480889d232e0ad43a5826f054155e61f784aeaac70f2cab18aaaaaeb16e42d055638796558c548556f900a2ec2961c7752585558e1e58ba92ade558aab8c6630b560edc994556f95b255bc4998805168555be222956715d9558e65984452ace2014aaeccdf021e4c7c69b549f8f7e1e84aae8950a64b16bcab54c25814a096a5f2c0d100590f2e5f28ba90796309453f8551264a51fc25f8aa2a64b241c4808e2f1546198c54d4c25900a30942a885a724721744992949ea8c316e42885239897e2a22612c8052a5a241c48091971c5e169c2a894150e960bc408a8551120e49b409c87790b7a3094274875510a60ff46914c25888a30942dc957487972f945d4923914fe2ac42a885a707961d2c3aa91e9155148e691c9461152d527e2a885a7100a50545db5461a47215442d388050ba64c96481922b24ee2a6291cc5510b4e54b4a0a89071202465c3a591e9184a1d548ddc805169d30964028b3a9707519c8dd492f8b4e557c4978b8297db135491c4be597525184ab18be5153a309455884450b720c14992874b2ade2fb2612c4452ace2a7a5f6c4452ace2fb4a4f880518492fb64028becaac72f948f4874b088a2a74ab388052ac62a7c558956f8f8e4e62ab1c4452ace2fb4a4f8c24a8c32ea45f28551088a55c4ab195672ade55dc3ba85a7151251845425577900a2a62ab7c4450b720c14992874b2ace15442d3952d120e2404ab7877527e655dc3d0556f8b4e201458b840d159512162978484aac7169cab793f3159a16e4222816102f655e41ec85110eea15442d395650ba2241c480874b2ac54da69b480b6aaf311143b69575874a4c92ab8cbe523d255c44029575088a559c2d393f3150a1dd42a8874b0b4e174c48389010f424fcc22295672aef0be455b55758b4e15442e9890523f21114ab38af5169e55ae3e2956aaae70574091557197ca47a43a585510b4e174c48389012ade1dd4ab1556f900a2b82ab6c4d50e6955a61db8ca6aacb12fc5684be597ca5592a4fc7c527330d0c76a4c19a93e432260bc35b26b12f969cc84452ace20142d385510ba624148fc956918322f943e38c172ad70d0ca2555698b4e2cec9f98aeaaacf0c141b19560a73320149cc88050b4e15442e9890523f22accaa28ab097132e244978bb6a7334e642d38305088a0e845a793f315e655860b08279254a0ccc14e817b2a9b0284ab053998b4e15442e9890523f21d54aa686af2a8a2bd43ec816106c64e62aa2c7552a89557e3aa955eaacb5594402943aaacb2b5cab28adea663135499855658b4e15442e9890712021d54ab1c7a115060be455a5561809e02da5d4cba9031e2c02aa2c7bf2a894e8621493a1084d2ea65d48b00aabf1efc2a885a70ba62414aaed1f92a8954be2d384bf2a5d2ea60ca8ba8a68f01ac0484449a3f219bc2d7854b0eaa13f4224934697532ea45564e878eea3a1a5d4cba91679556e19982bf04a9556637887fb0b36555e25584af07ce139aaaac17b0f9a058427885c90b72168434f8443016e519c378852f2799549e2d086992a4d47662e487cd23b20ce2aa9c6af0fb5549e378844298db4b745884ba9aa4e2d1c2a885af0ba62414483866f24da554c072810925462ea492f82f918d955362d785510ba613a471987552a99554e3ca9555101e111418285b924aa1d2c2d785510ba624148fc95530f8a551635787d8a4ab551492a5555966a16bc2a885d30f2a13a471987552a9a203caa9ce0f15dd553648291f91206170c2d781590f8a23dc224c4490fb1549e5a385af0aa2174c4838901120647742228a932a4e2b6ca03919727462cd43a58aef0b72042428881610f9a0d9c0bd833900a246eaaa2c55d2649100e2018510aa7b069414e553b897e2c42a9bc56124b554be202845caa5b169ca315527969250cc56d5461897e0d6ca305525a4be49bca31552384ce2b22a8ec2db0f3d4cae3aa932aaa2f09941ca52c3821e4b0a648c65d0cbe2aea5eec351069a32425e7cbcf17ba2fb2a8ac3411aa1544e1c79511a58e1f6aa81d2c7072547f62b184d323f954062ed9140a53b099c54051d586aa25bc28c91d490c305641a68861253953f692087faa9eb477491594f4a48b0d544b18581243548960888137248a21542c0922b244953ee19f8d50a53b05641a6929c9fdf46247f784fb22f54f162b993c492df1dd41aa8395253a22e42c0896ea9eb0d54a79d3570b024be2a78c5db22ad46861a6810f2a6a468444254e9a3ba48ac0c2858126ad538e1b691ce9bb316d42ad8dd8a9bf156417b87a2a9b3176c88a4e0182b20d3419f8e00a9870b6c3ec54b1a04638dc84e54a38ef21dd464f510d9f463e141038f90a147428c860910d063a4512851d4a321760c6485154a3863e0c6c884549fa15a1e648665491876213cc2a2548f8d561c32994c54b2651522611b82330ff551ae6c085612666)) (q (ReplayFast.packedGroup 6 0x566a686c5af06aa0d2417b815f1a1a058413c8e0f066e0d143de86af0fbe25b463c88c12b6709841cb4d0d8b5e0d341a482f70f2a34341a2878f0d5e56a43de87df12da23041cb82611881207e152862b1bcd0ff61fe881eab631d543ee55a58b5e0d14ad255a3821e56c46a8839112c6337c45d85752b4556c61a294fb19bd282e9548c771416567a931c8bb0b02498aad2c3912b4a258aad7c17d033556b62ce817aab571db446455a9a55a1feaad3c15f15fd569645d95a38b021abc93155a1905221f2acfc2f7021e15642e1877506aa1efc3f591db12ea25e44a788551d321e8444281370eaa2122a79c3f10ca1476e8ee922b29e523de218813b11ee146c8ed4d0d9a1a32fc1aa8ce09a1b0d341ad8d0cab3b2e341a68b84ab37167c0bd43eb92aa0faaaccc2f72a29057e0ca815eab2f193c0e45595a09244d40e690889b43181c30183b31b41564e2fa85fd0cf9564608f82e08893170c0ac87c508914eae02b93aaab1f17c42fc867eab1b0fbc016558ba7ee0d7415a55898f42253c8ee922b26e64be2ab3c4fb1f89525ea4b829ea86b17c42f987d2a7a701440bd53cb8b7214448f4943527954cce2dc810924a9057e0cc815ea59345948818213209d4a562ad9269266630ca697d13b21ba1c1489b4cd982e216821f5c3eb094531ae34a81fc8b9f2ebc69b85cf196511760d58283038d115e22b857108b93136626835b06ae32d2626cce106ba322a0afc15f16812dde8cb8b69a7a64e8a0afc19902bd19265b482f905e230ba0afcb772b16057a20bc4172591057e0cc815e8797152c951415f96ee057c1e586a701ca16bc0b68c6b0f7a1f143248cd90736313266cc5af01ca1a9c63587c50c921ef40b686f5088a336494a8d2f0d7a44ea697ce0f1a5d4a563ca880e99b30a4c1d083368c93192466c8b8518824a8c94a8e9298d721643ec8ba718d6259c4808e92aabf05843e6833896ef04240af43cb870605f41e54b6996d20bbc5bb555d8a5e14c416e52a785e24a9a6b6c7430fa535766b68d5c9b5b019c0464c498f7e36b20afc19902bd304e2f886010edd0b3e3e287bf1891057e1d282cf070605f422386a702be304c22286bd2aba559c697958b227555760af958b070605f422386a7059e111460986bd29864592167c3a50f2a057c609838302fa111c40783a1074e0b3a18dd5730f1e255401681c105c10b3e3ca8445059e1a9c18d93f123ae5624561431b8f2a111416786a72aba0c6cac6955f2752526432f8ac2aabf1e5422282cf052218cc3b787c90e821fec12186f105b2138c9a78f472abe455c18c916cab1b02842c181fd009e17c46f3558b8eaa2ccaac4c65f04c643f2ac3c0450b054bee318805111610b3e97d957e82bf06640af42cd859e0b342a2556f86b63102aafcb8505e2322a9eec7c517524f726d6cdad267546ee29585a082bf0e943ca8c13101e0e0c0be8447088a0e841d386bd2abe16e42788445237611142dc92550eca1a9c18d956f02f6167c0ae815f03fa1a6c3fd852f0f1e142c1439585a3ca0a72ab7c5b909e205bcabb431baade43bc873909d187e0c6cac1c2f9188155be576956f2afb0a4485155778b92478c05085a10f9607f2ab7c343289240eaaafc5b909e211148dd86a72abb4464a61c34315d934be6978b7905de2daaa1ac62b0c5a144297dc5f30c021ada8ddc1610f9a4764aaa83389a5f0bc417c8c30987f0d0c5c24c13870605f437a83cb83320f2a5d4c5c325f527ae2a585551a310f2e5d483cb088e27ac5588c130f7e03940848aa9118621642258e329827201455949eb983a03944028c1f0f7e0424abe8c12888f0f2c22389eb187e03945c48a96988f12d4a3f4c3f81ca2e243bc8109151e50c41778a8097130454a9682f124de51c24f5c44707962ea44f58baf17520f2c22389eb01ca15641788805126634da4f5c0e50b5e27ac4028bb124ee25cc3378109141f19249518ba693d704543bc80e505e250c4084947124da4fd44028d2e92670d74912444787962ea44998447141e2a0a223cba9079624cc507844717120c141b180f9020a09e419982d913da27ac9fe4b89860a2e225d5d4c30f412e265d4957706c6042407c810504f20ccc16c81a92abe24be4f293fc8b07028405b4447941e111c40285a71711111e50780e50212201449785510b4e170c5c58bab02b21f1427488c32546216422388ed0b05283e61f8c4715be1544072952d120e49b492f82f905ca0d8c07c810504f20ccc16c81a9141e4ff2623cc3f0aa20394a9689050cde169c9518c4702122b5a623d52d120a19bc2a885a701ca4a8c483926d24be0be41728363021203e4082827906660b640d48a0927f930fe61f810f0aa20394a96890724da497c17c91bb263e311a61fd52d120a19bc2a885a701ca4a8c087890724da497c17c9435263e042461f5435aa5a241433785510b4e0394951890724da497c17c8109100a31ca499c3cb175224cc5bc956f01ca50d45c2816106c6042413c8ba7066e2ebc3de957ca86b170c0ac835b0f8e4d5c4b98109174e11245d74933975220145d483cb126603e4082943519660c1413c836306660b645398a6f27f950d61e58ba9020a03e408489330ab203942d7943516865604656827906c60cccaae82d8ab031efcabec6af10b155760d48a6127f924ce402955d100a) (q (ReplayFast.packedGroup 6 0x242c0998803174e2e545478a9915120edc3aa8355267623ac27e4ba78b5e242c099844515320d5499d897323f2422c31c874b24762a125c6c07b1761242e0998a868c73058448541338b6a2e3409987cd0c720bdc0b08317088a2e9c7078375067207dc6ec8cb315be2b5c1328755195937663e6816106720424aaa4ba790060bdc0878b471c1e2e9c56d4d2d8cba38ba688c55b24d1336e7218e1104363972659c26508692ec62b183e709a610925c6cb8d0c722ec40994cad868a1abc64cd511072d312e1d8920897630bdc0b0810f0b6a2ec43ba896f0d822374a7a874b129e215446a94df110a3254329807b01ca47f40bd91e9015e312a627cac10eaa2b22625c34504362ce459785ab09f610c422d4bb1969e460c17b810f068a1abc3ed896b12ce25b42168901118222143cf839703de2b2a5d3c3512b492e3631c8133171a2e9c5a792a915912e9e222816112161d548c189b72b3d2e363608b4f088a058448582f70b5e2cec58b83b7265223b63318aca90af0d14aa94639971a04cc47688570b6a200c2b18161021e170c70786391601217646b91f9272118e62ac8b05159e2bf42d7877905e21d5442e8638971b04cc47688570b6a041c22281610f9a17142788b798212283e9b7817a90af215c37a8795102121762588afd126e2c1242bc8ed0266215c17c82f110ba30a24cdd2fb054921762da82f905ca0bc442e8c4f160e2c1413c8161088a5604072817b13360a7242ec107021230a40b085b5141e05ea42bc8ed02662de457e85ab09d2158c08785590b86215ca51885d174e343c64e84df27ea24049368b8d10a52e9e2b1810f0b861d543df863926c6137c64c485d8ac6344468a84df0eaa18e242bc5630b6a2bf42d58445160e215c26f8b0090af1dd4274810f0ab2170c31c874b174e0394a38885510ae20c4479866f12b60f7c27f885d0f452e9e13c816102f60a8c4cdc04f133518e627485590c721e841ef93d8971b0f7c3d181390ca64b3a5bcc8ed02661564845874b16f2528c3d08901160e4fd45674b7982c216d4084817b020e283e222899d84f2266e1b69368926f16ac3538755273a1e845d580e512a205ec46b80af278923b609988ed1c1e24dc1788ace926f11140998161121623b47078afd15ee1564567877923c22c12476c93705f2312c0998161088a242c49b82f9189e2c1c58283b70b5615643aa84fd11da259caa24937826611140b0890b160a15642d78afd0eaa24dc6798775293d24de2ac8a0f23c1242e08485b502f623c62ad9467252923763ba924491b7134c1f38563281e47f246cc62d0c46108a31cc5590f4225444ac866f085a13f44858138886b0bdc08788d888670edc66d4133826610cc2e78af2826710cc17b9515026610d4401863911b61d5457548db85ee545446d86a711ba23c417b9515156d23c6133865f126e3a4a46ec4b715d1236e17b951515dd1dce13287108c731dcc2b184d30c7123663bc8351141622f41ca463985ee54542d7855915d61d5437893c90b36210c566863900f62372421c78f06f61fea3b9c80305ee54545758ae526562bba360c2f70ab21dd41aa9588826710d46ec83b5075e422c3b2876d0e96156c17b95150b5e043c2ac85b50266200c4ce8aef0d4e1b045748431096e114c46c88db12024bcc4b487a1159a1f643b8837b0f7a53f2360c99d020e156c27882f7021e16d409486e5159a4abc8d792f3017221940c341338ab60bdca8a85b515ca04cc55b443585ee545457a899b2b3d10ce5828433086a1b045718803021e05642d78afd160213a43aa84490d4e218c9ee8181085e10c405c91ab15f51b065718559264a25ac47885af15fa2bdc3aa92908cb723644b3935a886710cc17c8ab8886b043c5bc4433a1161d2c57186af0b5e043c2ac81590f8a4c945d5896112d6259c28e87770ee6477421689011752060409c879f075a10c4219843500f6017432989a315f603048fe884315ee196c3604b7995c64c7c58341298f1e16d42e2930507ce134c0948955237a11042d087f3094d29b605c91aa941f1dd458343fd87fa2ebc2d78a6d02be0ff45c683450d5e283c5bc8a7185d60d4408a95a4941f09e47078bb10eea0d543df8c492436283c3a582e5054129be3bc82eb0f4119f6311867c941f03940848ba7141e1d548dc4a6d87fa057c5c68b852b3a2ebc992896d118229b417a8b6a94db0cfc1c7826116d5285605c825294170bdc480926d113a38bc8cb8c95110a0ad415c873b01b256d2450c35506a232d22e7c2f729f50ff6ad382f7021e15640af85c30f2a282c50a8cad14e629c45368a6f19661de4ad1831702c2173c3e6837526a64fc419c852f0f121e3413781f90c1a0ad444f889b114210b474c88b9129e32544429195030e0e5471780e50af6055c02e95ab0a4e34b40f783fc8b9f32cc3bc82f7021e156469b85cf23b6562c9fb9225129e215439d80d9057238bc44295b584ee47c448655a394161564ad382f7142a568a656c5592b4e0bdc50595b7142b057c3ca8349069a0d541a88c8b196a285450b8cb302c21f349a985af067214bc3b887890f1a07e41a286af28b618343aa8cad1a1b0424ad54a0bab4e56e46868317141656d2686cd0d2b4e0bdcad155b99a1a569c17b95b7821e5692686d5a7069a0d5468695b599be383c69b559b8b16) (ReplayFast.packedGroup 6 0x12f42df94ad0936148457292970e961d549298aeaab771f643a595b8aae703e4ab955b9860a4ccaadbc6a90fb14a5e94b879cab6b10e426693c8864b09bc0f98343064955c62e386db24f552ae2cd848109b6167c2cd957102f512dea5584b6ab53134421c86db0b8e0f9c9b5927b0d6a0f148d4527b8c1a470493d55a78b760f0c44a817308f9500e21c84d12805568e29f85350a5e16ec2e4816f0b4210ec23292890cee108aacfc10928ed56762dd84fd0a020ed407293a9ab5a11f2141d5412751038e14180e2a4d312e493494a69db73b6c82281cf21055626ac48972a4f314dc08e9278ab1706d43618256a6e347cc9b8802ca5c3197c970522186da4882ac4c8af064556060b08dcea7671e3c9d9557189061f8602a87e0aaab0cfc9bf555392760e4aa92c4c50bad544645b887ea9a30d34a6853a587c24e9c481813b2749318e0948c62aa0f4f4445f4169922224aa07bc0f702d14f662a888b9117e48ac92393d8aa0721b40d74bdd86aa2f728eac2670cbe4752667c34d06aa333aa7ec1d529cd4aa6133865f255153d693291e8a94706ac0d48332a93f1734094547b84aa0964a38c071039151ae0fb825ca8b718b43159248a8a318b435c49718bf21ae242ec5a90aa205f422386a70986174442e890491870d0c3ef4859918621642588970a4eb16a493a544b8f8a509e1a187dca81f16a4a92521fa43e0c8a9eec54b284d15563aa855499a7152c3aa92fe886733342198cd2a7b350fc9ab416982d251429e9cb4128662b7a9ddd3bb08f9250e3af89430cd1252e1bd93cf12961ef41378320a4770cfc1c851f18b5a1d5491d47738ee60e4244cc27723e206ea076c39f01b2226490080ed01d6010471953cf8f1e0decad453c3868a37629cec3452b654e4e3b683cf0a214d8e2a891f7121e230448291f9120622b42d48159069a0d049b153918f9a47829bfc26507254da62629260a6c71f14191839326b708143ef533b84c20994562495f82522a2a18dc37b063501661e8895f00b1110e04f844280b351ec02c486790ce060a995d24110854ca692093cca60b15448fb52d787863602967c5330b414aa697b879e87d70f0c44a8e1907d54a662d6923aa52b0dd49f8529185ee3542941c3410f8a540c3ee5231a46247da6acc3cf1ab132661a286a904ca3262934d393120d0fae08383eb24c9227e3bc8115113d496e30686b3241310ec0fc86a0913f0ad444f92471d324822912ca6f129e25648ee9247241346542ba85d2a3ef16a42e951e18dc2210a8e9c8bd12021e7a4add2d712b546e61328bba8ee71dcc4b151af81ca497a2bec5af0fbe15f42294773917a14643b9518384ce0e5a2aac4c10aa93b8638a93cc9bb31544175942a82bf1b7c34241298252065c0af4dc986ba541a485c3b71b9116ae1aa890a8aab16ac1db865d0aa937262a585ab09f932b6ad592888c7318e42d04b799b0251ac2dc810127a5283e1b6956092171dd44b78519121523be07f929890c31e44988485b85ea0bac61844a381fe128c6c047a58b721584a35895f02a11a163c78371279913b6133865f05ea21820afc15f15fe2d042d784ed1666152c3aa8ac305ea1a146568ad88d0b057c57f8ac305ea2d042768b330eaa16bc0948b7925a6216c57644ed968216bc09487a50ad2057c57f8b790b9211142788d810b72040492d81070e962b0c2518ad906a2045434284ed15d91a163bc82f5068248ec4b0896712da226c48088c105721e7c0eb838e8947172408f878f060e128c20991be8aab155434247a5961e057c57f812916822b0c17a86630f4a2ccc3aa95708f4b2c3c2aa84450b721584080925b28d61d2ca3387a512a247e450788ee9a9b09841c74cad868a1abc633c77928b531261db91529757382c6a691f6972b0d543ba9245072214649e788bc96f3057c57f8b4116860d5499d87bf12e629c68fc8a6d8b5e0d14a254a0f8b5e48ea477d47715d90ff608f830702a104a60af83fd026604a454b468589fa23bc337868512a24a0a49bc65f0f3d242e8e987a090b70d041a6923b0cb74b1c1c846398f9a476419c85138d3e110a276c1610f9a283a25bd1c10b4104a62d7890b026616d44c1897f02522a3c2a587550a262a3431c8a930d4e12dc276865b150a2a640b08e0f126e2a0a31cc80315320d541a28ee08a2704cc31c8129151e1d542a585630b5e242c289880315261a9c42d8a851c1e2a0c3bc82eb17561e842c0894f23ba465242dc75509d216bc0ac834d08924f74431842f14da0612289c7550a961e544088a990eea25a44b989750cde240427e879d076a194c63341298c72242c0998129151a46645ca8a930d4e29c454c810709e225fc4c185b50b8a11142768a8502c21f345bc44ed896e1a9c21885af0b8605643e2923b27ba25844b589670a26146c28e84ed09de04ec47b885b12021e7424c86c70d8a114c22c8659017602f45d3c8fb007a20a2538c5af2332196a094c639020e13c409989851302158c4858795172a20440948a7115052e562d788031532422c3a586af0cb524de3bc82eb126d25a61aa933a8ee724049bf465b86aa312231cc133174e18e45ca85af151e2a241db87550cba13049e1865a8c732e9c48581330d4e16bc2228a8909821dcc6e4863915091dce544865d12d224e43b94ba7974e04cc5494ba78b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x47dc4838901120a19bc48187550f3a1e8417c83f685070a0c0ca874f153112de27885c70872134436d84b68eef15448fb89071202241433789030eaa1dda42ec5c7256d20a613c85bb28ee0a7415080b52aa11e5e3aa93988eef4bfc3abc3f70f391d4e21c93308937171c21c84d10db646a435a86b324f50a0e2e68195070605f403186f5088e1d3c592826b0aa22d3c8fb89071202240c2dd89db13ae043c1418ae109360bc4a0391971c5e503c372874b0ca60394acf92f30a2214ac2358477079e124439a87cf0b1d0a0e2a88b4f23ee241c93685a913b6275c0878369060a55cc1418af502c209e470e94e306664ae456581c1038607dc17c840d005a488c09c8b1707a619dc9c542838aa22d3c8fb890724da241433785a9021e1e5418b865915960be42068139162e01ec26d8895167638cc3aa959d076a0a0c213474f900a018a02cc0b500b11d365689433162d1b9656b943316751b1e9e98b4e8197032c5f246c595ce4c7c5924659821e1544072925f05f213ba32aca9927e62a1224dcd5d0935018e03187950b9a203a2bcd4331505146e2dd859d02de120a277cacb263e2ada24dd1dd23b654d457a449395e64c7c5a7444996764c7c57544118386096a1fbc5a90aa213a49518e3311e6010430a863d07ee0dae33483bd064b231c48e4063864a1f342e48195070615442e685c306d616a48fb8903120a241c48491dd23f2240449c8449130625fc5498411150604543bc849315165204353849b0f3a21743ed87d90caa19642c085790f861f0447c818111e6210404c80630182086424a8bba893706543a587550a362a3a249c7790aa247dc483890109261e7432e86550cb22a2424d9381151d126e222897f130615448fb890523f219bc2d492a31c6601041de88cd0d521f643e187c111f5124e3a5875509222a3a224c36b064a06541c185cd02fa104424d849306d610442a891f7120e240422484ee8b7f16e4acf4449864a0dac208849b0b521d2c3aa84490a370e94999449b8aa247dc48389010f9a172424d8adb25c6465c59a874b0921126e2a891f7120e24042e487cd093613be8cb8e931569126e2d4874b0eaa1124248c5bb02c213c4acf8109241a1442224cad71dca2b02208ce0f064910264aa82e086d70c945a38e0f15be0dac59185a71dca2b221b5c55109de241c48092e115910c960ca8551064a2a145498a970b5247dc3e28903120a47748fc93a315060dac54584490d4e56ec547436b8aa22a5c8fb890323ba4e8c54185a9120a47e4182890711a21f140ac8a93284e16ec2d48981130a15442e1874b0eaa2a3c92981091512495c28882a10cba131429683b5079e09f420485230a360f840c088f5151a02e421786e5095d0c961928b4709360dac579855115be2c8c9d184c327610dae1928b470936043c2a885cd0f1e0dac5798b2302b2130ca3f8903120a241c8ee813b1202060405c9559165e1244208451d8522456a248c74b1646169c182933309222ce224dcaf30936154427793f915bd126e5798159021e15442778903120a241c24d91dd02762404936874b030202e42df8b390a3a16942488b2e8a3b46c428e449189d2273c4e9836b0f1e15442e184bd092223d43de87fb0d86125c2908ac905f24baa248c0bd01761d3c3ab84e924da043c2e18491086e214c3bb879711f6497c07380e9105116fe929851d962a4b7456444efa322175ca928b39096212f458a8b2f0872569a24dc907120210467498ac8864b06541c185cd02fa0c942088493888e2c7a208c3250aa247dc48291f91206477448385a9032a10443e293a309262b4c22486a715ae1f642dc81090e9649548f482e526d22b42249c55123ee240c8ee810f02b2060405c9535069216a448291f90f8a235c2e6878f2b6e1d2c3aa874d0ea656e458d89b71376130c2499559164d124e35387c502b2170c05d80bd086223dc5d4845908a61b1c36284ef174d10462a891f7120e24045738411159a4b8c8cb8e2f17122bac3a5865d01ca47a4572441195ce10443a587552b722baa208c36b0f1e1a9c261855123ee242449c890523f216a41c185cd10ba1f643ed87bd0ff61b0c10c870c864b15448fb890724da240448291f90b52126c192944b0e961d5459a925318da2b12192c55123ee240c8ee810f093605640c080b92a6a0d242d4890523f24e8c3e2890711a224044568411087246c41928ad10de256dc32e84c5095e1d542968ad702124f1a192c30508721f1437884af074e4ae41928258882316a42a891f7120a47e424d890323ba4e8c3e285bb120e23442088ad5097a56dc3a5875515ae494c084851125662b42208c49b0b7e1d543a5855123ee240c8ee810f02b206042d489091272241c93689010f2a0c1420882f90cbe4b7492f87a301ca14745d48c91164e12f424982630e1d32462e6925328da2c2c34184bd225d10463a585bb24da23442a887950b9a2afc62784bd24a604242728abb19221a0c208926102623fb22dfc55123ee16a448291f90f8a56da24dc55123ee241c93688d112022bbc24d80b9252e2ba48d885bea52f154425e92971d262ada94bc5bb0e961d54575925302122b949598510893715448fb8907021e126c574926d12021bc4ada85bf95ca4b7455b449b8aa247dc48191dd030216042bf8907120224148fc813b0b52) (ReplayFast.packedGroup 6 0x4f1a076c5bb120648ac60b80ed145e0c1c08f80ff2ae60a0c2e4878f280a26a457e84f10ac2360418dc15107a225749f44283920648ac60b8b0681db1f1418380ff016602d41a18ed50e961d54a9b8a37146a0c6c685408b84c62ae2006cb9f01fe16ec0318865001a111c5cf830701fe018c04580ed038f06aca9e40ed816a02cc183811f01fe03b46f98a1f063503b618380ff198e23bc13c95510539022e1ce816f060e03fc09682a70aa21dd4940834901da226404594a3143903b63df87750b52241c480890523f219bc2a883cb0eaa38cc07687d90f3a1e841d483b90e7e1a9432b866305f6228c4d185ec811715443ba9281069202d4059890712020c1c07f95730b7654dc2b095ab1b4a14743b2874b038e1e743e88663156d00365cf80ff00c6154400691f7232233c444a8d08801b018c006808b160a24148fc856e811700344838901120a47e4481922b173e111c0318551113a0a0c2d4808a913b03fc2dd8865a8ee2b8a045c307023e03fcab980b3016a290470788ef01161d2c9f3400d920648ac2238b9f060e03fcab98063001a305c432889c8117250c679808b237d227608f85bb1a1e33c451f8a3d17ca3452432c9032456305c08f85bb10ca22745178d07146a28dc6758d0b17cb136c2b491bf0112022c8f0802d237a165c2cd91b308263862517c7c50b5224148fc890309d21d547198ba90fb20ed4925489d823e16ec27885611b0222546d2815107a228bc67985c90f1e25748f548658f8a047c05980b512860d0c3c78ed5280a1d2c3aa9537146e2274675400d888e2e7c07f85bb00c60034141947719890a0e183811f01fe55cc05980b519e228fc51e889c801b241407f85bb10ca0034a3b8cbd198232e426d8282801b2194183811f01fe04b4ab980b3016a00344a18df31483287c50e889d1971250e6798a41148622768df8089005900362d48907120224148fc866f120648ac15384450aa21dd43df87e911320f2c3aa8e3301da1e743ec83a90082186439f863b0d4a0ef446288cb0bda213400680ea913320a465e4865860e03fc6c08895197218f613c91e5295d15be2d488c287f710e425542838b4a19bc2a8828282ab05541758551022a0d4449f951682ab154491282eb06a2227c39d8115127e0e549e187790b8605542e991910bae15d42b7919510ca240444e88530f460ae41fd86130c7a075c4a1415585d60d441ca8779022a240c48391dd113624049d19195030e0ae43d1815500c2098431f8898974f464457e4b9f80c61734ad74b89821e32525c0c7c516eb16a48fb89d79d721f7a4e7c84d119513f62d284fc937713dc27a8286925f10e496784ae888f111c031877691ef2b7c9b18acc919f24148fc88c38f8a1aa446148599b9e4ca23bbc7950dcb173440c444780c6111c3bc8adf0ef21b949b18acd0ef21dd43b887950b9a4d4c57046e58ef22b3a223c063088e1b945828adf1bb21d5e19f8af28dcb111c0be85cd00c6066c07f85bb0aa251dc1ce86e515be04541758351127e0e541308ac88dcb05840be85cd00c6066c2dd85510f2a170c64e8a3d147e0454a198d150f9a147468484e92322240c47983df28064d4c682853507c2168467884612b4514762dd84f1241a3602223c17d0b9a018c0cd84470a3a15e69b193c3159914762a891f71206477428e93a315c5147664387c50a3a1e5c64b451d8f8a54dc3a59398888f15448fb8907120205f42e68063033603fc22385bb062e0584a3b839d0af24f0c372851d0f421d363aa8ad68a3b4f0c2a891f7120e2404482866f0b52111417a874d02262b5c9518e330eaa147407680410f3a11840758615109a21bc0d783451daa1ef42d08e151c860a446d3451d85ea15448fb89071202241433785a9254638cc3aa80ed00821e74075861510a22134467886f077a06bc1ff8345220e147481b474d85ea1bd422285c315ae15448fb89071202241433789030eaa1d5a372c1610b7613c46c0953708ca1d2c2d086c58f7a19561a28ed48af3018c0be85cd03361bd422285c3159e04543bb8afd02c203fc1ce85bb28ee1e542e684f11b0211942d084ef8f9a204a224c07b02a1111e03185cd02fa0fde096819a85071d54ace40638b9a05f41c1819500c61bd4223828307ee11245d285cd070605f4223943316ea1dd42a885a923ee4a049f9890506922e0433783050dca55845cf80e5254511261fb82830fc606542248a970b521952224c19505060fdc2bc8363294605842dd8195060a55cc13c8659066e0ccc16c87bd0b3620a40728173020a24bc42c89ed27f90fde141819500c6112408787e30b9a0e0c0be86f5088e1b142e6838302fa1bd422384ef021e1dd42e18b2307ee2c6c372c363060a0424ab044efa8662b4a224c2830b9a06541c1817d00c61bd42238449021e50cc3ba87e30dea17342e193d307ee1b9408488950e9a4bf455a4449832a018c1418449021e1dd42e6838302fa1bd422385c309de0fdc32c8363137226f4182957304f2538c0e0833310521d3e0fb92bc89df06540318283089213bc32cc305021220a2277c19500c60a0c224855116720c148c88907159220a493682f9235d11262e6838302fa1bd42238448892710e4a094449821e4c7c3ba87e30dea15442e1849323ee241c93683f70892043c32c889515ca4bf427743f78aa2)) (q (ReplayFast.packedGroup 6 0x3a64a31857525f112762a9810f06ba1dfca0a86d90aea467a21bc77f233d02f62b39302817719ec213407d8cb205f42e6819b00fa0d8c0b08279066e1f442cd8333060a0b64a5195730b7607040fb882902e60414407802d28360ebc9a5848280fb003447b850d00fa2a6454b8a8f245e2a0a03ec00d11ee14342a9807d014747dc1e8407d82fa17340cd83652946003447b850d062219640b085bb12062414484889b111247e449c807d15c2276c5a480a30962131425e8b1712ee159c8d895b507ce171c21c86ef0dd208f4565927b05da19e446c91c481472d3c5a4800d11ee2b840be85cd03360d9456585a90aa6043c0be85cd03360c440b085bb05da028ca07807f01ca2c5ca3b8567015e098c35487110ca607a40ee822703e60ce419987bd04de1f6415b874b16e101f6481922b23ba0d94a51831102c216ec9438adb15be26643df807d098a12f45688ad50ace56d42e38439133901f6286890323ba48ac9438ad7132e264c56d89091272111455a807d15aa098c3548bbb0e221b0c33095b515a101f63df85a9120e49b4481922b120a154c087849d0d92238c05d80bd0fd210dc3be877b00fa04d407480e70eee283a03ec5a90cde154c03f807d141e1d6447d9323119a039c1de84fe941f16a48fc866f0aa6390427e87d901ce1864991499d8d861bbc37487e924f648fc3b886790f75250e07280af28ed23ee3a8875911f519664a1817d0b9a066c1b1816104f20cdc3e78333060a0b64ab994a3038207dc40488290cb2041401685f50ede3a7a4a1c17d0b9a066c006894292ef2cbc5988ad5245e2c9a4aec10f030d250e40488f7952a1e965a58b4d0f4a2b72476c55323ed227e31387348f4b16a42a994148f2f171c21c84d1259e4cba3bbc759264510461b6841124451d36082817a8d8f09841ca46c589864f122f6c04f2729128e33b85ec801b018c00685cd02fa53ba223c52f1bc632b2141c2e505b900360be85cd00c6066c006844705060d340ac83170aa21e542e684a30d8a169c2e9890323ba22b49d188ed11ed1b169b18b2289470a0c9b18b230b4e4fcc5a742838aa21b1448191dd120a0a0c58293a323f216a4ab584a28bdb19cc30644a38f8a324c251879719ed0a0e2a882830d89111e03184470eed15e67078af2888f05f42e680630336003422385ed0af2383c57991e10f7a15448fb890523f229b436344a3860e047c25187a48d8f383c57345798bda1b1c2bc8af28d8f1e542e6935306ea14bc9f8894304de1b1c56f855105d60d4444f46c78aa247dc9e1890523f22b4c35783450e9a1f6a2f6c5ed141e2bcc2a891f7120648ac4b48af48bdb1734363855123ee4f0c481922b12d22b82223c0630bda111c7078ae2888f018c006817d0b9a066c2238063001a2c142a886c5120e240457e8755159e4bfc55c45ed80c600340be85cd0336111c2a886c5120a47e4481922b12ba33142f68cc7197616a4aa2495d80c600340be85cd0336111c2a886c5120a47e4507895d12ee26742d39545160d283e1838a0e933b325ca198d0a92ef3454a198c9c92bb3404a198c9292971abc22c44478ac2111c57189438b7205843e6947706ea2e0c19c44478aa2111c362d1f70ba6169c67f444795c615842dc947728ce2674a9b874b0aa2241c4808acf28664bfc62943b9897a2c9a18dc4f3281900361dc800d088e018c3ca85cd0d8a05641a69363173e0c6c59c9191120622b447646c58772111c707800d00c61e542e68b9f06362bcc57587550d8a4f3a49bc5a90fbd23b619f894a8fd71b7c249431b823e1e3c183940501fe55cc2e485bb09e215846c08da50635148e17a893687730ee4223800d173e148c3ca840b169e4d8c57a440b860e03fc20588ef04f2502a31ed4090539148e2a8877506aa4a041e88355120648ac9ab8e0b0f7a2bcc205c16104f248d21e8d19116710ee62238b9f001a0ee4a9b874b25ae15441e8840b0a4647dca928d388a474b5ca9b874b1b020ed41e889070a4634e49b1844919c5148e262897688930c1c31e8d8088174b5ca9b874b162e0f462a8877506aa4a041e88b152a4a2d1a1e8c5510eea0d54940890712021e843ce82f518ba19745a343b9973e003422385510a460ee48fb8b4e877300345cf810125ae54dc6c083af088e148c58b86310b7611241e883b90fd610e426886db09021acc1838765038e18321dcc10107710f46224890711a200345cf92d72a6e36041d784470a462c5c1e8855102de02cc235840b0fd6171c28e95730eca1f4c302958d26d51fae66b93631a550ee64838551097223b41dc4449973e1fac223440b9b020ed40808561023e12e41f0840b060e11223f5c101060e20a2291cd81076a0ebca9b86310e9604042b0811f0aa21dd41aa92811286148c2e985d70aea15cc25884b90fd62744597897908721b6c74c81850172124c3b293668a4715443ba92811206241c8ee922b29d2240446893570fde02e43d085810d860b940c1849302a2148c03d840b09722cba4a1c5510eea0d5494088a3a5ae2c5244ec3f10a891a963528af69133120c23f843909c921968b290bf040a43aa39fc4b915f51a962628b008caf16a448a45ed9a16305c65e43cb8a3605ea006c0630aa200348fb8b04801b00340318b0481db0704a71400d973e111c03180ed00190ee646889010ac2) (q (ReplayFast.packedGroup 6 0xe4c1338ac0830706345548b390ffa2cd40cb8b3306a2060c5758b1ba7461f141a091dd249d060e189856b031a2aa459c87fd166a065c599878304ca060c03e8b1a83070d4408a85a909861a9c50f8903120a24248ee91f91272060c38885810ca64c028e2c00d166d236645c88d9127648ac28b9372a37f0dcc19b4cc786f2331a8d7c18f1551469608882f1026d467e1749216945f28bc2058902a28f0634554512fa7fe1fea887c6b50c193fb62a783e124d13ec61d493ee9dcb0d940fe48798c3a21e2586ca8f158201fc5864e938c4e0f6a73ac44b08020ef243cc4fb1cea21e43b0475d89f639d443c875c91c31cec06c88e09c8314c41638df29c07342c1538315025a03aa6f9c7b9039201d42a24dcfa42a06ba6d2c01d002a02426ccc48d1631362600e8015011934e6a43910f044a083c77e4d3180820f02695cd2b007e010c7ee4d2b9f62010481a4d0f9b5a019c0c680d49a171cec13a4d09802a06ca683c617035d34060e681ae99ff049c5c1859f031533de1bf86f101a651a2679c2e9164d33ae1748d3099c7189c3404cd78ad2312c01680890849331e09380d311c7056c0c548b38aea238a3afc0d909f61cec07788b30ebd0f0607789cf078103ae06c80ea997332e4660d3a109cd32f6014801b016d32ee0138019016d32e62b3856509cd32b62a89436993b0174018c0310109325e308863f080e1c0c3344c938c2a24341de88c710ed2e9e0a4808c90b32e9c42c46398f9a172431c4c25984a07f2648c1670f9a469492c4c878d3a07f2636c5cb02b60c6a141c903121e22b44608321072209bc1414c538aa2175a60bc3550f7e1fb447292f897cb1d543604bdd8ab20bdc3d04bcfa02e40bc0eb8ff6974f2e9c5e78213042a3d7a5e7cba71e7e087ca524ba78442088c10b8f3490b32e9c42c8eff044a529242cc21b10b12e9e8118f0b043240ea5cfc64f27bd24f61308ac085731dfc15c4515926a24f409d92470baa175c2b88515092d2e0e3c787fa96e30d4c94d8e1e964f0d2c950463d8c7a0a82573d28b1c3d06160ac834d030928761aa8a1c948303441134a3d823e1e1c51e4a3fa36256d4127825105c128f61869404946b49749954a2f82b21f1c97285d6943b48ac8ee8a1c943f16a42ea49eb97ba2f3a27ec54909f926763c593ae932715444f5482f8e3220ba497c2f125e50fe608883f8914716a4701470f8b824f5a373d45108f91b961e18107112a157470c80e501f6312ca278134886f0f7c290939b095d102e0ac922b23ba1f1c6cc43d19ada1f4c3a382a0830f0d5436487ee8117045421b407d80fa06540b085bb07a2061c372878301162c1437386f10f9a21742788b390b4a4ecc205811515bd1b9e5a382650f0615ac2dd81610b921f3418d8b2f097a25dc38786e70f2f383c56f470fa3224e9c4518b388dcf0d4436184bd13a21e0c4878909118224e41ca870f0dda1b9c17286532a850ee62ea91910771022e0458e0f07a1022e04583d100fa06540c386e50f0614743c187cd06ea1fec3cb86c30b5224bc2ea9191097a1434593492f921e24244608939125e0d44374492f91f62b523cbc5a916562b6c1a2879706a2243c460933b07251e5e8c894a7166a4b5c588408b87a2383c03e8195030e2c042d483d10dca1e0c2dd8161159e04540458afb0de2102e3e685c9279a0d24205408b8b521e0c3e684bd0baa242449c83750ff61aa4361808b0e19102e42e8533125e4cbc05c84b1081514763788976889303fca3b440ba46e17520c3c3d1001a061c3fe8b4a830f0f443fe840b07a21f3403e8195001a47842dd81610f9a14742e685c315ba2cb408a835108922cdc27485492322240c8ee818706ea1b849a98771068a23cc24a91468a3b1b7c3cb44498f9a17240b085bb02021474a3b440b87a21ff4006807d032a2c0a1e8c07d032a0f442e6881487a3102c0068b4b00fa102c28483d0881701f44c9811f08161e1c186927c88171124205499380fa06540068993169a2c1c286899d15c1264e03e8195001a16ec50f856b0a1a28bc07b80ff0626071c4c99476945f2e9c481936d159d287e2d48add245e50542a78b3725ae2c4a1e8c50d07a22d3a50ec185030e160428f43d1943a240c1e84a1da6da2b7a507c72d0e4211fa4cec351022a2cec2a4893f068a0e441738aca932702cc05a899d0efe264c26d867b1aae312c0168089085526761aa8ad70a9223641a2839304c22ad24c9c3552502153c2a48b0c92ef0dd49e648fb897a46e247bc9630722238e2c0942311751fbe8ee922b0fda1fbc2c08d8891b30d5445c88bf127e48ac923943f0a3d233617287ba90b308747814829874a0e9c80b477b87660ebc241445d850a11723bbc7bf0fbd1bbe3a589148dd30d149bf4679a48e47da223c55305d250aa1b3c5cd0706066a113c4392af101f603e817d0b9a066c400800d152a154c0be85cd03360d9c70781610f9a0ce440085bb001a07e440284470146241c936822702f6039492f8add05da2b1a113c17d0b9a066c1d380af02e605f42e6819b0aa6028c48288891c1e05843e68367067207cc9f88801001a19e45a28b4b158e1aa41318227035a0e941524679851a4d2c5a28add16962b1c35482ed04c6436a223c1610f9a0d9c19c81f927e20a046e785bb0b920c6c084844709221db442c4659a48e) (ReplayFast.packedGroup 6 0x28260ac931a8d9f275430185f50ffa1ae4535819114121e0c3fe86cf12d6491c2a691f713811b3e2d683410f8a1f7c4618daf15b64f4c367856709c94f4e1d783b30b7611ea535ca0905d206449e98cf30b5a2c9c45d91f911861ff453553d386960ba40c88a0914e60cfc9194a09a7a61ff43ff8a6714c629846de834123ee243c4608a0923070bcc8c153d38abe378a9e8c7cd279317142da816106354ade1a0840b256e05644b08c170df61dda9e3c26121a14f160b08380a7674f743aa895123f24a62158c2b11a8d4ec63b5938aa75f158428553a78b96059c18d52a18aa24a829c5c56127151b463c386cf8b96049ca4845e38d9e178c3684887916e221a40dc68910354ce602981b2a54f04443bf92a69d3f47dc28b933890574b3474f419f833e19044154a0b941622f29cec42b084e0f1c625539b839a43629b8d58126e14e662d0846126dd2e260728b88a64304443bc8e2f2642389a9c5c1030a1d4e0628c91eea6ff04549fb82b8a5a30d4c9b682e925a14bc620592f09193157c464529b86824a7a633c54b0eaa319a5cfd29b0fd922064408b9ea1af162c3505063a6fe435c83181cb20594dfe9bf901f03a63ff29bfc1cd03be41629b9c1f906794da636a86a08257008c015812b29214d9e83281e320a54d8e5478e96a5df01fc97752eb80aa0f5a25bc5b7096d0b2626a93c8858f0b1c16492eaa34301ec8d0535781ca33aa937d26f19d54d3630a83ff0dfa0ef41928664882f11ac20b533b8c4e0f6292fc63f03b6497a999c5450592565a980c63b0cd24c0448d481b8df2190424680c10d9a22dc423475f80a248349b741a18342026c02e881a878313ec30c80d90ebe1abc1e0532b8e662062993c1dd264d4ca6022809d27b608f468795b5016d4c9e31f8405006e1864649890d0d5652da4e7c73304d925164a2804109f6273a0a0c06902820232991c1d10c7e0184a5c531f8c7e497e030925e9c0718fc92f484b81b2246c48e88911096380a981c44d16114c06427890ca5ff042420152fd8c021afa4e7c9cf01e54bce27d80a291c313ec02088e094171de450552eb83822e7a972d3b702c94b768f2850ea5a7152c3aa8b2723a229ba497c111125d25ce1aa87ee8a3f25cc43187c70a3e47ba967c05728f94af699e8544a4970d5492552b786aa102c1a092f0a56705641a08866a4630d049188392a5470bac5934e119bfe1f5c70852a18eaa4c9a94bc56b0626054227ec74b09f925be08782f712dd4a4e08488c8a51724049ee527d82b249d293cc567085549a60d581a705b149860b387cd06ee0ce276dd2611ffa077476d5261835a07a476d525f837652d43334cad85ea198c3ba8caca4af0034094525586fe034c3fd859b0b3e12bc2a0818aa4a716b43aa9292a4971efc1a2929b26ad48a68f18695243207f2646c351069a323290bc1ab03520cf290ad33b157247161318b00a35f01c412a5193954204a457c514783fa18041434c27869a0d4461350f1a1da43c437b90ee9d3321bc6834e37880a20f26a0c5c91a8133de08e8956992b084480249718bde25c259dcc1326952ce60d381a904ad2cde08c92788fe717243f99526966b0dbc9144afda7b20e4a56bcad72326455437b915695af45648af870322c52b0656094491c6e4252560d019207608148044aa9802e0a1a547c1e503b23fe236bc6d727910abe18082af1a1526f60a6813f0a890c2e185878705b926e62a992808147028c57e91af136e2cdc0518afd001a2b024dbc88501462bf44de89b9062226dc1b18279239e0ccc0e181f9247e506a4dbcad7155226dc5474b3389861752554c0a3032a2bf24dbc9b71666028c57e88011676063c24e8aa895d719e44b54ac183322cca442c885166626de051819915f922164428b3501462bf459c85a9032a2a3ca3188cf15d522164428b3b0146201457e493d8a9e12fc9928eb928fd221659c85a901462bf457593f3235d21262a8934c886b541c1c941838a2e4f42051cb39068a212454788851552028c59d8b39086a2ccc2d493f315d6484c0c1874b11de2b5a442c18d151e212659c8435166616a42a985d315820ee6179890f11824e720c1cb3901462cec3df8cf7242d028e4428b351672028c0c18aea8507240c8ee8159069a47bc0868282830710d459985a90ade25ac4b6924711820ee4aaa834d1551028e4428b35086a2ccc59c8183151e154c051890f11820d141328849072d060e3e684350706060c56b9215279d060e59c9147086a2ccc9e18183166d22163fe888515522cdc59c843516664c1448788c1031a2a3c17b8345127a0e5a442c43516661ff48e2443596722b0421a834103222aa40cb8a8f05e63542424c2f3158110d60c88aa90b8626dc59c843516760d549258b370eea25a40cb897512f22a3c9368e990ab2043c44288491929492e59c843516760644554924b15ae49dc4bd88c106aa065c54782e9068a0e42925caeb16720d141b68ac103222aa421a8b3b06aa0c240cb911105e62a3a21acaeb10062cd43ff8b3703222aa40cb8265151e10d47078ad6a3ab0bd48ea52378f7e467a91ad3490c19489626783fa99ef0b9c5604cf38b52154ca838cf2877317541dc84b119ed4856400818315f9476e12792ba8307065c59987fd031a2cd459c8aa90b52060c56b92d315d605641a683411276)))) (q (q (ReplayFast.packedGroup 6 0x195621881870776290c5048a7d274e1ef432a818688630eec2dd843113aa26d40c385510d9e311c48291f90b461efcaa28a6d146d1b3e0c385bb14b628cc52984998f7e1d5432a4431948629744da81870aa2311c48291f914fa282442b43e5860e538a1f1c9f3148d0eee3e693a70b72278430381870f2a17d43b787cd274e168c2a885d313da241c48085cd136a0ebc1d8818d13c612d41dd85310a86496440c86c30e3a1c649d284230d9e291c50892e314a10eee4da81870f9a4e9c2d185510ba6240c09d89ed06ee17340c689e3096a10c430387950bea1dbc48389010fc6059c301818b017249849a982410d7e1dc440c86f51ba6515424c83e307ca2754051855127ba38cc3aa891707761e74334891b109e23f4a6686cb0d1242324f1ca5b1426278ca038a5293db1f342e681870f2a4f3a0c9c279060a18f20c3c18713da262a0c3c193030e26a20c9c1990325061e0c38a0d13b5061e0c38193139a201c4e3418786aa26d40c388b90dd22752506c1930ffe27320c9c193138127b60c98191138126de28a88fa8d8f0bcc36346d183da079c73d419383261b444e647118ace10a2368c9b10da2271c40489b5096a26a4388898b13aa287c48291f9136e160453649b791461ff44ed4711850626844da87fd13b626a425a85a70baa240c91589d51c3e2cd44cc46d1936a26c425a8283134217341d786030bea1bd427189d50d6e1a9c8bd86d113b620043e689a90e2226dc4f685b9274d27b66c0819a8e230ebc1d894bd076e24244d689390ace108c329871104ce2642368c5a72a35064e4e68193131601f44f2419393ca26d44ea8193130a154c36889a923ee240c915880113b61efc59a89990cc220244e346d1832626142a989d523ee240c9158b351332387c4f089da832727542e583af0da2064c6a389db135226643bf8353250215249d880a293cb0a0c4d046618d921dfc3f4440f8cc2103a4f0c7cd0b920ecc279816127c115c627d8fe2850715c414146cf875e278c4f089ed13ca12cc3aa83b722f915c6367800d0ae22702504ca690eaa29f2500ca630eaa29e24f9c75514a115c60cc85708d9f262c0c785718d9e0a0c2b889a913e627044ffc191131527ce1d783b1025227042b189b109b2065c21291a113091b3e36789d4910b0cfc1cb46cf850626a4442857106821f141d793051daa24143a5875523f21b3c2b78a62910b26a42b8828313e60c5c1d789d50f8a0d0476a874b0eaa1b3c44249f38ae227cc26f89c093e7065c4e046cf8aba51e226fc3af00360ec4011856309be1b3a4f4c5691a81233e1a58a0885070a0c4e647dd8f8e0d3c3648b9e8ae31f74141857110311f7e46794728fbb26a40c8819705061f722b8c9a9050615c40c881970fbb26144e689d52b32262a2b8c9a90ae229241418a4f14a20d043e283af1daa1d2c3aa8869148d15c64e08571127a275233cc869014517f609388e28ae326c414189a91382204c19f83170c0600a40fe89b50972153c14185d7121e230433c85fd136a1b84014802304b215c406a4679867e0d241bd8391139a0bac4cc45fd8e661ca49e945718dc217f4011818d06fe15c433c89de8ae316ec63687bd02b612e42a785d7120a47e4481813b075e0ecc27983b101720624a5691b30ae215b44ea87dd0fbe1d2c351851102e61dea434c10928c11b3e04684248cf30df467f438f8ab6378a141c679050620044ed4283850626a41c7818f13150e3e4f4838f13820d6c0ac855324ea4be48ee8869120625ec4da8a6b0d9e175a4f4c9e9130927be6c28d3893d3065433c49df8392097233cc2831351148625e8b10871f0a0c0cc89a8850719e44c2819705062702158c2e704ce0e3a141c52105060ac4500852105060ac44ef8a7d1b9a04348f791dd120646441d78d8114cd277e1a689b50a420a0c15889f3145d0ac63e285a913d2262c1a681591dae277c08a82b1143527a66e6810d1316277e2d483410f8a0d340ac91ef2566218c45791f906474d6c19142838a4219e44da89dd02b227a43e283410b52228c4f7878313fe240c14191dd232a277a4ffd4a713fe1752141c37b050527a633c89ec8a4319e44da85210da227b42d486d10a1a2794506890523f215bc3fe89e8941b529ca5e89ff93c212c425e8d5713d1148633c8317136a180c30389ff0f8a16a43e9818d13de0d3c0ad8c6d0b7216ec4f289e30a9212d42188c47287a50a448189df0a420de409d8dae93ff172c33c83170c06181c53e89ed0fa6351c50c92e712f2491c4ff85a318d927fe4da85d513e712f4367c6cf168d1b4608d8dcc8d9f26d425c84b11aae294233cc6cf13aa1b444ed834f1b7a19e417989f302b249d450649f38cf20bcc4f94679869e0d043e295150722486c4ff88bf0a2e19e26dec4f313aa0c5c36785c5136a16d46d081530aca1b444ed83af1b7a4adc4fe816d0a154ade60b86c9100e14345314dbd900e16b44c592b7138d1b4636789db0d9e181c18b860313aa1f4c63685b90b6a16ec1a087c5075e0d3c6de8a6114aa467c50b86d10ace29241db8379227d36f61a78607062e180c3e98c6d0b7216d46de834123ee243c460839105e626426d7c499024e4e22535c7c70d921fb2367c9d50f8a0d04367810f069a02540ac92b310c649d445791f906461ffc2868a610b5a4d6a367c6cf1315) (q (ReplayFast.packedGroup 6 0x36f60d381a904a934fe69f8e969b5f3ae43ec4da98c4e18949244d9b802e02426c7c6110d124e7c3334d3f9a7e41ba6bfc733084d35861a68351191d355ea918b468dcf1b9c35e4d4f83ba439269fc1e91ff1344e267843926f64c2a680c3732771060e3e3834f0722486c0c188be99cb0c4c3dd4c6989ea13c43b74c2d8292024a5e0cc2d18d20d745e04c81854e0c525fccbf91ca52ffe6cb8e5d09f639425fcce5d0f32388a5f9c21d1c752e9e3eb8e589493075ca644891915221ea438c63b0c2607b43cc8d4e8fc31904901472580922e9a0dec05302f5021e0438d9b0b32161c0de829b0c3b1cdc0bd41bd8c3a37e439280871b36014c6fc8d3f0a6614d429491e5052a06cc6f48ddd0c5237bc3dd84290f3207c40de47259b1e021c6cd91e51bd213ec30fc4f10145187630e8ddd010e366c2cc85970a6a14a430f829b1bf254c4a9985ef0c5e0a3c6f787bb1bc237c46ed833b0f321f5c6408ce503b60cfc18c8dc11a26379403583690391187e6c780871b3613c4a9891e50c6637a49798df88c3b021c6cd82971bf20a546c7953123ca18bc1448de91be237846ed87d70c39179630b81d10c7e19a2043c0870e4a09b439287290bc9186e2028a48810f1c9404383a31bb917966ab8de084e716642c3817a810f37842f283a71bc2021c6e082331bca0e142cc8597067214dc11a818b0a66165411b84af1bea14d4a448ae304e62ef45f98bff03ce1b246f7872f17f109ce1ad8b06837b101462d4087839a13c413988711072021c310861b0c3e185c6f48df11bf237bc4a394a91ac234fc01d805f010a02041fa81310fc2363a043c1bd010e08e4392c5e51bc1021e6f080870bcb084c6eb4087839a09cc0438de9008635fc6e78df5047606f22eec625267d105e149817a810f021c6b0821f1bc10f5e31591f4810f21cc47f887110720734278805107ae37ac2f28def29523a4c69f83f5006a017c04385dc87af0144278841708d637bc97d83d70c7e37e41fa87990cd5179627889471be2014431f87030cd2199c1fa8799277a37e22eec1731b1d09ce13984f10bb906f627881bd0bbb188430d861f0c2e37a46f88df91bde251c6b082151bae1c943d78b3a837b06f443b886d04e7340401f803b1b1e05cc6b041bd9bca0ab40e684f104e6224443585e5263a06f46f785dd1a02010c01a8de9295234fa2f2c1cd09e2000402f8d011a0e34fc3108def295237a2139cde11bca0ab429a82e50a6e06d417081cd0b32165c27a84f706720a1c6ed9203063217941394da19aae36dc1078d9a9aaf08841038df09a8314a48dd44c9877a0cd42644d398b76120267fc64129aa33bea8886cc995b018424694d510fa21140604c93889a2af2648cc91192632b410d82051e4132b679582011ebd324e648821d0406086485d4c919922324c78d820f1e69324e11282112129324679f909d041a439a636cc6d042a0874101901098db31b478581ff1e5531b610282171df92fbe17a82eb17712f3e2789574973f28744814b9599da33bc0068bee967312fc59f4ae78b764eea53ec401260529a67a68f5108963d2a196c89909cd009e00e8027005202748f5432b865a0caa40dc0610132206a530cf431e7129760b393ea92171d5448543bf880a0efa46cc35511b121e6020887894ab150c7204a5386ee3242524c037192528462d68a1091c315648d2461d8c3a2382523c7cb26d128e613091c48c33186473a4a0d8052283226fc19709bd1b5e21f86d6815702ac2894a339b52018a05ec8090179104659c8410945f0444abd4a1b8b1652aa50cc2f52551284e1b6955a9423152c960494b8b5e252a0b5c16b23b1283601393ec9413153ca9249ff8f224882478c5b111e127ce1aa8dc893db05642d483412aa5279e0e182e0933b1f3c4ce40878262021a4f2c5bb0b7222c24f1d02f03ba3fda02cc5b700b126de4db89e3203e075c82249e383a2072c87b49b7a10641640f18ffc8ebb18743ae49b5936a26dc8d181ed03d63a6a4dbc9b51d2a414c0f79064936b26d44db81d503ae3b0a4dbc9b51d5a077486c49b583a6076c0ec8eb2932326d44c88bcf03a6076c81049b5936a4d9c0ef81e720b526d67fb8ff503da3ffa4c8c1cb03a24e6a42bc4b516551fc691c8a908cab14dc2d0436f8de24952141c37f0de2034c92a87f1225d061e25e89b680c70dbc14181870332018c4e043bb8eaa028a1b7c9a906de27040cb89e527921f341c78283030e27544c282f70caa276c1a28b9486df0a0c006818685070a0c1b783bb13fe28a2218c4f31b410dbe4c5818f13fe0eec4c58a73030e10c44f3855914720bdc1b78a170ef226444da8a610eaa4f744a78951245647e470f8a7513c2215c52a49b594e60ebc2dc8511274e1d2c3e68a6f15ce29d24c8c9e7142e1de451c82f714e60394a1889b486df061c1dd843113fe279c51c82f7131629cc093836f25762644072928d136b042453049919322378c29782790666090417149918f2a006c30385f50ede09e40d982a28777262c0c783ba8f3b1de408888f28a17492414d850a8d9f0a3c14885108cab028c3aa89d48777262c1dd89e4886306344c543bb935210c41dd8187136a378c2ae89db13aa26b42d484b9195a2642218c4310caa26a44ea80a3274e1ef40c387550b521dd42a885d310923b5448383852515) (ReplayFast.packedGroup 6 0x2429f4c0370c2a53e4a2b94d6a66705040488415083e4cca9f3c0452a31215e42b8b1ea7c355cc0165209a9fa544490453df80a2160a9edc62f2a6120f604c883c898b1314261953a907b0ffc2268615107938de30884511c6d131658f84c516114c7631683d89d1b0ab498e46278c4e4cec746817aa7b301140bd51d9967a476457f53d789f62c32947cd89251d4f260228daca77754ac33253b189822c729d3c15b0505237608782f711b94e96572807f156d282e1a88a0aa73f0984561539ba7362aaa631cc6318e94e6e59f938982522c726f4c1591bd1257e4af8a94a53b22e4aaa4ffd8eaa5472667d29d07252e4e1a78a9e96fb16bc3bb4b619ffa2a1a5aacb6116aa2a7c1a78ab296ab3ff45aa4b6196fa5344667835500fe2d825becffd17260d6c5be4cc586b60d54662537f96420edc5894ba18252316a5adcba116b604a45d6537b8c22380a8b5c4fb22d5481e2f99206a6ef1a743e95373977a0bbc5e853698876478c7729194a6cf3d24814822322314bf6a2d928493cf17cc97e47918f22279a045c35d01153ff655c807f15ed12ee25d85570efe1b241f08ffca6b724bc4ba534da1a2085481440a78b96029a505c11105ee282c1c847a38ef20bac3d153498dc22b6a680c1671a014cd632081bb2a221b2a1e0c04107814c8e3cc90e4a5c30054991419f833e21fa158d2e123a20ac2291c2670a45474e8e98396a64710f49dd495b8c4206ba291c2f512b6148a990d09d08f54c2e3bc82eb0f43256c3d05303953e47c455853018222282a97ac39123a22f724f6c34d13d94bc61ae937ea4131904366475d80821d726fbceb31bed46763e89208a0231e1c8084eff81a63bfa5b1c38316c5009e00a8026877f18541df4de18dfa467252ac53714a9325e0ee8c9685bb0ec416e47cf8f9e3782634c62b18d10f5e38a83d68c3300dc30c4a0d803a283236bc4d50dad4bb62ac93208a2b12f428a4c678b5a319a971c1dd26012cde29e8b368f3b15643ce52db8c2e4c8a28fc35b0a3d496e625842a8b1f47042c7925a96c32e2c1a68b60a5b3123467f4edba67a485a6acc76d1ab1042e13f816280b3042c02c4a6b9db6003a472c8e514d5468e3c7836e85bb17d430382dc9e870ec41d990649bd30d34433499d86da49a44ce836d29c637a40e191f3234535f69ea91f31e85114e6be8452a34709e4a71836d034e468a704ce092583487c4bb500586a6401290bc16706e6485c9dc5235a38248d295dc78524d647049a452b7a4360e44292851725b14ace17995b2a5531e1c18487ba8e1b1a9c386528b861209ea942c8270d7149d61229144a4e70d549784bd786a60d545eb42dd9cea0ecca0f806284f70de416e82e104f607049725255869e5552822c2e92089492623f8481078a4dda689c5b31a2533ae2a68cea871b09841c652458b66133c98543718f1e1f341b88dcc9a771e3c1be8d3aa48349641bb854326c148e6230846f0b41488631d934ca3f747ec8fb521f8de2018c920438d85ce0e328f6c1e5203147661338ac297b72fac1a58bdaa38b230c9639554881f12ec207470d89861c32675c2e925da33aa8ddc10f24891a8621f86a0a34b1e2c16e51a3a3824dcc30651a1aaae138a8cfc3a51e9146562cd859d066d45f688c8217205143661d090d8a2f70da4185510f851e557286cc3a721bd4276359910ea11b39bc53750838c5218cc3dd5065895e018a82cc7830ff5414e06984af0a824d82822c3530aa60e448cf85732a0d404608f830d28b91d3e1b683092ae637a4ab0874f2479401691382e925e90b5e16b90052072089478450058442088c7ae42d79ee6412410f915c85ab0b5416b88808c9f220432787929ffb4a142bb939694d70d6c535440f8aae01fc2074f438b66217279fc1a5034e244c4c64f2fa4e63a02795c1d120bd3c3e77a8fe304223f0277fc3730dc651a218dc0630b8e0c6a77ec58d06753bc67788efd042608547b14efda93643aa778d03f204e08647874ed780be18fca2c4ec39de2398c0988f32815b16242c680ac9d670ec41d984a700c52b065608eb31d86080410d90109d87408c10790049d672b04a248221296131366268eb31e66086c7a84eb3844a086486d4c4da1a23d2410e9118983f09fc8f64359989a2f5c5f38359183d3a7e7ab8f3704263c1274dc0430c42373a74ac7390fc13a4e39c92029ceb1b8c031858e992b510c64a8f63040642fa64ac21904023cba636c0a11bbd082663682091cea088c64a4e759dfe082c78d4e6989f63d2a72cc78705c1191e32386809c83321c2d04e3382b2487c9d14df9a57212ba6fac5ef266937c60b083388cff18a433f46ed8dda1e344bb4def8f921d043fd4deb958a130c55e430f861e024a6f4c27903820b626f2c77929bd378614087489bbb37740f281eb2041377686c81e1205d376e1a9943c9baf4e0c96d870a867b1f3419e420998da408c84e82091e7d374e2d687bf05ee1dd43aa8e6927b932361c988b9117e28be91592471d3d23869368a2f01ca23825f4c261158d2dee6468bd906962fa25b1cb6516c60bcc1738b7a814f029c0c5493b82b20d3449d839098a3049c1bc93b894bb0ddc52e4b6598a22d945b18b6c98a3374c61482f118a1374e1748b631869373638f87fa90eb020443a94e69b93159c2124dc180be243420380331105))) (q (ReplayFast.packedGroup 6 0x3a4073801091c30d74470553bab6a4e1aa95c6a71b5e033a470c8e127e946d615280dd053d05968da854107de05928dad1b5095e1674a1552c395022b2c5638a9b25862ada93bc279247a473c95c8241048612b28edc2f905da2b723c2c5670f0934ee8ed8d3a942b06d450a8e56a3b7476c3424c1d975e49dc60e55278b4a028a9c4d38915552d4e5c3800d16a5334666e8cd117cd2e2e5a9835d171533460948cd0a4ef4b0c69945018a9a1402694cc1d1a5204a46994c6398c62f12938c11506ba49c493b5525953a04a456952dd820615843b5c76b054a0a8414792dcaa47366c0a8551d8f2228d2a8dc21d21c5531e1d38f3a9b37007c6cd43b18bea0ec29f4c3650622473c91e81c30486506c12081f91e8648fa988c1b105494b363fe8b028e7f1cfc57b50fb83564b3237bc6f721f51e163c2931089ab135421351a5843e3c4213ec27d23494dce8f286ce97fb2e4c5fe4bef97de4dca463c6fd118d4da621e93689b1f18ec6c7491785e6245a52ac1ef27d1145636485148a7b14f452a53e3a98e0e7298ec47726390b7630582dca57714d495d40bd900e02f2924c77b249109eea02827a88233d0c2084ed783ba3b5a6c7c6f71b1d37060ee8dc0a63f075c98f53b781a6018c9db47d18fa24f8aa8cd44518d62162a88c653234d36361aa8d8caa1f12fc57b52e78cc6302246cc35511b148b691692e6aa0f478c9bb85a0a9db39d439a4a2f92c228bc4b5432382b20d543df83229b1b0e4c46cc8b911b2477491585750ae6363296ac0d3165d0c868c880a2855f0be496a41138642146408982af15d551967e490f509f6440a704c78325821d8c7044e3386ae38ca4ebc5a50d52275c8c851fb8b5247ea575c5a915d535066a087ba9d733ae42b74aeb95d65192a72c34b05d60e42654cca1097232a26dac5a90ade12f46da45fd86fa17f29c9c10327253ae675c9462a9bf1a3c5c153938b6e4e4aa4fcab1293e2d2a9f7c2ed159d4bf601993ee93e71e1c08f830d05bd0b6e3aa85ad27ba0b6ca3249eb93d627ca28fc51f23890fae2e283ea974b042405148af974a2eca28fc5ad01450fae26c83ea864737a4205851f12c222bc1914b8f971e201c5c8519392c2230a48bc12d122e0bb464d418b846608d40c54ffd9ffa533268acbbd29da30ea64fd19316051f1e3e3958893e727cca728c9e97a32f4468a4e4d97fa2c1a662c4f125f92ff6a6f8aa097a333145fe49f393e62f425dacbb516b923968fc94cc8dd723943754bd19c9a2f425dacbb506b62e1a931c92f117a4a8a433c6a904ca1ba4433857524c553e68cc80a29aa34b1c3744b9386aa2e4a5bec6a716f9282e17b8d5114152e965d2812916bd2eae1a78baa9bd3043c6f454e98e2a3acaa6fc35b15c54e162e0877f270a387aa68c91716c953362d695b08ddf16b437754c9962601fc54a495f92be29fa448c4c315f10bee44882fa99d317bc6744ae78e9a2b9a42bc85716792ce65898b39164112ce2598cf899d317e435f44b3896612fc25a8ce8877f00dc1df54b9838e48faa5bd0b51f8213ec85f54b59e2a3d74733861b1eb152c67f084fb22c152b604993090ace01b421153a98b764ea29e2c15b2789127e2a086508157127c05554ab8656096aa54cda71bfe08546b554a79d9e076488b54a58cf60242681cef51eb213ec7b14ced83a6075c88b44b399da12cc681549b82f6056c0cd53ff910e1b3280cd3ff21ca43440f88eae864b0c9480c8eaf03d24392210c42100924d1aa4ac8871bc11ce639c94fca92342dca4a8f5a92af01a44ab481b90363e52a43c06d286500c602f8030a8ff07c40ee905e9233162c48c538f8b164e3a9dfc58d277d518608d818a89cf120c8d0422789ca089c27343b18c0e0ecc90f83b0a6c7429488c820b20512a3e547936320bd2a3ea3081cf151e40a2a30ce81039a3aeaa27d44f28c2445c0e69038a8fb40f410590bca8f351e48a684071d9551e61ff84011d9d515ea2b915ca8e73a04768820b1d495186a30944ea89351248ab546da8da40e474081f1205151b6a3681e503ce3b3aa36d11703d23aeaa33d0b32066082c8a2546183b6074481454518b1256b269fd4511a7d3bae7d18eeb04463e02a2cc2231ead515e81c820b21715146a2881d103ba3a02a2acf8104163e32a28d0391d9e073c837544fa0de3fe40f3905ea897455c81b82231eb5512685b820b206d510e1059050a87b05bc34c84429c6f026471b54378c7e199aa19c14b027a15129f6c1a527d950c60a2819aa57b172c95e542ba67a062a221c17708864fe2a14c17311e1509e1988747050d508e024950ea83f01042259220a827013c02b848280e70294037c0d500de01caa07c53527f1503683a906b09f63ecaa05cabf151a01fc5854cf78122024c2b58cf6a8131a2496c540383ae3a5a037c06f01a94f867218e2d09f636520e0c1c127c14ffe9ff8ecf03d6445a9ffc1ef03da3aea999c21722b91796035804526650c961928e8103de40e2192c1e303c23b3a021c62100860ef419285e4a0cb18ec320906e87630ec483253e9880a4fa299dc3f508024cec8a753fd86563902677c64119de539a9fcc17702de16829fbc1a92382321a9f7c13101d54b8e0228140923b017406048c7880e4b8a0ddc63f0cd2246c48e884f118e06ec00083bca7db18cc73a53eb80ce) (q (ReplayFast.packedGroup 6 0x196610d820520a1182e87e90e5044a3cf2303c1db20b9180e6e18df28beb40fc827821b204d17462f785f103fa00740e4456f844208947804555aaca32a228cc6a515fd137e3c1881889a753fc4c844c18ad61eea21ac5350a76483a218ce0511a636421f1cc3f175d0ece823821f1ee10ebe56d86ab0d5232aa1c7c857269e0e3c25e8b1c871f4d3c58c433d835206ac0b0833c86fb16a443382650a3210d218dc78f034e06ac1be812705c50b763e6958082571ecc409406383520694a22402b8b16517a014c01b03525082011d49710562aa40d9401b80460b7400d8063075e36041c7819a8047018c1c7801b0256206200dc01b00c60e3c4e0401b8db2018c1d78d81031e006c00689dc8037018c6f189d5031e0ecc48389010db215441d7801b005600a401188690e96465c18d83e313ea38744fc43e3801a1b621d9c9d5260a1b6218dc34315d5018e2b7806306360ecc26b94e887670c6c2fa860309a61ada18dc56f025628cc218831b0766564a18dc31b070604ac21888110ade28cc30385f50ede018c46d84df098229345278a510d4e0f8c9e891650682288a260c56f146610c418d83830256204426f83af27a2155453d8a6714f219741db84c10bb645e22aac31b02560ebc2aa83410ba21a9c93f914f076e29922e8c607025617d43b783af14c617446244555825628ac5168555144d137e2fa856f00c6236c18d860702561dbc52d865914b2295c522865d22c20d049e88a2486370c6c4ea44318c1615ba18dc56f00c60c6c21889b109a715bc30185f50d7228ca218c4450bea006c30184df0d6e32f421843b38bea180c35b856f00c6006c1d9802909a646ac759823d049202dc64844df8ade04ac031880309ae3acc36184df101a28ec51b8a4314624d94475890a89bf137c2b7465982560eec52c456f93821964095856f101d17460958a0114ed15be30185f50cb21ae44ea812b0ef64f4c4f084b10ade1aa453b8a63145652f43e2834311ca24122b7c5a9025615bc53b8a6314562804a5e87c51b5d15be09589cd0b5215442e8890523f215bc4d049858f32440a3bdc6590c0617d435c8029003602dc218465993aa018c1d993312a5626b432c86d98256273232cc0a31d5226c2305c0630637135ca5f4185874e2b02095c12b0636201c4e0412b8636061409586591352182c16e898a8cb3276c3fe831a8c17154c1aa86590db225e43f686c31d663d0c25880b9173e175a0c2c1851309171e3df90048637180c2fa86b906350ec619f843486370c6c1d84431836610c2279ccc703350c6e0c2812b197a28cc03183af0336146c141881482570e9c0cc801b0056182c0148023138e04ac05b8c911bbe20042df93e9031e2662095c9c700c6171c1d986030c0e13cc2dd877b100227dc2dd816106361ef440089c70ef606640c2860b031e05cc1d283a127d204ac150826f0662262c03e89fd142e285453a49fd80fa285c15d8a748257018c2e387b10f4e04aa4fbc7d327f1271e30185f50d7e54ac35c4185830a0ebc03183b30c0617d44e385bb0ef611f426886b8938f061430185f50d7e0ec61d8843193de550c42c43b18bea006c0d9418580c632f42dd85c709e617d40b781851d664f4c3719284830b018c2e38d47075e36040c68cbd032e065427983b327f21ef40b785bb0c1612c4268955b138e27dc21883b10172262c4d489c7030a38045144185938e06147008a26830b52f448191dd030a26824fbc195075e360494a89a914e601f44fb89fd140615242d28dda94e7285c53a8a7316e30d145b849c7938e09944d4555b80c6065c2e38d470c0e00ac14389e11029554ea9385d4aa57018c26894bf8dc63aca47bc35111ed50de6c081010b7213c42e481610f9a1d7c0bd508d8aa2423498253c181ee03fc2dd8a0d278211229cec76921060a929c2c107112a4e529adc36d24793b7e76f91f693374eac4cd535991b20d541c852778cf649e24cec30904f20a7c1b6899d2aba420a499c36d0f22488a15cc2f30a9216942e9890f1182240c44d835302220ae41ca81d510bd1aee2a485a52a55055e184927681d346c4ada80b90d861aec4ae40e7854a54cc95440658f7e153427482e925e24e1449992671cae019432180e701d2055cad094cea57f0d046f4518d839a41ba3e3c35b0f8e4d62257c241095d461e91e827906124afa49dc5a9068224ea87fd37d27392e261d7805118a125d60fb8eda92d325a436089750e9649b45c48d10a1ef4d6c70f4fa7917222fc09d9247297d1cfe12f873f19f93e1610d8205217242fc3cc90a48837104c20d85449dc7076ca1b4d9d9f2a3e843cc8fa68df342240e78ee28def1bdc87b90fd0df243fa37bc6f70e061bf488046f78dee43e267ecd9d0e021c1c8c6473f8dfe1c248c344b38e7e12ca5f8cbf1001a33f27bfc5510f413bb61078f7e9dcf3bb477382251f093bb6110821f1dd955461008eef09f63c9284cc219041a3ef427d9098aa8f10ec24054df841a425a8bed17d21a1516e2e48cc528b6167ca6f86b8aa8b47942855543846208bc7a153b18f7e47ea262c4c5161e4ec459e4999938226644ed898b0146549caa3526995b249a4555467f89621b920cec19d0cfe0a92934caed265a2d0a494caaf153a2acc4948a9e855f15641574409a4d21022a9ec50d014510260e084088023) (ReplayFast.packedGroup 6 0x56d435f496582c216d426b81970352126cac3817b26be17644b24ce38ca6244c8fe89f5042a0ed41ff849b18a927d632989132a7239da10ac21520ae415498e91a4842b084c10a906b263a3c5236bc0f9020a00a225bc3ed19c510e626b822f0dc6029421c8c6b100e1cd44ed8241048a29442fc86d70d0110e626b86e3045e276c06880a503f212dc21c86bf03f2135c371822f13b609140d489f50b124a9436d82810c1927d6371822f09ae034425b81f913b609140d489f50b3646541488ed7183e00a276bc05300ae4b3c72aca61014528c67b8821b1e7527d626b816113b9276e3178ed6887306a499785b3248a10e429983ed0c5e11f45228057146112de0d4804f2a9a276c2d984b713ea1d6c24d44c788961004263468d8d1a026c0fa4a59813a01c4016488380be220ca7e490d921a21f441c805f080a02124b6ce551ca61682322c64514b11c0e4b687db0e061c1c8e9496d92ce25b448088c10f3e1c241cb5021868a4aca65fc279060e0a725efccc3197e00345ef500f8f0e1302323c6250c8d3926890822d2151391e7238e490a8913263a387d2807b0ffc01e86150991401622692208993113426443b781462bdc1db8af89d8310141ff8ec09eef00345814f6f9f9e3bcc7e9883d1ef137766ee8f6f03d2405a236ce191399117e236845e84af095c12c4f6f83de37727a1d50f15fd33ee78e8cfb0a313c7657f84c3160133ee78e8f2b2b6a224467d4f2b858a2c0278ecb3d19f256d41624f07938225da162caff097a2bea12bc2c504ad137e26f93cc9df31dfc8dd49158b5a245276ec551276129d676e8a7521de08048604a75843629d276ed1452166081486f4edb897a3e9a67ec1fd02ce28ea39fc62f23e91bde37b873f0e0a33f276bc6290e693b3686f8f57040642ca764c2950512058a1b5c61507fe18ec1b54ec38c2a101476b4eb3a26a44c489c88c720cd3aa68418769053d376e3df8a2f14d9270e1a292528ed7157c3b5499d86121e1c13c82a1053e014c4ce40659c3a2cf40328ea8864706ac0d280ff06260a72032c19715260c8c4e28b4913862c0428680a3168e0644556806515b6376c07281051d660bcc5624eb38f0e043c2d68edd0e9626726edcb0113862714549850d01462d1c556806515b605842da8eb302f5019608787bf0a9a0ba49b692f1200a019442a8dda9d6715943c3827906120a749ce86d286472bbc1918e01832e2a4a191cb0116922d1c28680a31c0216b41a083229d53387459e8b4716022d245a28197152606445568be597ca25a40514e1d83322cf2700c19115590d8e1b1923c9bc73d5c79b8e9f043652847b44ddf85220a3c5544a51984a095213ec27d14a1376e0ea81389b8705e404f4daf81fe4e7413e8a349afb383c56d4d4780824882680ca250f75336619f927283ff021c66c820103fe369a66ccdff040e367a66bc6a508e252625d9d0691d9244fc8a19327228915c69f294b7040a15c48a7450f852a0a5c2874b87970e0d0c5d94cbd9a660d0c66e4c4598c62f24a938c8327e63112654c04d02e2483c9b74c9584f20a7a628cb6b18620bc463a4c49801a2a6a61fcc191e62080478e4c19843208348484b5396a62e125d7cbaf173f2e7c10c82011cc12ebe60c8219041a2eba60ccec304023c7c0988eee975f424c0988fbc973f398c1068ea0966f53245634b19a2321e648ae4a75841e425a532ca6514ea43f2532c20104364322530ca6514c2086410d8f6d1eee13ec77c4aa9992a2aa49f28d0304063f0427d90b494c351941128a6095534264aa88a6094f7261453d820f10ca4c8c8684a7ba13e424c3cc909a94f3529ca064a77844a45b253ac20f213529ce6c480b694cf038419792de94cb4f94681821d1fc6453c27d916494c705e466c4a5ba2ae40dc10b90e28f8f05643e34a598d36183200dc01b2781267600d899c9267006c4994975803625d252bc01b1db5102600d84088197006c065416580360592064c01b0191294600d951c946b006c51a4a4f80364a2a1f5c01b07d5293600d94b88383006c0e04a4580364fda521c01b257928ee00d942a946f006c91a4a3380364c822c7c01b0b1d28c600d8d7c945b006c9724a2b8036485a13dc01b04f528a600d92ba944f006c84e474f80361d3a512c01b24d5288e00d8c50942f006c9dc4a1580363402501c01b2679280600d94f493fb006c59b49f980364dc24fbc01b19ad128e00d84a28937006c24d49f5803656a24f0c01b24f5277600d9570896f006c25b445d803611724aac01b12a9276e00d91f293ab006c91f40fd803603f24e6c01b24c9271e00d92229383006c94449b1803649724d6c01b23d526a600d91bc9343006c8e0460d80361832016c01b00592666a3c8ecc9317080460c4985a1fa261486d490b9cf23fcc0ec900691d70894818900103b23a2a0f2c22103ca3b140e68e9c83cb07940e7906691cb420c99c48db91b6088473581e51ea1236e72f8efb03b23c02469c8d32092081c86448d38442083c807485783b63bea3bdc77b03ce3caa3bdcff903b640a236cd117231a40e21d9c3b328951ade8c0908503b644c2355d155044a3dba1d9c3b30442089478346a58d4a40e499990e48d4b1a94109822121f91a96824821b2041181e86d860721f9196632c81d319da075c10d91348cb3196484481ed20cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d40598191100606642d988070b8a4ef45fa8a330b2a1d043c98df305851d0604984c983820b0e30c821480870b0435a85f70be617c42f784a902de05cc05a80b30322200c26e81990b66201c22286f50b8a0b9418a82c30e964ef45fa828d1466165417191a9058e010a171c36d2329010e04981fd13ea2b04021825f16aa24542d542c38d6a17c42d985c5054609e40fe84c9158225943af872f0c6d0b06254816f02e602d40598191100613740cc85b3100e11142e283db1bce06f418a87531a2611ec015859508760b1c17182a326ea06ac16182c10c1a227401642e3862a0b941ed80930dea1d2c6fa8bf50ede0a343a0860912aa0b8c1a4886104be271c4fa85ab008624565b08915258e0e52021cecb1d9e3a5c4cc80431d012456051891525322bd22d5cb0516962ac42d58b4e93eb27d43ab8b0493eb0d141a18ae290c32b0412387348ea705bc0b980b31006201c2e286b308ce1ca43a982a318d21dbc3a1920e8ea7171413c81fd099207fc9fc46738126444c75d911d27ae3f2a254c16f02e602d4059880309ba06642d988070b8a22545c784a90ce621845b389f5078a47943af871f0ea6379c0de831517a232046098d6c99034ac415181ab057a496c687825c97a34d6c18a4861833205bc2e284dd02e6225425486730b662d9c8f283c5100e21846f349f58b8a13745b391e50b6627d456046738952171426e8173112a2e3c0b780b30332201c39786770ce655045608a4503524fe48f189c7062a379a254c5c509ba05cc44a8b8f0b66165423d91e509521cbc5d8c9b71b3e2e866db821b1b4d26de4db8213044238324dbce3b042e37fa254c0b3016a13dc2e284dd02e622545c785b30b2a11ec8f28965035200b4299842b1b5a01ac25449659b42021c71d820b1b4d12a62ca84dd0a6612a42d9847b23ca0f1427a853507ea064440181990dea26dc5d082310ca208b42c7896517a22ec46bd8db11b76369c246833f19a92ec63ab8ba79b06371c96d8e3497431374a7649b789ba16cc2ca847b078a13d40b98895136e53b25c7c9470e42108c2998b6693eb02840d487350d364c3c36e8b6708ca0f144f049b782e605bc0c884dd032e203440185b3100e06a42e2822f046208ac116872f0e5226dc43089f50ebe2d9e2138423261214fc4ab49f58142321c01583312b09239e5b28b6329a2239a4eed1e327f1218605a80a1035206f418a8c4b12aa108c43083c5148a1d7a4dbc3f50dea14d429984f50ca2108c1e291e50b1e1dbc4b2896f12da26dc0e892db1a2a0d146c149b79ba237543eb8dc692db165c2ca896d174e38d24b7cdbf1b6e1f5c6d349658a6614d429b8e471b0e36ac96d8dca91cf245c5c74825a396366c6fb46d793aa1f3a340cab30c8f04cc5a642c9859243e226bd35f27b2023a042c0850322065c40688071006085219ac10501f200b20ded573062902160428bed09ae065c3718093101a201c255869f0b3a162425683ed07de14cc2a0852d092617140d491e3066a1a044e386bf2b2e0c5430c954d037a06ca19ac4d70dc6021425591e317da065c049880d100e11042cd84ad07de06a419a872f0e5208ac11691950c4e307c01681b10c3352743bd861903ca07740f88ff68c4f09e418a461983ca527473f81db1ced0cd626b86e3010a12ac8f18bed032e024c2ce8589095a0fbc29985410a5a124c2e289db066a244c11f9597098f09e48ca44399cfe084c756433589ae1b8c4ed81970126203440384870b8a1bd431387210c8e36a442c817308720cd425bc4b7098e338c73d44c7842e086c74044b79d6a3a2c1098ed0866b2c3419a946504c22d8219ac5cd066a407410b821b20690cd626383350c3110e6049800f14b62c347f7821b0593088480f40858dc6135c0d480a501a20914120822f0872201c0cb85b5010a20945d082c9033212dc8319447062a07f436b827902c24654151862513b912de371822f087216d44128ba10592034c05285b509ae201c0d4944703fa0584473932f096e126a473c8070b9a2af454d8129158d0b262e282c9176216542cd859d0e421d7c42c4825810a135c0cb822f100e10e40698241100626dc4068214810b135c0cb86e3045e201c21c80d3048203440528803010a1cd4635880d12ca244c10a44cb98be2efc62d896f16cd08565648ab915022a6c5638acb12d2313c3604085842a16d421c822f014a1b8c24385cd0dea2e8441289f50426085c0e587211da2458c02f94fd241200d443e86871072239c0fe8085099605841fa8401088a189c8a749f5904a085439086e3045e10e45d08487190227d475a8ce384423aba640d0e9044244024fac1cf006a1bd4a738cef10ee177ca8148258dc608bc21c8ba1042a065c40384870dea27d473d902500be1904406872120461a243668cef125a07644129017190206fa4fac6e3045e10e45d08215048a121c37a89f51d0240f40ea8cef0d121c8481d4ba1832e2e84390885897430114a9d958693eb086c390948d1d1620341c381d51571085621c822f048208544fa8ba11ff23fd410d872120012e865d0905504421c8482e4ba18426085c390907093eb416c7ff821320dd08562da84d70dc608bc403843901a6090406880a50b9a06a4329873518d605844b2891323fa338c4fa821507fe2e845df49658d2a065c4b287670c5a) (ReplayFast.packedGroup 6 0x88481748eb91d6519a671d10d28aa0884640490b8e822a3c0f28c97121607641079000995f5124657820f04424032657d0c5040e411a64bce79041e3a2a640ceed221931a68ae8ed103e24462607d43526dd303613586bc97c718bc99c4bdd97ba3ca411290c897bb083c1068f7297b74f841078bfe8adf15bc9b34bd59e16073478c4bd1a196458c103904c97233dd48b1821f20992e3e469945696cf2c543578b0896cb279cabf4b639ec23c341098f4096ab3c7c79982011e912cce89d912909f63f522b7c56f1ea2087c81848db91b62a3a573cee71dd529660128017016d28ce1078ff291d723ac1078207208523ae80582212181236e46d81e511d528a625a930c93ff0d4c1ca88b9117e48ac923943f244d278633d956c938f154c93788ec89af019c26b49c38f32450a2d3c5a71665067e0cf81be8daf182436b436b8dfa0daa4cccd6117b525d61748ef892ab43ec68048e5852a239248bc1a912e9245601b8ec291cf076c74648c786da461a160c747058122be0d38a588c8b06a4322489d86264b72142c36d2946268419b87d1050a1832433c1ab0e8a1832430c1772879212e17b92f48f270d1443347538a7628a20e0c1a7038109ee093827a8e9b064455845b194da2c82292c191155d085602188070b6206443a687bf14da0d144b38901042a1dd42e6819712be374ca7c8bdc842b0d143f183830b9a2abc0cb895f0a4a0bcc10a474d900e0644a4f85b08a4b0d543df921b0a4a5692360c34524351ab60b98c908c7b162c77e45b3867e35322d8c1970322010c2d880a3100e16cc6068c0f16b217661a28dd28b67010c2d880a30b660d544e18b228b67010c4038b208b63201c0218b21032e064440380430b9a16c460788af23321b022d8c5b3020e065c0c8855b0b62010c2ec8b5905ee43dc94d8bd517c60db42df8583247917660cb8191100e010c2e6896912bd16ce4038043032250a408481970b621734688817b0e9605842d98b210d82257a2d9d529181a1dd46078b5917c60bdc1a092f48087065c02145ab8e961d5484580a289bb53445b184dd16c9006600a80188a73021c29c8201041e383229ccdff040a38ea00cc019002e43fa26ec9171721131e26391e289535114240c72913dd11b61e1846d1129118e044937d005901e603c802c887b40a4397872928da445c88c877b044650447a440438bb2010a21cc07723c617c429c43cf8902478c4f743c783ba3df2021c0430322200c26e81990b66201c37a82c705aa05b41e383cf090211fc4f78859087a478c02a81a90e5e08bc115822d05ae465406e8627005a0b0c049806907ea0f1449988e70ade3e6483392db20610f3e1e384dd0b66010c16382d502da06444018199100e1bd43948721079e024c08492e115ce5464171831511ce10e46ee8214879f1ca4a2280630e421c5435986b50b6613742e295b508ba118c1e78d891c8a104c03594b32a32096c4f0832b0a6a19421e7c4630e52511403187210d661ad440185b3100e13742e2842b0a660fa42398a2713c21d1c10a8913047e0f3c74f8bfd1c9a0d145a743cf843e086480d901506322ff457a43c789ba16cc02182c705aa05b40c888030332201c37a84a9078e1ad435987150e521c84ada8063288a52a422e84630b5654646c483ce8b5717144f083e908563914035832b1b1252cc12d445d884e108c0368e44878f16cc240847f13de216421e843b23c60f1c1e2822d232a189c22e88e726cd12a626e85b300860b1c0c888030332201c04984a9090227bc42c91e30e5e08ac11691950c4e0b0a254c4dd012616cc02182c70322200c0cc88070e521c841e7c32504290b56506817b02c24efc3949518858f479423f847d291616743a640438322200c26e81990b66201c22286f502e605bc25480930086479436995452a9e550423d91a9005617bc2f9860f0c6616541e782c70c7a19cc473827905aa3b2c7398ecf13323b4c27d87991a350b562e28b0d16aa3f6c16a940d03b20852163c5950da618cc30785f12a9e55148f280930b8a0c5414482c705c601dc0d18b0d281a16ac8a6915322963f748a79105192e00cc42545ab8c3652c20d1cecb1ce63b3c75b8e971d4a26647688ed30082068c39d863f0d163ec21e7c5952a8a47942e289f5079e0b8c47385aa85c709e417145ab93ea024c18a87930c7a37cc19385ab1ce23b1475f8ec71d7a1a5e27d87d7195d16ae0498b0d16c20d142d58fcf224a449c6e090608b5716ac89b84fb1fa516ae760861b1812348c9788ca6879f479404985c506760ce4144827911ce1e4c6f984cb161a13241e7823b041e0804a3244cb9d8a083c75144c9961a0f3c1078eb2879f3efca4290b0808712a40b78173016a02cc0c8880309ba06642d988070b8a010c2788c33079e34443af931d09920b9418a828d0b5627d426545ab862a2f440d48a4512aa27fa265c7430e96024c9bb8d6d1582181434b944704be0704a398b550b562d84a8986ad0ea642dc80490b9080e07a42654753841640e47fc903d118e40da264c173008634440b785b318661714278875f0e86201c254931d012602d405981911006066437a81c7295e0b04560872f0e8213244734741a6c61d04803822121591d06103820f20610b061989376808705cc02182a500860b0435a85f70be617bc26e84a90126)) (q (ReplayFast.packedGroup 6 0x120c2cc8623103a21e414d82ab060608947168d4508a2328465584050e6225b2181c4f101121d6c6b883032ad232aa212c8ab0a6a14dc0d082df0b2a161c27880890eb618742418529053654cc43c88e5084a14cc11287d708f122ae30e827290f335a41128e1a903b38541128d668c47371c1128d5e8c3b05cc0d0873705410efe02781a50456028403b822f0be254c403c41a189e202243ad861d009e553c39b81b3052a0a242f8862300ee021c5ed861d0b0e0e8c136804f2a9e13c4044875b0b2a06849ca873308f50686044861d052a30b402781b30be20a243118077010e5504aa784f10eb60efc7288d971c2e394c6c58d5501b206821dfc61d009e06cc2f882890c4601dc04382950e6e550427880890eb6083c9f08e431c2a365471a8d8301b238b41e081a1025a024c6a241a1875201041df81a11189188e2cc85971aa518762cc8587298902268f2808888e311c471d82111ad514ce6bc82251cb911e66bc8d671aea11e46af44d381fe137223cc2ab0f3232da212c5350a521eec7168e431c3638d46b58dc708a21e640ed8c6481131094147829b052a14cc294873108524f6c2698529084a0a5414d828f0e6214d43dd80890c3a11e411282111c5a390c70d8e35010e11443cc822b18ca076c6e34479884a0a5414d828f09a61cc423c8e3b0c4611c411580868e6318a44154623884a0a54711828f1c2e374415585350a6e0b7c14d85290f762fe47298d1118691876212829b09a611e41478295011214d429b8d791ad6359c6b48d711aee11c43eb808704560b7c6af82ab075e32ac98a844b196e35cc3cc87311ae9134e23c842517c6134c6b58d770436358a269c4d317e637fa269c219044a383223cc173084911c6107820d1aed109621285990b0e1872212c47104e6013c04485330a525504214842314e6065c21285ff265511c613984712a9e14e2238c0892a99109629a852919c90c0e6b587d71af102262cc8587084a05ecaa0830308e2013c21284d909b60fd40d285990b2e13c427b85330a6a14dc2948429243a14e4050802d01121b4c2f8863300ee336c515819b1dca0cdc14482790f76134c23c93e11bfe386c71a864903da31ba269c5350a521eec7068e2317f2394c0f68ac688f313c410d8e11086236447028dfb0c9221e2212c5950b0e2f8c0b98482860714cc29484252a66108a078c6bd04d603c2138cd3d295103c61d280f10d2a11e44f386bd0d7e18bc311862b16c63594a4c8ef1054a1e640cc8195031e05d44048805060631ac1388d890da23112181c6950d7e18bc5b1862b1de2188ca4c879919d23254181431da00a40d2181c2a909a61b42154cb6d1906318c5e4849d186909c62789229100a4dda078c479181a5114554829708f23034a228aa905360a440788c3f063a09c47778f1b0332063c0ca862f07062d54a988b9f175e4bf40f58b6b16a2480400688ab060509c635e80f1181a2aa423c944505360a4410c82971b7e30fc18e8fbd01b200e41d08809212e2d9418c82a909f209c2078c31d181a11e4a228aa905360a441c18f21212a42846ea83a50072036485286bd0dea20243908b65217213e40f680f1248609a218ecc0d08f25114554829b2b360a440cc818f032a18bc40e831d1b42080477a919f07421af46ad8df110120c7c5a98131183354c4733431d903a303423c944515520a4479886bd08f23034554881d1e6a06640c781951012511414b831d053618bc03186bf16ca1a3c2dc85bf16a62ebc024950b1359207623c8c0d288a2aa414d820d04063f1c1d290d90072434435e880905222d9460c84f901b20aa418f8271903a09c2554cc0d08f251145f18aa898333064867820321412aa623c8c0d288a4bfc9d58aa9014537567e082031f8d0c3e18794de9ba7377ca224dbf843208348494da1987e3d126adcecd061e3cda69ecd630426356a654cef129321e641d28b6396c64d3410f8219202d2d8e7998f4904263c0237ecb630dfa086438486ff22b11bf665486fd21d2087c8124ca9a1c6087c80f4b6396c61bfc37e94c6988311341b5481fa1da43cc3cc90d28d2731dc1a18c408bff01140ca8a7288f30e94aa78e250c561afc23c8c130d221a4caa784f107ba4fe223cc8090d790f5e2fc85ef1b410c3e10c82011e4507fe23c830f1b7e06141d394451ba633a423b85ff0e4220141eb81ff074205cc19980b3016a352413f802d0a5a14bc3b2c1c50ca11b460f886d083ff511467485fb0bf207fc69e87d302de483a23cc1851b7e20246e9862b074e07fca228d3d0ede2d943a1847919520e9440f430f874e06146df87211ba607fc69e87650c560c3c35f85b9104d0c3e084830e8ecb0e9c6ea430f8c561acc43388950eca0a74513830f1e7d37560b794449b7f06146e983a7288a07fc69e862b02de36fc9424dd3874e51146e5c3a51c4936fe23c86bc9b6f410c7b4821f228936ae2629355071d2c2603d8225089e51e45844da9a23208447a444cb89963aea473ce9d1d2e083c74842fb855a0bec47349c3a292270c8884a7994f251fc6a64da18abe25526cdc4b1071e472c2624d879bd62b0a6b0c957261135367678ebb03b63a5a68dc0ff103d34567b98f5103b63c62689c9570119344671181db1ba134062e68e1c99df07f42f88601004501e629b853309ee01e236cd5950db2) (q (ReplayFast.packedGroup 6 0xc84549817f150a048c548819114fe13b4540417f86320c0c543817f15320dd41b381912abe29fc17182310d0a2a0c08a835104e50b8e1818a87152e0d9c0bf8a99032229fc0b083750b6a0c845498265068a1f342e490df1bfe0d442d082e315050d9e181832106322062190c319152a0c842e6817f15321b841818a87152e4c140918907150a24049a986850a5e1dc454182eb211a4f743a5929301450c8618c8a91008606444af412386062a1c54b83410f8a0c6454a89810b9a00349828ed514fe243c3a5875502b6230405192a30b7221a40848a832936048c5c4431982fe2a643fe832115062a4c54b8303150e0c64548817f15321e0c1b38a850f8a0d041a5924f23ba494453f836f151a12f450f890f1182333a1b3ca93152e0c0c5438319152205fc54c878306ea0d9a190ca93152e0c0c5438319152205fc54c878306f60c84542836789be1474361818715190c861818a8706322a4c54b8a910f8a0d0428689d701450c660bf87ff15310c0e1b3817f15320664548800d10022a520bfc17f150e0c6453f830307510c660bf818f150d0c0e0bf8a87152e0c641a18a8500fa00345458a9510120c0c54989030b4d0c660bf8a87152e0c6435786a915162a4c0218a910642063c03e8a7e864305fc5438367152e0c643548a930d5e2a2c0218a9129ee2a1218cc31912c20c84542817f150e102c1b3c18f14fd0c8618c8321151a0d9c1d58a91152e16a44b5924712c248ac0bf8a870f7e47dc2ea85170a9e1fa454486c32b6a03c4a40826b13c10eae0bf8199150d0d9e0bf8a87152a0d9c1d4c19915210d9e4b59247260a2a5a190c17f150e0c644b5924712c248ac54b8321152a06649828a90864305fc5438a970f7e26044048a9327d219845414319952e1efc49b87770fb60c64548417f952e021c5488215152605fc53f8355068a1aa4132924b152a143405185ad1aa21dda18cc5ad29f10c0e4c0840b26da2a143a78a8284e70e0c53f8a97152a066c006879312be010c54941bf84ca33620c1c50d064105fe0bf8191152105fe0438a968277019c0164087810e04ec1a2817f0b52060c1aa93f32426376c3a59537014648bc569807d1599060e54e8353268621242a4953d155d05fe0c1830d0ad605fc517811f01fe143494b80a3068a1bbc07341a18ad60c343c3939d023e4a5ca988cbe830705fc424811f0b522abc4e493f3114603fc1838af102a632fc18c88ee82ff2e4c1aa88ef0a121d2c1a28edd155d04ee1b38087810e06345418353268621242a4953d1529021e04387e3070617344094087966a1e5415385a90f7e00240c68a8512fe0d041a781830a1a482c5178c8d01461d443ac89370a92464494089030efa48ac3f6868911f222941308300801722740514009810e002c4ec81a100120ea409d89cb0a1a028c2d28549232250549f98905132e267c33784fd11dd04ee0d0800d010d002e0d08087001600344e5400b810e06841d483ad0016267c4e985a900fa1ff44d789c50b4e1a9c26184528017068400589a7010e13ac1d689d302b216f42d48ba90f8a240c47a91f710c64e02005c1950013274c00589970012276404381a11306154c2de84eb075647dc481879d139620044d38345088d002e00489d9010e06844c1855309d60eb44e985a923ee240c5d483be8013021c4c1813b136606fc05c80092a5a26bc9da91b1138a28244d54009930604ec0058009037e030442388b70172068404385cd0b7a17ac2f383a909d60eb448189050816235c4cf89d30b521efc47a817f0fde1b0c36686f500fa26bc6cd8952837f0684043849d132e25f427583ab037e0c0c3ba89cb04e6240c50e840b134e4fa44cf4273810e154c1394303821e154c2de882311e625e448187e90ae6518a0dfc1a1010e154c2de84eb075606fc4818273a3ee274a09dc1a1021e021c2a983ab0b7a13ac13988f30eea272c09d87e70d9224fc4e2898f10121b1c4d34273810e154c48182730bae12e44d5413b8342021c08785530b7a13ac1d583ad027625cc4798497134e1dd425e89cb10122712139c1a1021e021c2a9897d10aa240ca9691910bae26bc33f80a2837f043c8ee88f30fce25720d0c0870342269c4e981bf130623b448788c12042263a0dfc18d131106860c78988810f26fc0df89d304e627144df8087134e06844ec8355032e260c0878792834306844e587ff137d09ce0d089cb100e26fa0d0c9bf034227140218191135e04a44c441a186061de44cb827313b206844c18087134e274c4df8191131256641dfce0f133d0c0e4df81bf010e269c4e981a113060bdc1d48a11014615644df897d09d60eac2e1810f0252176c2939453135e20c432e86e5135509ce04389a70342260c4e989bf17ca06fe0c889888343065c4df4087833226fa03cc61f00f2553c1398be300f306fc14785990b0e05ec27880890eb606fc14893e10b2e0c0c29a820f010e08c41df83270ff6028411585350a520684aa087bb009e02240d2822f00f2024c0cb819510250c663198932860706fc27880890eb60a3c1488bfe837f0c0c70b85870c3a166471d8471010e05ec1158dd10342388c14d8533055608c41178e5b1b16190403081bf10ee224c8f3822d0632392a181c61d060608ac23880868607109445585350a6e068416f85950b0e13c4044875b0c3a) (ReplayFast.packedGroup 6 0x46fc57142c7a3ca16ec0bd82c70e56146a32ac7290add188e11789ee8a533fec0ee8e82893f1ccc81b447984d62ae2219cde1110e1a3219dd47d17a1082e78a8f6128123d7a08dc2e50e520cec4f74103900e0b9408182cb0e5209ac08d819b0866056c3fe820b08f227bc117919b11c614dc2a08543024a127c8f192df02ea541c2d087630e8e20aa24fc22b046206a43e881f7066a1cbc31182a488f30b94394810304d6046c0cd84330416056c2868cbb14b205cc4cd928f054a4b7c33087630fa239d451289d50ce211e4117822b093e238a23cc72911d637c42cd905305ca09ac33f84e1001e0e14a36420b845a0dcc4f78a5908f1046e1728729023608b419d865513dd046e172872904d6046ca9881430caa0a744f7818b0ffa299c11794610a5227aa08dc89d05ca040c394826b0d8e479436981b306761ff43308053046208bc11593ad252e046c105873313d612b4372872f17651b964f586e514ee3d9a372c4b301460cfc1a28cdf17d6323ca0b8ce68d8f0b94081872904d619544f7818b046208bc11587fd11b61ccc39783b301fe4eb494b84ad24f2046c2f384b28cab0b940818a5902e64b7c105c2e501fe0634286810305961ca40b08529045a08cc19d89ef054a0a744b2817725f60ca49b7804512161984399872f195e2e3c55d947907fe101c64b8ea704163b62294c2e5038e1ff42b5810305961ca413587d1144a1c7c399872f0f7627542949531027a14b411595870ca2062c1d983ed07d212cc1c2944f0bcd14b64b284a912ae1e149ae452985ca1ff4081872904d64eb493c8651045608d419d84ad11d632bc259838528da179a219c1032a624794330826b067608b44038733045e08c40cd946904d610ca19dc655100e1cbc19d4433888e003a19dc1030da654c40d980530caa479433087330a1a00bc394826b0e3e134c19d863d0336526c2c485a30a520f5c4aa852d094e10ca31ed2970a86130219dc7fd04d60a4419d86c7070218f4a3b46c798b21a3e4f5949286771434acd826b031a056ca4d833b0b12168c1eb8a4d0db610ce007833f068a0eb466f8ccd19aa10cc7f646618cf635fa32ac1b300a654c48f2826b09ba4eb43998d6f04d61ca408191e50da654c40d984dd032e0634399802f0e5e1c7c2698bdd0caa08941068eab218a29f486146558caa39ac7b68f71080207c462d8b9505d630aa32ac20f1e4a3c9c730844b07fe07c462a44d389a63d647338f611eb63d7c7ae844b03e20daa269c4d3042245748b18c69229e31048ab44d3a16e3a9453e90b487af162486b418b9b6e062c11282211e09062ea2c903282071ca41eb84d302de1ca41eb810309a602cc05a85bb0abe1b4c3b182cb04d619543fe8173038e280c330801f09ee042c98495070cfe062c485467f888e2ae2330c1c7142a4b7a32ac55f008609ac0cd455f89a61b4c3b182cb04d616ec07f818d016a02cc0e3829d0ffa05bc2af89eb070223ac8f19377137616822afce750b7609fc2c7801b0ea6393c33044d385960f2c4f784d30b7603fc14e8a6702f5134e4f7822f045a010c1358a1b0b76526c149816d03360cdc47191e30ca90f2e8f2873308fd040e1eb80430e5209ac26e810309a6479414d83ca89a7010c135881313de037c37081a9045a37bc3fd876f0e6627042db95468207137416586d301be134c6f3829d09e216dc9d7810302c21d7a081c2931376379c96f85b7275e057490640df8b161d0c3b781030ac222549d794af09de0a1c06f952287af010c394826b21f620ac2af87470046163c3e688130b3e162c87d87330ea619c41eb891900564c549bc455f8cfe157a330c67129e5157e330873321f61ca423f93bf23ca0a944f780550e5e1a3c1ed855f0b6e1eec3a983ce8d1f159c98a89550f0207e4011467f8da63892330c72904d613743308647105627bc8f2828f079716ec1e54661808609ac409822d046243ec3fd87890f1a163c01146478da6190607f82a48c4719444ea461f87562ae230ec35306a22aca2f5cbd71969179e55a835306a22f322ead11122460884815454f8e8202840cd88e3016a280a299d1e500a2160c3a0400f8966003a294c37328dd149e42b8f08801f024c5b0800e8a3f4ca412e451792261c5c1188b8f0a2e07a40e888e68a2f13b428b81dd192e3a0228bcff3041e13f679781e903a23a5a276d0012092077474544eb89d613b41088225214913b678f820f1b5113ae8568f51041a4462018c405124620e4018447188e22dec5fd835719351276a219070892f40d41b5903c88f305cc96f447196f6330a229cfa91f42083c7c7444782460bcc1748ab4884b3abc79a90e721ca3e4c71b90e0877f0bb454943ada74a2a121d5d3ef02450ea6091810f02222a72138c2712952086410f8d9e86df1a6c3478ac085c70d143ab427384e61ffc0c885cd05c62ac45a7834d042a102c94e806485c709cc0c885cd05c62acc10a8065069e0d9e286851e85c7048c139834102b20d342e695012a2a37a440382f300ca1c0460b8aca84e7048c0c8827315622abc3e2834105ee0b8c4018aad06ce1d2c2918a9a86cf422c0518ffd0cbe2a6a171c3831566085440842738706048c1718273042a010c3238b2485c7048c4018273867e09cc9488b4a84e702548ee88b9069a5664aaa8b4482470c0c5438319152a)))) (q (q (ReplayFast.packedGroup 6 0x6342e485f90f9607246e685350a7e4daca6589dd04b9000e38f81030e66065c1ec806f1976069c5fb818d0b921f8c39786d30e5204b413586f500ee27044b28caf171e37342cd89b10db6532c671825d0f7227d419d848d0bc624b44988837108a50cca39840700ba24740018082834f0dd40b087d11e0d01be081819707b21c7c394806f06ea0cf4209406f816602d4081818d0e66065c1ec872f0e3e1b4c394800904d601bc01081ab034e06a43048caf01fe0a8c3b792d7012210ec3f5823911d6118c69f819f078d118e5028c2713e110ee0d481a7004203544fa8ce3067634fc2468a0680df040c0cb83d90b921ca4037843b0f96291c116940f1b9903d65948b2d01bf0034553406f8b7602cc081818d0e66065c1ec872f0e3e1b4c394800900ee2704657806f003e03d406f8d81005646a4a4480d519c6379c0a4811d884e106a06fc1030e521ccc0cb83d900de057400f86d300ee25944e085bb016606342e4871f001209ac232875f0fea26c436d80d504ba1ee44de80df236901be369807712ca270405980b5031a1724399872f0e3e00b408e8a41093e118c037856924b501be23280b3016a17241ed856100de22049fc84fd8fea0972231c02d08c6255c2b083da893f00b45208caf12ca172401589f71b9a522411c8ce3290e106e135841b05c611e421ecafb091a237a20dcd3f28f22aea209d19d1e0d0f66004826b102505a636681690d610ace23593de8207002413584dd062a1ca40814237868a2c52081c72f0dea01b411581030ade4794a98821f846e087c82f91171b8a3aec30d9112846f419c89a8ec5122a44a210fc2251cca3c4c7a793271e95040e036822f045a08c4397826b0e6601b40d486d30142087c0818427046e010c2c1804d11e2379a11bc19b1026238c9208543190e3732081c1030a65087e94781038086153a036c7410da613aa004c00908f2201c081825f00121ff4036850d043e30dc63b8c710cfe321210fc25f02db0e5c45f924702da31e48c88c7282db2dc46189191185d00263998009035a040c0b683130e521cbc2b787410c8e08ac2af95870c3105b600482cb020605b410f8221035a1ca4397819f012608dc2b382b303a2419c6e88f190f563582159c093226a0b5c72987ab295a4b8c20d419f8442067c11586f903d2074474e419f8442081c0d68b8f03d23aaa0b6c009035a040c21e87290e5e067c3d5872f0e52002416586f5012608dc0b683f5295a4ca49718ba7083505b66c48807001206b413584a90a3606a4116822f033604140b68a3a846f08aca088d84833f34fc115947303d22e3a004c807001100be3698c1880131cbc0048103005e02ee23c806d8a1a097c1a28c7118ee30dc2a487fd13fe3212017c06d005e11e2036c50d23ca1b4ca9881b300a60b1c3308313052e1ccc21380070dde51e46818c56805f1e5437a9029093e40e43d9871f0e5240fc81e903b0c2618ec3448d8f0cce246c42788fd0d9a12347c0823504723fe4819835324050026004810501fe040c05d802f0a1a0b2c13587330e521cbc0cf80931b5a02342b38bed004201b42119441046e19543a0822d0a9d08de036806b00421cbc39487330e3e09ac3d987ab12ae194427a8dbb12de36c46bd858f091a335419f8d04833f1ca439783d90e661c7c07c8105005e145c294863b046e39fc7458c970f660a2c3448611035208bc11584131d1e39f46fb8e6d1cee1f5c39d82b3091a018452f819e846f03fc394872f07b200bc0ee8237038d0f660b982d6846f08ac0b984a8838f1ca439780110e6614a438f851709da3df4107848d1fe608b411b4011845e08d40084009820602ec017850d038e1ca43978009045e0f1e11a8c9700232e3c27681dd146500263978729001239b46408f8304560f1a004c7330e521cbc29480110a2e1e5437a848d001239fc7458e890f66089434486110c763a3c72f86cd0fae24b4495891f1222199435883f507fe11141ec8e848013004400484fd062608da294ccaf045629aa28bc8df209a08ac107901289fb278c1158740846f004413582370335002611682330e8232bc5c788df0626002211bd46911c6502c2a09276802308dc38d85168013471c0ee8fad1fe63df402e809b1bc200240518319002224b2209c22d045614a482041c78176071c18982a50626040c39486550e82157cac341c7820602ec3988da30eb212c40e382a50126159c6c4826b09fa1e9c0cd84130096290a3acc7310176040c399902c8e6302ec399851b812619ec2b3850d05961c7c3d987ab054606ac27e841300960504458808d0a8a01ac27a89bb0ca2163a27ec0930cf6159c13594ad084612a42a0819b063b08b411788e2805f0b2c3ca9029093e369c189871f0e521cbc3d587b7207a40e427e895726120234781802f00960c7227ed039207a12c474084fd045608d43dc8ce3095a49e4246940a8177143408191e50da654c40d98053058e146c3308313052e1ccc05d872b8dde399c38bcd0316191bbe8f280070dcb1b9476587290e5e2c248a746e594fa3b4c9798e72800f001c8a58fdf27ae456a330cf490cc23aec889873314fa445228dc50d0a361ff4135825f160a1b1e5a08adf169e028c33fc54913fd146e163959b23ca143413583450686146c330873315f20edc7a191248a370a24189819b02b6) (ReplayFast.packedGroup 6 0x3fc4a28fe0879744548aa9141079641b21ecd4ff02e64a5a1e5c2ad03b630e45dc83551851027e2b5812d0f2a000c08086290c6618bc8f280170002183c2fb85f104d61bd41e581b10626227426087330e3e14fc21180ff013e18f42c493470122129c02d806706d608341ec915b1eb6455c8a58fdf08a225121ecc4b3014650347ed82ad0aaa17aa1b5c36b0966028c1ec838507d208948bb916b1fd50fa67b28f691dee3dac225894487b30ca47b78e691ea90dae1ec822506d63d321ecd181210a1adc701436b844a1aac78b82c383b6380a111d59b1041082ea77817a8203005c001826b10261da40cd83130c8102b6ac3851e810b000c33a819f0175005e00185ef04d6010c0808017010a065c5fb928f0392201c26e8d430e82160c02682a50c4a0b0a042c0170902005c08087330086000413586f5046208bc11580850e5202b20b4cb03068a2d2a056c56f0766062c57380ad02d2088c78a8f03039a082a111c223089e366481e4169972241c481d848d039a2f02056c385015a08946fe8b90815b0e14056822117222f542468bc0815b3bec78682ad0b09005e080873300860004001826b23ca18bc31986290e3e201c00b8169045e08ac04280ad041a0ca47aa8a691e9a3ba47a88f530fae12346934329844a44a489a8f99107a44c2106d1151e92446c88c881b20bd02b61358807015905a605684ea823745947b18211217d005e001862f008617dc2f7826b032e2964aa6804f272a13746fb8016820309ac40381970629027e4d69477003a07f408d401789d62fdca6589de800309ac1a4822d046608e411d8381002e1ca40008733000609ac0b4809f100e18cc08041698cea18a4080c0ad0e81027e001860f04d6201c04f80ad832e137204fc043062e1bd43a084eb015a47940cb809f251e445c82f9113264e132a000c349045a005c394826b07020c5c11d82390006183c37a87330e5e04048f28633000202b404f91172236429488a84331f2902b68569139226a3e642199130813f083c85590b11c923e2c85790a70fae18ec344848d089605a2000c26b000608b411c823b002e1ca408086332a4201e48f288130f2a1cbc3998381062e08cc30785f70dea00040d8809e800302b4000905121723e3403081a783b64dea000c0ad0d1600048aa845322be4194346848d27fd000634581a71f0e3e7c7d28f9d03b6112c701800106d5069e92f809b20da41cca4a81f4815b41c47d1925f22b9027e8f287950702027c5ee819b01ee03fc22480ad005a016c0d3820f044a3c947968f27283e3bba0d3cbdd034e08348618f91107a43120d3cd151c063c6204fc09f02e60a8204fd1e507020ca413f8df702ee027c0cd89f7020604741a281a715f62bdc1ebc4b915fd069e35b820f0fae431a08ecadf05ce2c12081ce21157104061358003045a005c39488130e5e0e044f78965278a0b2c3b4829f0c6e0a9419481790ebd020e0bb9398802f09ac00b8315100e09ac0cd801784d6065c189881280133d7c35794b480071ccc00187290206020c0d48231045a08bc115872f023a0f048f181a7268a0ecc573800903fa270400a8dcd123226c4328959b0202050c1f488b10835002608180ff023a020c11687cb1b9a14fc29a85430a5e08bc11883c123c64d140d388030e5e08ac00187290206002413580170e96304c6c08503079e46cc3b8853f0a5e062c1d9825f031a057423892df05ca052421584b313ea3dfc69f8c62802f0474041822d0f96373429f85350a5e18041178729000608c41e081a715ce0ecc8f193450b921cbc1158103054a0a8c143801701c216840a489e50856106a1e0c1a903f23c1a0d3c103010604740d98053002e0054a98872f23ca109c394800308fe200c116812d001209ac12f81fd190e18046e682870a5e150c0a882e5052e143c0c681a708fe3d1c19e83c1160a0d0c5ef43c1867e0d1466f899907d90cf61e08fde823b040c0cb83d882370e0434740838206065c38f811d001209ac19e808306ea204a041c71f023a040c0968729000627bc8f281b300a6046c036829701060a247a383d7067a0d243979531084e4e2c23f800904d6097c0c683ed19a20d0c69443edaaa6243c4608395172a2c145ef893d17e10cf6081818d06790f5e78783c1a2ae452c1e0915a867b1ca400189ef023601b40d9801500260b2c03c810301aa09743dc81c90c9a26f208ec729000627bc08d806d05120a5c0d2826b023a08e4069833307ae524a041c729000627bca9891e50e5e109c08d847f02060024041833c87af27ac1eb859b0db626c21ebcdcd0d42270219ec729000627bc08d806d05120ccc8f28103052e4e2c0d980532a6209ac0d3c0a313ea01ba041c9ef2a6201b414b81b300a6020a08ed345095a166c21f853f07da1d24306408384720d248f2872f084e4e2c23f826b031a020ca2893448107097c05184b3072a22fc923919100de0d14694406f8dca340a001c72902060024369871f0e661cbc0cb83d90b9201bc65d8bf7034e000c116823304721fd44b28caf19c6020c19e83d70d424dbc3af804502390cf63698197031a32ec5fb8caf19c6020c135833d25962de41e3cb392712028c8c8800d120a2a848fc9302867b259422140838b3a26a4255804500a20472001c71f02061ccc0cb83d900de32ec0d3800317ee)) (q (ReplayFast.packedGroup 6 0x4c4c00180010bde0dfc0e481dd04b9071e0b7806e804301bc0b7806f0e5201a413581a700420004989819a80d308bc0e3402184d601bc0d387290e3e081c984928f008a024c00f802100d216ec105819b06fe285a105c7fd0e521ccc135859d0b3e11ec9e783c50005081e0b6822d045e0776050816f033644bc9208c86838f4ca40b641a784d6068e0cb88030317201c090c191008617340904125824a2c5a0b6d473192e08841038eaa824b2b2c03f812280df01bc401806f032e201c03781910086173413581218246327c10a8681164904763998729076501be03784a882032bfc7bb8aa0813f2fc467c406f845608bc118810100de09ac39987290e5e0ecc04f819b15ce11e408e81490879047616b856f0ef6076c0f39001044a149a080c26b031a056c39484a9045e4c4c00080f50ffa13742b740f584d600043fe831480df1ca4037409f895616242ce820a80df09ac4f781a9046208b41178733076601bca3484ab095a066c2c4859d08820fbc07e817a80df27bc116822b045e08c413584b100de066c04f85bb01fe0b5204fc9ef046208b4117822b00de062c04f80bb963a2a941aa800d164a1ff4590409f93de09ac118822d045e08ac037819b010a27bc13580012022204a042c7fd01ea12d49cd406f896209ac0c6815b11c64c4c2a1800112ee0b8c3fe831509ba083200bc2870545003e19e9106800f1cbc394858b0b7605dc0038009800618dc07f9537031a00043fe819704d6005c007822f047213ac6f89493001211c200bc12d02920a24037833d1e8d003e0c6819700021b84135800f00122ce4051937f2295003e275822b0419001e0bb85bb0006065c394872f0c6e03fca9b818d0b1200042fb812d0c1e09ac37a8007045a08bc115934513ea4fc40fb828904fe06c4016805b06d600241948f551e963bcc534894480132fbc006925710b633e2003c58b04d6001c6f889f4800f0004135837513e9000600381910001001e00080030bee09ac0038017001e1c7c394872f10260024116822f04560c748cd85310a8604943b486370f760b9498b8085013e27d2042c0030e5e1ca43b4863700a20b5c05d808509da04041128e5e80131ca439788d312ca27bc2e580030bee17cc2f787690c6e002402882e50f6e1eac6898df3010a325c05d810183ba071a007c0070002000c2fb826b0e521cbc40987690c6e003c080837326c208bc19989ef04fe014450a41018002056c2e580030be617c4a1a811d050e040402a82a2823b009427b81fd13de05dc3af410182b6000c2fb85f3050e285c151822d02e627ba007c26b1026000c2f985f70002001c39787690e5218dc00487ab0f6e1ccc00b85cb0a6e15040908125001e50d414382a300aa00b468992791a1a370c97585bb079d003e00185ef0be617dc00080070e5e09ac40987690e5218dc004853d02420b94399871f002e097c77f809f07a6012c1e683d5001e34fc0b686c6813f059c1b993b728d628ea004d497054a46d402a8a150a6236e2003c001031a000c2fb8001000e033413580c7045e08d411c815b031200240d8833501a6343c11e8633102647946d986290c5e183c3998427013e132c2648672813f1ccc8f280030c52001c11c8001018e034c135823502b6062400481b11a1e109c2fb80cd066a28b40858633102636cc04f8100801317dc76481b1142d001e001863304d6000440991e51b6618a42fb8007045a238c2988543024a23943dd87250e6650040d88a0303ee028470c89f50e55001e001800100f2172c2f7800711c614c42a18df30e3e0972003c73304d6000c000881304660dcca1a809f03620d2431991e51b6618a431780790b96183c004817702e652b49b78427088a001c3398101820229e45868d4c8203111c23c4007884e001ca3c82e50512068c5b08b0d24662c3a004c00304d600044098373013e06c431991e51b6618a431780790b9611fc00482950f561edc68984270e550026001862f04d60004409823304760dcc04f820d088e0022037c06f01450026001862f23ca11fc13581b10c6636cc31485f70be6040400f80f9011a469c58286ef001104061438df70542003c2b3845c813f09ac4fa4017831a000613580171026005c135819b0006040431486330c5e479400085ef04d61bd4096856b013e013c18984c10e661c7c29f8423034e03fc08e863d02ee4ca49a380ad235211141ec8fd3226e251489343d987b211248bf9169087641ea1ecc3d92309112622289451fe23fa47db843b8fae0ab456f43d9a2e6463c7d583851bf9047637a826b000617bc00081010c5e18cc314809f06261ccc38f81a723ca130429f856b0846013c09687950c1e03fc31e817726524d1c04880ad2352016c22283d908760b0c21f83ff023a3eec6a3908e823b11144a28fb90fae047455d443fa10e25147da443b888a10ec89989451fa110ee22283ff087e251421d8fd4887f44f46a38fd8887711143eb894515be33c430e8fcc87b30f2c892911f1f2e44ac8969129091a1f5c57d861d15bd0f2e161907d210241fc83b8f890fae0e14682848d20f1069e8f28313098214fc2b584230a86013c096879507b20f2c07f863d012202b402d844507d20fb42098433229e069c835443380822514910916688273f8c0d38fb287db447488989451f950fa68b0914d025a) (q (ReplayFast.packedGroup 6 0x6940279573015a05744098021033500ae8f288690da6183c2f680a3296e003c1f6802b1b3a123467a82f518c100ae0158f9d091a2e748078d24805700ac7f08f7b0c7637841ff93ba805725142199160801f00ac8aa915b22ae003c7ef914b0d5e0a2402084fb222a03cc3cc8851105a1d82015c0bb091a066c183900f0202005c5948b3115fa2cb200fc01100720b2c8f287370da6183c02780af038e1cbc3998079035a09ac12f86f50fc61ff4034818d0056007c042817700dd02ee7d1844b1f3902160968869088a0fa41f6806d0c7605242139479172a0e5c45d88bd117e2224480924704521a24365892d1256247c48886690cca1ac49828d1919a6329200fc1c70072004439b804f0e661ff4034802b031a04b43f181a70da6183c2f985ef015e1cbc8f281ad04be1bd417282a1050e007c01280d714b205dc0e4844523520fa406a825d069201b404281db08f20e4c45d888904521a246c792d91b390216a06906b1a623eca036d15b1fbe25148a5402b831a1ccc00881a523ca1cdc434804f04d64784ab9837b005605b403687fd014604047ed8085017501b68ad8fdf25e6452a034c01123ca21a43978733034a09ac0cd81dd084e01a4ab980ac80d300448f2826b01ea13743394039838e1cbc399801123ca09ac03687fd0236566c01c91e11b0201a208dc26b01fe03e4082819f033501b600881c70e5e1ccc0d2826b000255cc03680ff020a02b40cd406da3ca00e46a5881280733c3ca4891e503d200e4036811b014613eca5b8211229d01b68f2847f0c660a5c0369531084e134a0f4cf0f23ca3d7c7ac8f5d0c22112c1ff804101460ef468188cb0c660a5c148884d005e01b497e8f4483bb066c6c48dad02b60dfc51d41c784d627d40d3d35b013e00020cfc01101fe069413580ad02e601a20b6c0cb1bed02b60ad8a22813f0dd4aaf406f8da617bc0278bf70bda4dbc0e484fc80d3137418a84ea80430c24807829113e5004613586f500de008409680ad0e3e1ccc394872f195e25945c780110f2a1ff42b58001054e047c1868a3d0f0e1d043dd82cb0a1201a4671809f13e60a4c1fe80450a5a33dc4ea83f50d0e05b431d848d0d9a24b448f88a70cda0bfc171877a82db2f4419d820f0442404a04fc509046623ac0c6801797fa5424726401180de004400b809f02bb02d405981c0813f01bc010801700d21c7c05681a704d609741bd881280d30c1c11a82392652121407f83fc802f004416580ad0e521cbc5c78733195e1c7c01081a700de09ac00180010bde027c318846508ea0f1400b88eb02ba08d49948069080e0634aaf8b9513320d1469f8c27177d05760b6825c802f000c2f98001015a1ca44b2806f0fea0dd42d0815d02e2005a0b6c23329fe23ac0b68407031a557c0cf409f800617bc00880ad0e521cbc5c78733195e0084135802b013e08cca7f88eb02da109c2038df1031a067e57b92af1545027e008809f276a02b43948ce30e6600ac39780030c6e17dc2f78001088a0b2c5c78caf0e3e008403786f504ba1fdc1bf8375016a16ec05980ff08f627f424f859d003e50e41468741033e0fcc1fa81c71a56513c24b92db0939071e1358729015a069c3978b8f0e6632bc38f82e308f22f7c0f381db0686400c2468d04833f02b439489650e6632bc397871f00421514a1985690835027e394872f000618dc3a58733002200ac0109393000202b45c78caf034e01bc135825f04724ca403488eb1b9a109c203852f0a861dc40c680ff2abe054423889f5172a0b944c987a0802302b4394872f171e1ccc657806f17ee027c00185ef0392071c994939500d201442038427157634fc0cf8010838f027c0378bf7000617bc0e485f304d6069c409802101fe063452c8729015a1ccc657872f0e3e09741ba92df050e0a8c318876d0292109c1e3409f84d6069c4098021031a1ca40568733195e1c7c08f8307279e1e3c1bd859b05c223ac11a84ab038e02ec04f41c7810a204a056c1a700de028405681c70041040e1358b951e86027c9da83d715f502b6056806f045608bc11881a90042000c00085f10b9201dc39987cd12ee14d429f9425095a006c22140ad8e52008403780a1045a08ac11880ad0b76040c08f830728ba14d429d816f07ca131c7204103804201bc0ee8d810e5e0634116822b046202b40d3826b04be000c00085f10c6e01dc3a587330ffa4fc44bb852f0a7e1dc414684230206513c0f48993040e2ef45f787a0840f01f456141e9979201f463a410382d2040c0f4834505ea2b7c2ea86d906a24b9a0f4cb950cc61b641778ace83bb01bc116822b046202b42dd81dd000600042f885c900ee1f344bb81610a6a1d7a0eec06f014200840d381c7a02209ac40993cf06e2321a010c1a700de09ac39481c7004201440ee89650336172c103931306f205dc3af81e9276e1814304831b29461f4a0f4c1dd2ae6081a0eec06f0042014413581a7038e07a2010c1c7034e01bc13581dd004207a60d4822d045e028451d819a80430774010826b00f61ccc397842716c201bc0d38729038e066c103931306f208d49ca88eb005637c48f083ad067e0d3c69f8aca83bb008403d87330e5e109c394801303ba08bc11a8caf171e101c55d81e9002234fa103c72904d6000407a87fd09ba1d020eec1a704d6066c037871f038e) (ReplayFast.packedGroup 6 0xed457b80af1c5e389c97684070aee38c422a846b15f101b60b080390f9a2bfc56785c9260a241c480806f0246066c8cb940706ee1d2c051929309e216e4248852f0a62029c92c40398072028c2868b0300de01e201cc0bb15fe15242d28b0700da2b3ca0a8aa1031a02ec57f8549160e16940368acf282a2a840ad922d15c61dfc8c8890511ae240c915890709d21704091807902222c14429934327060f7c1a486c30202041407a8af9017a0b9442f807b16c200e457d80730cf61c441da86af145100e60ad810501ea2be458387bf120a235c481922b0176034c01c40bd81762bfc2a48b070b4a01b456794151542056c9168ae3160a4d0c1a4877f2322240c91593830d86040408280f515f2048c3e887bf120e13a42e0811110a6241446b811b017a2bec01cc039086e16242178102817b01b45678b0701762bfc2a480790b4a50545508b0526860d249168ae32322241446b89070efe13a42e081230222214c481922b2706056c3e886c30202046c9b08531020a150c9ce80f515f247e42448073091e0f8424a810315ee05dc9529315017a1afc1488ee68237056c08280f515f20f7c03c839d017626940c480d315f6122424783e115ee159c08185870a8a1e1451289d52621040e082949b015e252a080c9a50202031c06693b7066a042a080c15b134a059451d8afb03ee01cc0d3825880db02ec03680790202066a036c0bb15fe1694081806d15c5040e07f81a101d301bc58140bb960a040c09088071602159405d8acf032203a205dc1570146040c4038b0102362be435385af160e1efc4d281911542065c05d874b0fb22584205874f15c5055e286810282432bec40380728237010c08d807315f5046e0218b01099e065c09180790aca2c140c8811b154203a4567815725f2218c8fc953d160e2c143df85ad02421f643a580ba82af2c1c1a4815717f9046e021807315f6040c2b28191154205645718b0101d22b3c08d830926b60904a71411b82b22b8c021807315f6231c91240e9832e048c5508b070f7e499c1ae8e570af602e408d80e9239a2bdc1ef85570e1d046e5508b0724ce15fc2ba936d12c223a446a8855265a2b8c0cb8123021e16d43df8af90d4e1f643a592930146153408d845b128613fa08dc0a30a9a0ed427d83b7171a04d2039c16d090e2c045838103023606440cb80731541046e28680a3090e064408d407382461bac571816106da17140cb935b04f201e413688210aca1e1c18488c70b2e01cc754841082db2c1c5828b010d92121c57f82c50a2a2c0490a8bba82432c043548b0482372b3c5508b07160a499c2bf857b0aea1efc72b932d15c605842da856526da25849fa926d022a1dfc4d28afb0d92065c091854d09764e5c57b83df0916046c57c84d90d521efc3ec8dd70e96194c211842b078a01ec3a988cd0271046e4b0893511aa1a9c5be84590432412a081c19700f104064d29573015a2c140c88aff2322241459a8ae323f2056c08280f5264a2be207ac5bb255502ee05d8ae3160a16b4583807915424fcc57f88071602102c8c940bb933a01e2042c50d00f302145818079102102160c8881280f31e54090819a80df06340cb8aa1001a2bfa036cb0715fe4fcc0c68aa080733c748d68f42805f2c1457f80e525422e9200dc7951031003e0c8881880132aec25f8ac2800f1ca40004003a3ca1c5c0174001802201e48f281a50dea003c116822b007204b400186d30e6e013caa0954d014217c430782cb01fe11142dd81fd02c20f9407b801b0002016c3e693f127320a244fb800707d201b41f6800922a641d41ff81db157500263cc82c30826251483540078072004400186d30be2003c05081fd01ee013c0d291e500f20584aa685bb059608ac1f280010f9a4e644fb822d27e20a2411887370ffa006c02d80ff031a08bc9da8043088a183caa0812d04d61bd4003800902060d147108adf05ce01bc7cb912b223e12341a88c1080df25147eb8fd31ef212341ff8d168013111400483d90f320f2c161843e80133f444a29124800f0044001800f0da617c405081fd045a08ac01c83e500024fc4144807902c255342dd804f05961f349cc87e3034a006c02d95410e6e08c437a8009000e4622004c0390022000c36985f1001e02840fe80f7009e06948f2807902c255342dd82cb04560f9400087cd273227dc11693f1051208c439b87fd031a08bc9da80432a82040c1a28adf1c420b9c89e91371f36123468b83ff2259001e899918b230a421c34481db2669000e01c800f045a00448f2826b01fe566c163806f0006000431986291b9a1ccc297853f08460024003947713e901be3998039001e004407f822b07ca047c115822d23ca0c1c242945d02a214fca989533084617c46d281fc80d316d4a3b40398072200c135818a8073003c13580690072066a034c26b0336004400186290be20004007822b045e08c48f2826b0dea03d43fe924109ba01dc0fe8d89043d00e6093831c801f1c7c007402b8da6013c607402186123962007c1c7002247940079163217a08447b0873710d2459c8a89163217a08447b080a309f605cc7f2400f84d6068c007401f832e0482007c03902e6004401c81a7009e1cdc0e3872f0e660694135825f0dea007c0009573015a05b41cc802107ee17b4369860f23ca00ac007806c8043))))) (q (q (q (ReplayFast.packedGroup 6 0x71caa08ac10ce219d40508a4517621c8c03c828b0f5a1f3c306869f27f10a2e338867521f60a2caa082a50f521cbc3918ac117620284522817102f2298c4a4869f0dae1832008c01110b10a2e145872f10b10a2e33a81b300a609b61368287874e0402136d1e514c21dac051426b868a0df2103c2071ee504ee022809d027500de7318f391e7a00dc78842219f923f1c1108fae84bb02840b793f92472144a062c1fd1ada478c90c40c384c6181a002c0c3000a031211ec80d1a0108ee8ca91e284731cb427242338cb2181a118c21b041e3ef2117cac119221b4caa0863303f108b61008eaa84273f0c1008fc88407439c8ae86ff22c507e653d81f91f0a262c58c41f990ca086c10090cc83cb15c48b241dd8e421c54a798a26833b000caa7813281c3364c70984fb1c0d0356766830f1ab5000e09991e502660a3c07882910c5e0e9c0ce85bb032a28340cc9477031e566c9d4817b074231ac39380e11ba61cfc90382871706203c3c3828f141a0a2412c825500e20b44a1180d5147e2c345cf8ea51d5e080c001419d8b6e1b3a099c3a7045a01fca2288590d2a08bc078862b2696219c4048df50b6e105a03fc22d03fe05bc03f80f10c56119c34a92050d72219c19883dd10122f3c6fa407f82ee063c1d283a102de07fc050822d074e1c8c5d881c7066204cc05a885d04fe27e403f94b300d6096c0ce81dc835731e4618927118ed0676417899080ff04cc05a83a70e4607fc5d881c702ee0284198822d02e609fc0b792390ebe07e40ca818f03321d140d584b703ba01fc1d383a5096e084c6258dc9084e128c0ce864b00e6079441481d91fe907760c7819902db2b0c03e8a9a80ff048c03f8b0f00fa2a8a099c3a7176205dc0b7872303fe071c198875f0b4207e40b98195031e06641d283a1045a1d14ac384b702da04cc31288670c8a192c12d80ab00de08cc44b8b3704622a3c0f282390fe2077211cc2f900fe2d9c8184233a3ae08b2099c22d03320e9c5d8817702de1c8c0ff81c706621d7cac3816d096e07e422185a1074206540c783a50d4a04cc118842709aa02ac660852f2ab2203a0b6c3a70f5e20243d88cb902d908c659b8c4918c508b60ff821f01e216ec0ca83a70d2a08bc11685970b22166c1988c87058208e45068801100a0a2c373924d16c6335c6548d890da22b1a116c21f045e03c42dd8dcb02f603741ee821f045e1a5407885bb074e09c40bd847308be48a4082822d04f20a0411883a7043e03c41d28b630b76063c0ca8199035632a411d807d047a2cf41198c75175a0bb4658423d81e20e9c4048a2718ea393c4c8423b843e03c42dd8195047620241198bc7077e2b6a11dcac716ba0bb45ec4239a40a0cc49074233874a087c4048971100203c434a822f058249341198467086a3502119c0f1074e09c46b2949910ba470c22f86fc8463283c926422f8b3e164c2cc858d065e48a2116c0a126a1085e10b92c8843f0e9410f42298f9a321a10bc5f50442085c875421f874e389442c4213a2fa07ac8f642119582083642c81ad81422ec439181ac83d343c40f487050df645c20f4c1e922dd00c630a803081f703ec464420b8b1216ec8d04209861a403a103cf191eda39ac01bc037121907a637f917483bb2d6c5d1800d16b1076e2dd832c834f1cbc3da868282cf059c1b98c1f122e0ce20c4c5e7157105b69d084c500dd04ce3688ddc80e701cc0998165834e2d12099c073031e098c0998c49158d04ce039819904c62b0a039c8190b9a01cc053806480e7097c42c816f02e6065c0c8818915821c8c0bb81c702ca0dd43e6948d27f21d7c619813308c201bc12f8123014605b413287070e122c0c58286a50eaa475c039416d968a2c045568387141635f2099c25f03122b04391885902ee071c1ba816f032e064431c86f10bb601bc0b68b1f168a048c0998aac838f02840d6d1e3190e4fe20d3c199031e2cf40068aac82db1c1c380816c834305bc19b89dc833f280c50b4189936e2e820b6d163042641320b2d2952aed055e297850a8063101431f80310cd50486052809d0411046e31589c10b924d2c91483751dc1040e033806b04a64c3c12d4101800e09b2069c313252e54cc15240bd8d221f4a053c265007101e60d281a9158101ce2fa821322c901be52d82c90436084c823402f80da2bfc567807915f201cc581802f260a241448388d7120249b405380a30b7201bc091949b232e38bc713892f015e1f5ca97855d15ed029e567940700de048a03cc039134a029c0ad807915c61f343fe83771606307c0178a0d01ea295a053caff00722a8400692cc80f30d0c03640738ffa00e2036caff00da2c0c28680a30a9200e43c18acf134a47dc48191dd00e60c4c2b580ff031a4e7455093a31c122b8a039caff00da2c0c28680a30a9247dc483926d159e048c088807301ca187c09b407395fe01b4581850d014615248fb890523f200e403987db0d521ff458040739606143405187510e9601cc5718acf024604442a491f7120e49b4482803915720eac97781370eba1ff4580826d13ae1f5403c85bb28ee48549f2894721cd01e68fc88d715f222442be40738a1a028c01c87c50ffa275c580406d95fe16a42de8acf005e15440368ae3260a2bac4818905120e1d2c3aa88d7120249b405185b92a6e14448f4949b0246) (ReplayFast.packedGroup 6 0x98414b8a4500262984a8680a3060a2e0c1838084806b001401a8ed1007a0114873811d1921011601a8ed1046a41c40ec91190746040201ec03d009e07bc0ea915d20e201c4a869573115d00d60028035050e439c0228047aa824572022c0491b5a07b401d4035800a0a1c8738c91048241c40eb801faa664572002d03b000a007c01a80451da2019c023862310b1011e71d8e3f27ce45740e881e7031241c2022c1e1039e011a01dc149223100d671f8e3b000a007c01d8ac110b2048401a8ed100f204ec02281732b0e05bc0bb81c701060cc40b194392966133426b4035809a41c4002803b10b2439c00f903b006a012ca7e4073a7f20cc40e3404d800a00ec1208ac0809721dc43680df08d601449ca403b874e273c00fc287000a007c768803b10b205249e4403b800a40ec88c803b03be0734023d0e7046a41c201dc005003e3b4488c8067207600ec7f1803f009a011c03981af0c42453c20e804b012101ce002824120e240ec435884f00e5011e026903b00763f8c01f8005003e3b4403391570d86457456b86170c76341c4378873054a213447f866907ea0ffc8a7804b0c620f6c3b3802909f204b406b80ee80774464040886b009a007c7688047000a019c120802920e2035c06e910905561f8443b803b11265412040c005223240ec427804d048241c4039c1b924e901361438ac0807740ec0d7803b02e63d7a00fc01f007b0a1c873401fa2ae40ec361825f0e02078400f87351589007e002825f15820134002825f02422164560903b03c2455c38080351c7638fc441805f0e72100499d80b70706453c88c84650f6a4fe403982290002007c0954005a07600f414390e71582023c768803503c2020487391570e023e8c05086c31c7638fc00280b7223202c4838888325b2101c200868722ba453c0fe933b08ea1194a5540b1a1ce455c7d1848d0d8638ec71f8abf095a12ac1f785890b36167411f81a10ebe0afc8a7950d14aa4572002d1570e02123402e800481033e8c14390e7011e3b4481d81e1006a017401e8ac1016204b4040883510da0acc06fc95b229d02c60478ed1007a048c05b80b1223102de09881731fc502c614390e71f46023c768803d15820acc8a78a5522ba40ec0f080b10e5a2b12058c6f5074a4852047c287007a1b0c06f808f00d6011456080a11c7638fc05b846f08c2096c0b793fc811f037c058803d008a0a1c560872d22ba069c07e808e834f136cac340fd80f20114873903b03c62b04050802d01ae04b407e8fe3007e341c01f92108313179488c40df816200f4022828715823e8c36191570e6a1234ac383fb00862ca40c494a526122cb40c680de83133e8c14390e722ae1b0c81d803d1582561c1fd848d00d641c40e58abe816300f4022828721ce3e8c36180b122ae12343808b2b239612b41fd84c507de065c04740b1816240ec14390e720e2072c7d1803d15820acc74d914e816300f402282871582028487380791c7638fc0359347261200b420f84150232565c2a2878700e500f67d1903b10b227bc01e885901620e9ca8f40b193de216481d915d016207440c440b193de2164115903b22ba185c7af803b1b9e41c201ec1a91f463d7c3619157091a06b476880b122ba2b5c01e914f009620940038b2a816306b47688fa31ebe455c246803b013208ac8388061195a07340609119108220ec0d3914f089a02c20d3c41d034d06b67d18f5f0132455c0d681cf031106b67d18cad031308ac8384179a3ca453a02fc1d500be21d20b8cf0703f904960f781e122ba550481d4005810220cc41c884f107e23f444794d5000a178c134907106aa08fc8a2411d83aa013208dc1d3055a3a52062c04929fe17bc0d9406f855a18fc749404d848241c2008c7fd26a5000e315829b02e6018ca228d6504e21a549a586bf002201bc026829326d2000c19588091bea2684410400382e60044026800307424a92026c06f053605cca2286950c561afc1388d6500c616ec026406f853605cca228695269618ac35f80110a0e1414393800326d211f2026c695269618ac91480c513621ff46fa4011853605cca2286950c561afc2dd934b04e23594031804d0ffa1e9c06281f70ec6289c0088334809b1a5431586bf0b764d2c021933f10261d0c08d4011838a0772004c625148a219c19b4001800e00440bb8001043e00440268217023a2b043918bb110260dd40b982a527e2058405082290ebe1b841e088430c6e19dc3968627185a01bc096818d096e05c400980b52a1a00240bc80e8801301bc80e81252392112c00481cf20b905e61308009157905c60968ac10b061114074812504c205b2092d01d128a088208ecac1035a0042026c21f0002007e401801e80032024026800700222b0408e80010e6a1b8c40387fd01424c3c36e817305460b041978ac1048e5234050930f04860dbc1248bb10e4601e40bb88610ebe02d431b8cfd050a066c0a48913031104767128010809b12c4026811d10b101360038ac10e462ec405081250f6e0a94026817102f24e644a48331053d04960b98ac10e460a2c52c82a300020a9405082bd0ffa0b04a469587096e2ec4954831106260974a168b61024a0d4c161834515bd0b0e1928ab485170a8c5608bb10e4613443fe82c104b90006000828a857b0af41939146851755045608bb10e46)) (q (ReplayFast.packedGroup 6 0x22543b740298dc2001c5608859014208a43fe8bb1000209146f787fb0f1a00a439a82b30dc2028411482450ff614bc6f782410ffa001c2e480330be229440b092390156007a019c76f267e3522014c62517ea1dbc0849384803f1724a0787fa800b006400288030032007c1c181970316001200fc0050dea006400f823d0175007e01a8005803e00cc00c800522c61fe40cc8810803f00640cc801f15720064023819704e6048c0cc8033032200a45a28aef155a282c9f8827915b500a61328028808f00cc4088199003100ce00c87ff0332173403280a70051007e0029163003e00ca01ac0050dc2458a019c019033228e4014c10121cd006600c83a1228a063c1d29119032a048c1d390e7070600a45608c9102e6013c7f181311da254cca11915d046641c4129806f0e124e5404e938722ae1334a59402980320e848a283a522320e9c8738383000a458c34d824904863e8c838806103a60ab4a69887b10fa22d44228ac3005202fc1af8097062e07f2014c00522c600641248fa3074245141d390e707060e9488c824320e2074c15694d310f622a400682fc803300148b1810121ce0064014803880330404873800522c60064014c6e12429006608090e7273e04048738261005200148b1881510261c7438c86e322ae00d40968553033600cc5988b4f097212d45ba8b81162e2c943de8af50ace00640b340338aa600cc5644035824600d4043803b831a2ac201ac18d156500ce3df8b74805300148b1817d033600a48a287f90202439c05388150e32457438e91570072094412682471f4641c485d8c91013605cc7f18033054e370452483811da221dc43f831702920d1c47f81f52232177c1758ee2806700148b18029228a09447d182472176026c08090e70ff200e4126907100c209840db887d108a03042438877112605f464881731fc6066c38e871922ae45746e08ed1156a04f40a4800522c61b741238c9102e63f8c560824d006614fc6f682df1b020a440f280a28067052c00291631c7638fca1982cd0f1644249f680d91a164592014c17d03360404873800522c64854014803306aa1b84565403380721ff40744029800a458c00fc71f0e32439c8ae81ef03ae078c00f8ed120e2508c81d401f83de07b401d8ed0800b0a1c002803321cd00160149157003e001436187352a8247947af8a0f1926453a019c02922ae1c0400f8ac4805300a476884b1003e0014019911929e22b0c01a81731fc604c4091818d15360034563856b02a2150c84186d2806b0a1c87380332232007c01a8ab9071245146488047047e41c2023c01f008e2b14396915d00523b44002891502f1011e14390e7003e00d41328ab8806712c4a78801f006a2ae417280291da20a1c87384b10d862b0c019819b024605f40ad85530bae241448791f911820e441a4803d054e4c4c023907129fa21ec45a804b06c21f9449b8ac880972e045644047857e090450990a3156d00f655c8ab5062a0d4c1a587ab1596496455b4033803e00d455c82e500523b4414390e71c7638fc096813f028a05340c68fe3153600cc006935900be2b1c56590710f060c349744035807a00d41d29119032a0e0c0148ed1050e439c00f81230e7204c48388fe304821ab201ec3a5223206540148ed1050e001436182030c52048c09893391fc500d614390e703320e9488c8195070600a4768801f000a1b0c7d1812302623f8c029829b02e645947af803504d250641014035813200a4768828721ce017400f888d1116247c41b883f10e23274060915d07ea121c11c4029850e439c00f80050d8600a4a99915d040618ec01e8fa3032a508c83894cf10ee21fc1a388ff074a0e8488c803510e207cc346957d22c900f614386c3000a00a4a9982030706439c0228c91007a44640ca82452846451408d9070808b012404e85ed008a56d40c794b2808b06549c34029808e41c40228067050e00a464880050092007c36193eb27ce0fd420c915d0406453c30a81bb088a17b2023c005034a0a1c0148c91008a04ec033804921ce007c71d8e3f28464d1c2f285690232105488c95970a8a092c16991450666428c1c48c3a808b0a1c0148c91000a0124873801f1c7638fcac5907128464d1c21085e5025a0fd420c915d2232453c30a94d7124222a4062822f054e0c0201ec0670e4900d631d801f000a38e471e8a4900c221dc43d887f109e224c47f88b7111621c48b2829b1fc60a4488482ab01b20e7c13a85e10bd21cf498f94d719fe1b2c3cd83e10f8e00d441189791c1609a201ac12f022d00a614386c3000a54cc101915d0092439c00f81b30be2183c319916500523e8c01a907114924c7c43f8b1911fe30b41fa94d6806b0014a998049036618cc8b2801f00d6508c06287251c8a052c0738b19158d00a603380291b5a090412280f71849007e14390e7003e00d40928ed0806b001400f90e7006a508c83881d7008d00d6002801f007a446414b9165025a051c7f180352a9a47942228945229d00d601e9119029e001400f804f0282439c01a86c31c7638fc022915d03ae41c403582572b2d01160029541003d00f6002801f21ce07b4023401fa1ce001401e8ed1008a44640f6801e808b001414b829523ca298433c403da1ce324400286c303d607bc0ea911922ba41c4314864b047e342414a81b323ca) (q (ReplayFast.packedGroup 6 0xe6c15040458332004c319829105361b4c1d08222806f013c029802b054100d61b28199002500ce022825a8063487c783402b85220a3c00983a7033a324419785bf02f616ec9d58e548047138c018401585220a3c1d3819d23ca47fc72a4013874e004c00a862f01e216ec351954f17c64794a988195031e28340bd93a918d6054c25883a50742067439380d510561cfc4b8874b00be203c3d78023203251ec12c917b01720434181802b266e31e4ab78bc48057240c48291dd23f206043ed8bca80472ebc181401583fe0e9c00980f118d6283400183a5033a0a7a009c3a7002600540bb80230056028498784f709e22ec4044804f2a9a10e463684e501a2089a015c0130046071caa587228047004c0b98023006e00147e082051f8d008e0c7801500ce008c00283a114ea00ac01986a9031e0594556880106b62d22019c18f000a00ac1d08a75156200341ad8b4b10022d3a015caef0d522bca011c3a1074a0174072801300ce29d40ca8023026200ac1a18b5f001a0d6c5c38801176d00ae00983a502ee065453a8539158200545a9880100562e2c5b7402382ee05bc0ca85391582016ca11825504a602742f694dd29661a6437883d110b900561d2801300ce0e840358805101206540c78173002a29d4011805d006a00dc098803300b7016c1168eb480b7083c10d8ea0806f08c41094035976a2d4c006834316bd008e1d0801514ea004c0b9818f032a2024402806b074a008c8688fc700663abc098822f176900cea11825504a61b8ca604023800a004c1d2806b032a063c00a817302ee08148528fc10742008c12994231d4a04c41814023874229d41c185ed004647948d44023813a532ca59802300b601c401a8ea50e32414409882fb2171008e8d794ca802b004caa5806a80270e940ca806700260e9c42c83a1031e479403f802310122004019801514a217c40d9805300c226d463e8bc7188653dc63f401590b2479464891e30d360924987806f002a06cc2f786290de6128403940238026008c4028164806732448f18243048200dc0374023832a0e9c42c83a1192201fc8f2818f23c6019c40780330046120c03b92c3136a090c2e887b9095e1cd40d984e1002a041c0fe8c1319dd01fe024808d1b12040a011c18f1922008c0474033806616e40ba88591922479472a8c130c6634240fe4033901e21648f28c9123c601e4241807700fe1cd4019828f05b2557495c9423095e10a42704033992221648f2817b015207f42f88601010220acaae8032810321648f2829126e6395203fc243261e0b6400e8015051e26b203bc85923ca324431481b3002a014c0fe9447020e028c6098a608047168c6ae892880270e9c011801d0026324442c954903f900c61c7801880471bd40ca8067074e01e4648885923c647941d080312a6206cc00a805303fa4c3c64385f90c02018437b8023197216eca094023901e28d43fd80230a5e00ca039c71103b632e2030d58f0f5e09b2018c85923ca32448f186f50be218a40d881fd011a029403784b1006e090c0188005084a1c1403040378416139a018c25b136a1b0c01882190436081a018c60b006e089475a947520ba00c487a406f803234e46d54019803201bca8d8f5a80df08945184019803243e410c8f7080d705cc1d2807f0539019e1d38097041a063c1d3806f167a01ac0408311012e478c04c83a1010a01dc0b9807305420d644dd80672a7e071a03bc07700de2cf40358085074202640c783a701020c442868097011e0d640fd87870812014c02b8e5480ef01bc59e806b010a0e8404c818f074e0204188850d012e01dc0fe808f002a0d643c391e50366028c841910f14c1023e1d080670122023a04cc3a700de2cf403580810622025c3b4954b05220a6c0c78b3d01020e8404287af0f6202640f486f706b20b64185953123ca0904a008cc10416226204cc18f04864c3c16c8a0d06b2378c0488066812f0e9c1d2818f192214e4560806b00de2cf41d0817714ea02141ac802b809e203c3c3840901661b4c015852b2105021640080819a6632f4354800480d701ac1d383a5045d01ae8f180810f2a01bc59e818f010a025c00286a900d634a204bc3a5074e31340ca83e305f21a4a042c3a123c61e5403780770d361a7400f880e81030f740c283a70109017602e820f0402436a037c06f074e0e941d08805101206540c7808106b229d403383e30686338466e8c8b11c22f9a048c225043243ba047cf571e6e086c7b4408590b22ec40e3406f86d2001c182806f10b204cca6d406f831e06541828809100a02040378a75045e337469a835b1835020666f8c1d1a6d01be4028809031e01bc66e8d3518360d0c1ad806780ce0012037d4c323c60c144028195031e0014357806700e631340379583170901ce02780a10382102416c93e30a6a01ca037d1e32ac6302c035c5bb23ca120a033d0d91c5638a410e81c71ead01867ae821d0c15017e8ef86910e7e0e8440087fb02ae2cea02ed093043642b2026c1990345012e54f92631539011e4d88812806b00d402381ef2805011e02381d50e3241ba023c7191d9d00d682a8eaf0e32353a014c00710b22b0405085c900022ec41148029006a0dd44ee40358dc2028411488430ffa001c2e4825b1bde1fec29785430f1a565c5fb849304ba1cd43128bf50bba) (ReplayFast.packedGroup 6 0x24410a819100fe301404b92d115b5025e03a8091042a292c02c806b00e1024602c807300e901ae035830929c605743a7408f961e14846638b0a80b301d402c8191161e0214047834f191a2c52047c08500ea01640c88b0f031a2dfc66688ed121e23041cb82f31879021603a8081810201d41a08b1480b301c4286807500b2065c58780851b1a0d14046cccd29d63472042c07500b2065c5878be1069e021460185490b4a0ec2042c50d00e1016603a8059042a2c3c042807500b208545878b5717c2154c1a792311811021666c8d8d01030d14666405980ea01646648be116fe0d5408787931999016603a8cd9002601d419f834f00e2066c2b285b50b8a27ec60292550fba22ec58591f91812471499286a90b5a30040028c0300b24f544d48cc480e3004c03a8b1300e208543f1881080ff0854700407580262bda039c0711626004c3f1881500472c3c28680730ffa142403a80231732021c5874023966a01fc6048c5d05e60984011407f80fe1d2c4ce407f91da24148fc83450cad01d66918d1f1736317c2d485490772174a039c0730ffa2c5a039cb0f00e62b441a9877f162a26e419040738ffa2c5c0c6850d0146464448191dd24562b4470f9287181101c658a8027001a2c3a035c27906120db49ad80ed044607dc19a406784ca2c42013caa300ce2c3c035802710922c5a013c06b00ce063403980a3162e0d241a7835300e21d2c00985b902b604249498869293614c402888e3004e01d46448a212ae6067a03ad4a302162852039c755162e2124038c5510b523b741c28e8680d70634033806b15a201cc3ca80710b160c6c03a8b0e80ef004c40c4075802655cc1a087c51daa1d543a5815b014604244348a2300a2526a039c79500e21f34572407180264ab49c6406b961e1e54982908d121e1d5446092a300d62b92037c7cd06ee056c2e584f10b72124431c406b80260ddc16e815b0fa24d4c29789c11a1a028a033c19115450186357800480bf0ba44ff405d822a154c17494e080b7004c52e86271a75005600a805385461ecc14e4049802613ba022c7470e860a8a01bc3f10ec900d60ad8a3a8067004c0cd402b89ea17ec301891280470d5446c8394802b000c14f4013802604cc1d283a70029006635a933f053d005614e829f02e6000c42c4013874e004c31481b3006a0c4440587af006d004e00a80350066006440491e5283a0e84405802b002608ec9528482803301140198015006a0c444048019136a090c024824101e2005401a83110742202c01584c71bf2008a024c015008a00d4188803301e2202400c89b50486479412087b91016008c65c84ac803303c40228033006a47944058cb91b0e0062022c033002a00d418891e5034a0124a9885ef0c5e18cc62683a110162004404802b002608ec95282a12836120c0a194ff02c236b46c4809314760f24a5d804505da05fa022cadb075e030a019c015006a0c4402786d32a96160c1d08801101217bc2f8819500be0114a7f8dad012600cc8d886f2808b0054050804f034a552c3698633006a0c440b982a104fe00b41d0805f031e17bc404880b0b06553c8f291a7008a26d4a388243044e1bdc59e807d1559011600a804f2a9600d40c7880b02da160a00ac035062206941d383a1101620044048013002a0d8c199946f2a9e013c3699541051e09fc2f785f1031e01145fb805329fe05b480c805d14ca07c402d405384a6095406886f2808b00b40e4802704a500560098015066500d60cc803523ca004c022802b00a650741d383a1101e4a948ca87cd0906307c01181a50de20f04aab81b10195014e00983a1066501161d286d30c6617ccaa0804f2a9e004c01a91e5031e06540b988690326011402983a7158e01840fc8c510b0600340358b5080c334bc6278ac680a72f1c59e800d18f5011636985f323ca18cc434801302e6064c0bb8161032a063c1d29541009e553c01a83a70742203c2e487cd2abe160c0298061167a01f4022406184c63ac46fd939880a7004c36985f323ca18cc434817303260654030404595b62a4c6108c23280e305201ac3a50332004c01a8045006e017c003805280bf0d8c8e781f70381014e0cc8013100a011402991e510d2065402f806728ee039455a8a8115962b1c62792a680cf017c0cc8013100a011401b81b30c5e47944348195031e05cc150826f00ce0c0c563806b00de01f40d5406f97722f0c5e59407178901ae628807d05e22ee2033c2a90b0608ba02fc199008a00dc0d986290c5e17bc0ca805f00d626d42ff806680d707245fb8067989a01868ed830280bf00d40cc8013100a011401b81b30c5218bc2f7805323ca21a40b08195031e069424d8061036a53fc80c806f0542017c137806b00cd01be0b08173271e0e2a02fc6290bde53fc80c81b523ca21a4150826f00be019e557807d1a6a0aec658405f8bde072403a86290c5e17cc8f2822f130a090c02f807113b6192426d843101c215b43274061833247940228053034a00dc0d986290c5e17cc2f78869032a26d404984db249205cc033806f00c24f9432490d080df4794035806e80e3435486e86971f8901be18180a305f24354ab390dc80d7086c18180a305f22cca033c199031e06544028303167e1e94557406199da5034051405f9386086c40f4053802605dc0ba802b0446)))) (q (q (ReplayFast.packedGroup 6 0x28a004c1610dda027c90e87d1013207dc872800921d503b64b188b3072103a60c880a3032e048c042804901d2176455940e9832e048c042804905ee013455680a30eaa156402580e91c1e2a743bc8265068a1e82074c04904e62a7a073c55b01c2065c091808505ee16d402685c50d520d140028cc502b62a7c5d58ab3009609ca070c197024616d402680852b320384051855b12d22bd402580590d520d14566945b000903860cb812305ee1d5464c4081809606440cb8047156202041398af28103065c09180850f2e0c5c6598046809702140cb812301ba0dfc0258ab10b9e0dd4579404b81ba02141bf837b01c20d240cb83a906ea1e4c2da819702460ea404080a30ab6012a040c2f70f260202070c197024601345568b472b320dd457740dd808e01340218197024602141bf837b06ea0124031805701a2003c5b48d2c81a3065c09185b50ac62ddc38983ba810b03445a680dd06f603845788085032e09cc03c40e181a22d3470780dd95ba021402680db00f20644557805916950346068808500f20d5429240d1810a013406d8079032e048c0c88aaf021e1e4c5a54085967e01e45a5808515ba03745788cf3024606345a580dd15e21f140428add01a22cfc03c8aaf274638cc4f68863040a47e449b40dd80f22cfc5a580d1010a2b7406f8b4d01ba048ca1b80a3031a2abc8c88351263624142c091f900fa16c206ec079167e03745a540dfa08a021a042cb3f169601e404280dd91da243c4609021158d02165a58085168a2cfc03c8123010e2d340c68aaf27222bc45f489ec810b1bd403b4071810a01c205bc0b700a5036e2e680650ffe2d12009c0b3236202aa008c0130021035e00980e881ab004c1d540a78026029a068c01302d1005e00980168073004c01c40cb802613ca017c013005d01b6009806c8037004c00d40c580260eda061c01309b9030600981bc817f004c5b040bd80263d0a05dc01309bd02de0098f1c8167004c79540b1802633ea055c0130a3102a60099214814b004ca4d40a18026327a04ec01323b1026e00992b48133004c51c409780264d4a048c0131345022600989a480f3004c581406380262b3a02bc01315c501560098afe80a7004c57c404980262a82023c013160901160098ab88087004c580403d80262bea01bc013102500b600988108057004c40a40258026205a00ec0130629006600983808007000c2c685990b26167c003801908ee4794a2281612451006600980070002000c0218015277e216426d863500ae0f6c2868812802b05bc0014001800e000c00c91e5003a2164560846b002a1b543fe8735288e0f0c6098000802b0054370889e803b00648f2800308ee18b435980152889006603c847700c5005605486e102e1000e009808923ca000c234810110b1000e04491e50006001c6b2885904e211ca001c00701124794048944500c6246431685910b2e162c02180152a32291419880490ea61b7401b805300aa000c01680db0f0a03ec1ed401580260244a2280631232165c2c8858b104e1ef4021801d03ee029400c8a250ffa1c5405e82c1008a005407282e50f6e3914a18814526260c6401c802b05c62b2c01e92b68033004ca2281f7004a018c48c85970b22162c41380430e2a204c02387c90fea30940e194270026283400c814506290246390891881134794044847708d60004318800700021d0c0218079158202846438a45009239d433887348113004c23b8091011204045d8408989e202243ad409188ca11d42d0808f80260e72046c5492681020654e92d3153d01d644a800e80cf130ca4794830b4d009e009870d0d86137a011c7a323a25392007c02300ce003c3fe8b12801f2c5403a8027001e2c440268b0f00461ff40068b1280c31af41a2806080cf2c44007c00f031a0202007c075011a019c00782e9011d003e046800f011f05fc5bf400f801e01d401187ff161e099411b80750aa60e5c45f924723ee2c52007c08100261bd4007408d810202340c88b0e811b2c5403a808100ce33cc0c68a8881030204551406780ce2b42040c06715a22c5403a808106a209aa042c35116350176132805c81032c3c0cb807515120ba40428b0f00461ffc03a808129f6332a040c0750102282a042cb0f032e05fc03a8023062e1ffc1a8811504ca1e4c1ca93011a41019e033802380462c5a033c075162a019c042800d161e065c0469599151102367078ae4810b2c5403a802700cf02140468067154502363ff8191180d021603a8b15010a065c3ff8b971c1e332c13292be810b2c543c782a700ea2c3c0388ae50d0a1b0c03a851d030e2c2a03fc7bd012d01c64f6834d02b20d043e2893b04ce49f492791dd115a044c8f740678bfa02e40c68075161e1bd48d1808f16163e9c544806723062aea033c5fd02b6249c0424059822a0d443c9402380fe01d402c8215161e154c038802315ca0d3c58a8edf05e62aea02cc07500ce016203fc05900ea019c03f8075042a01c4011850d161e021c046407f954601c40c6831880e7065c18c405980e201cc02c806b86da528c035407380e2143403a8091161e01fc039855300be328c65387bf012f0d144eb409180e601d40c880911812171c5e9409180e601d403f8355021e4b443c98ca680e70164039807516e62dc45cc407380ea065c039407f80ea) (q (ReplayFast.packedGroup 6 0x1434051801115be2ac4a75806b15e500460268b4100122d3c0238ac900220ae4a9e401180122d3c091801f0022028c2a494150075007e44e8122802300245a785750ae6022c01d4009803e2d0402881230aa6016c55893a7165e00248c89337188e028c25c8b23021201d2004c04700a2048c004801115be2bcc1a582e9121e230491d401180b62ac49d38b2f003e0dfc0ad8b4100a2048c2a9800915be2744023926103ee00445a380bb097a09943618249266e019c01a8907164649b49ab80f48023007c02d8ab114ba09bc9d38b2f16820144091855300122b7c02386e10ffa004492080850ee2033402e8903120e226c480926d1bca2534564405d8aa627446299191188e12c425c80a3164611b4007405b80a2048c0048adf003e2d04023815506a202143fe805d168d01460048adf003e2d04023818d156203bc042805115e6233ca9e405180122b7c023801f031a03bc04287fd168e1e0c5588b4112ee0994361806700fa2c8a004c0470f1e016c558837b00de00240288085069a0c3457995910d0a090c04f406f80b6011c558812300de0d342bc406f80b6007c0238ab11682383c579953523ba240c0c185cf0109007e3ff801e80b7016c004808480b706445a085fd01720634091815b008e1ff45a3892725aa2b246ab8af3097a0bcc7d3888480a3002404287ff16822b2402387fd168e355c028812305e60e5401980cb0bfa2cbc05c8eda80a3002404289d1007f0dec186811f0f2215ac3c78dae80131e5400f804701361d5c003c01d000e0024016c74b006654dc0518755156200960068b40803b00243ca801d0b56007e0268081168d007602687950059001e0c880070f2a00da003c03f031a048c0ad80090e96001c0448055008e01b42d487552626103405180c7019a28040074007831a048c01f82f9004a056c004874b0f2a006c00386e11b7a0074989805b23c2031c06687cb003e030419a80ad2b36294402792b0803b006c003818d024600fc17c8795003a4f1a01fc03f274e06340918045004a26340c88ac302b600243a58ac9189e23b42dc890f11820424434929300de02940288531156e285ca729573156900fe0c68123008a26340c88ac302b600243a58acb0142411455a81272626031c0668c4f0b722734052851101c601440564025831a048c1bf8373007202841bc837f287600e43ca818d01860d2409180250b9a0134032826725ee0aba012c379003a030c1bf8025003f001c9e340098012063406b80bf003e024c06c80930246035c00f855901324c2a004c0d7012602fc01f801f0f2a002400e80d90a462ab40aa8351167a019402591108013035c05f801f0126002406cc52315b500260cb80d7003e024c06c8009167a2aac1a88a188013035c00f80930aa237645568ab30cbe0ac41a4834b00122a7a06cc7e306a628640328aad27862d1a06bc0bf01262ad406b8acb01b22a6c0aa89751586065c09140d9831a02fc55a809301ae2b2c1a9803f0f2a048c00e942f22220dcc55b40d78126007c56280bf156a035c54d8191031a4e9c5618123157e12f48cb8e6f266d035e55a803f0f2a05541a88ac3032e012c00e9110817f024c05f81970322048c06b8a9b2522237455b8e0f1595035e05f85cd003e024c06b834906f6286403240d7812602fc2e6801f01ae148c03240d7817e06440cb801f01261e541398e0f15de2bcc0708a9e817f007c00d40a185ee2adc94f8aca803f007c003804d0126035c0508307031a43441308c49273d0286049804d003e035c05f80070f2a048c2ac80d921a243ac14b828d006e00a4867939106f6481486f9095063e028206cc1230ab2007c026809304c24e7c5648edd15d6028456540bf803e001c02680930f2a035c06c80bf2b36478401b40d9800e31345b1871517c600dcacd884281af0bd417b8ac3024600340c68a9a817f0a6414a8ef0803f01340498795007e007c88e8037003a063409680ff017e54dc7f387790146152c537895123f2035c144910b01b203bc16d8a11299a01043e080eb128209da077cab102aa2d0206bc04d01ad007e049803f009a1e5400f801d052e00dc05f80d781ae2d040c680d71bb22ac206bc04d031a00a435187db18ce259c05189011b0229bc2a88003271102fe56c800d031a2a7201fc2f505d62ad200fc04d000e024c3ca80370dc200fc2c4858b0b7216ec051801f06920dfc9199388803f37bc00f957f189900fe3ca804d006e001c8688093007e02fc01490290e42445c0f18ab51592423456140bf8c660a6c36980a4807f1e5402680370dc2001c868809301fe063401f8633017e028c3b78def0692035caa7817b02a648cc3b98aaa81af18cc3698c4c817f1584aa2403f81fe3f2c09680292052346c390803f09f2445c07981e3109a3a62050c04d272247845768af30f7a47ea049c0390126013402a80470aa201b49c88aeb00ad024e02280390f2a010c32f809300c60bbc050801b003a03740c89111001201241ab805681431e5406b4093808a010c32f80390f2a0dec004805701de028407880d7012602fc76740f180721e3c021865f01121e5406b812300360be42e681910102012409487c500a63ff41f580a2814300e43c780890d0601dc2e68191260e0fac05040ef808a010c32f80390f2a035c091801b05f2020484587c51ffa) (ReplayFast.packedGroup 6 0x15643bc84450c1e356405184e90b5a1d54a268a1127ba01044a7895112b2226c3ce91f9085a0adc3ec81390c861f0c3e083f91f61004e0088085001200bc00d40118006000402480390ffe0154008807d00ad0046009803d0022010c01c87ff0012015400185bb068636d4354806d000a151c2a4837b28b6028a009c0390ffe01543c180010092004c031850d014600549fd8056802b147401c401380721e0c009851d00ad004e00880390ffe00243c180030026047c1868a3f008601542d4800f01561f7a009c011008600e43ff800900aa16a475c812280231ff401c40038002012401c80090006004403c87ff0ffa02da008c053007204a42e684b5016e02f401e802f07ce057c49286df00ae16542cd8b8313d20d2493e81228007014c00080490006021409480850002003402440038012014c2d780890072000c031803f0072383c02b87ff00aa00240919319120a1ff48fc88c30085000e01c87ff00aa143405194bd1206477400080492746015c01c87ff00120a9c01780550a1a028ca5e89091272014c02187ff06ea02a40134001801200541538001032200bc036801b00f2004400980b70005004e044803902b603d4506834300ae1f340858a56800700240008015054e00e40c8802f0086014c3538055003601e428680a3297a242449c890511ae063409181110022000c036801300ae0ddc013801f0d760864362401f89f6086422b40138012000400a82a700720644017804300a61a9c00d807900aa063409181110022000c28680a30b52056c3e286bb09f628a4141803c8007064402a818d0246154c28680a3005e010c2d4806d02b6000c07a8053016e033c353808d120a19bc280874b003d000e01c8783011206440178021016202dc05980ab0026000c50684a50ace13dc52140218a1a028c0c88055031a048c01780430b5201b4a5e808d120a19bc280874b0fae007e00f834300ad007e01c819100aa143405194bd121224e4483926d076a154c3c1837724c24f3434d86c3004204dc09a870b018a0b9403d9510802302240c88055054e0634091855302221434051802f01ca041407c8003297a241c936813701aa0112001c0b70166032400940018322002400a801f000200440018aed174a0d041a580e501fe33ac091400383222bb401d819106820d2c1748111005202142ac87792766028c2dc8b270046212c93188b90e96157444d8869001e0ad432e826f167a0a8c00184028053064428680a30b5a1ff41a08b3d0cb6230a008c0290022007c0c887cd0002056c004816701ea018458e4029803e1f3408281668023007c3fe8007810a001c0044001803e005400485cd031a048c00082dd00221ff40429407008e028a008c01f00020b749308377001200540c68123138e03942e6815b01761a6c00880a309e216e40b580470f0600843f94011803e000493085cd06ee02ec34d8009031a048c00a89c701ca501c0428783004200440308b1e8023271c07292610d36501c0428783004223b4361890912721734008402185ba49841bb815b01ea28345298cfc80234e9c1c791b8800306340918015001223b44838909127224044e380e519e6007c0008aef274e0dfc5748011010a1434051807f20b21b0c47d4011a80e465c69680110145000609188ed120e24044e380e502b61ff40429407232e028c3a585b90a2200043a58403279600a200fc03b00120d1400a8009246e007c0c88b42803f005400480df11da243c46092b3159500560c8801f00122b6400a80630a1a028c8c8890f1182063409190211569005600f899500c60024042802103222b642d48551260a2414483890f11ae47e448088c1031a048c17b802507220e5c1a4802b014616e405280af006e011c5668aeb274e1d2c56a886923d20ed400784b900ee46dc00a8ad2808f056c2e587cd24c22f3c34f80970a5e34344e0402b80c61d5424c91f127ba1f6c3cf8ae1159a1dc438293492799008600f8063068a002200fc009005600e4027802b0072056c98980cd018e06440c683790246049c0048787166a0c24010801f04f608d419a80f5008e01444768aed273e2d0c1a790de80a300e4482890f23f2230495982cf14da2af2023c345007100ae00480470056013e0428007868a001a015c3790f1e056c989831b019a031c09387fd149e0cd4010802b049e566c9c6404786f2064418d815b26260334063818d0196048c093800900aa00f42a991f7120e234402387fd00860114207800f0ace1e3c19a8309273a09f2023c15b2626249c02b8009010a00d61a18006805702d402792c5243a1af4108402581ca042494680a2803f0c24a0240118e9647a40074009803e002401580110012013401b401f95620044042801f009a009200fcab1002202140048b4f008e2d1c8ea8ac88023004400f8035008e2d1c0048b4f15e606fc558403580120044015c1910055007e0358adf00222d1c0048b4f008e1434051801f168216942a494151562063409180a700bd007e0048b4f032e048c00f936d0e99007e02382e900122d3c1a988b92a2d00460048b4f009a2d040088adf006a048c00f80a300a22ac4a75850915e5014601a803b831a048a01ac04d168200245a780470a1a028c8c8890f118200d4579834f15920bcc2d94035806a004459a8ade806b00245a7804d1682))) (q (ReplayFast.packedGroup 5 0x156caaf93f10d3e0a046868030803b0014096801c8037005c0008005025a002427c80330ffe03a2007c005000600040048a9f19e62aac3ff800e802f001400182e90012005c3df83530efe1b0200bc003000a0ba400480011566004c003812d002b0ea4005874b002d002e002812d000200548458032800b001c00180010012048c002800b0036021c5708ab302aa0d44042850d00fa028c5929191263624142c08a708037048c003819715b2002400180051686387c4bd88c100022aac4508345071a2b0a005c123000a065c003800124d2048c002800700060004004808715c22acc57a8155119e002c042400580360014042401b8036065c0038003000200240068a9d005a4232002c01b0a1a028c3fe9191121e23042b5878301fe0c4c9ce800300120d1400f802113ae1aa437487bd000a0d248fa90588043001c0018001155a2b6c03e88cf15dd007e0018009068a1af403080050d522c7a00dc001032e2aac0038ad9003e02143fe801b1679007e00081971556001c56c811500060d4400482eb005a005e1a280ec802b000c00483450146001c0018009002a005c00d801f159a566403880850ffe2b6200fc017003604b4004808f000e000c00081610f9a00742e687ff010a54943aa82f7004a1c0c07a8e4300d2020c8ad401d800200ca00dc00900b2000a00bc10f025a00242d680030002005c00d88f70eaa02143ff80328037001c000801a802f04b4003844700050056051812d000e000c0008015002e0ba400dcadb009a00ca00bc013000e000c919839100ca22e40268ad926da2d0a00ac013021e00540044013800e000c1a8835515c1001e0008013009a001c3ca80db0006002400d87ff062e005c1b3401b800e000400d806b153d006e00380130ffe000400d806b002d006e003801300e6043c004804d0f2a036c00ac7930005004e0038001006603fc00a801300060024003850d0146464448291f9025a021c28483230e964a6401f8af4802b0024003850d014616b4000803301fe14240018aab15da0d34009874b25324a0c4b0840b16861ff404e4013823e034c104401180062f94004400f809a021400182f7001200040078aef2a2a2ab2007c0e101ce03a2003c0070007004404280390012000c007809b006a015a007c0030072003c7078056801f0024008808506860072001c011010a000402480390012018c009804d01ba010c354800300ae0d0c1ab80d1000a003c4b8867d0cba450a001c0090026013402186a90022022401c80dd000201240318115010a000c2e1809127e209bc1408015003614d4960401b82c216ec2e486ed146d00560cb812305e2) (q (ReplayFast.packedGroup 2 0x1c0ca6c4013803a001c0078001153a001409683a9000600242e6804d0ffe01940098792802b001c000800f153a0014096800300122b34acc8095010a477448188ed15b21ffc00c8272801f00240028001025a000c007835105d2001c00a400f802e17240008987001e05843e6801b01462f3c00e87ff0096) (ReplayFast.packedGroup 1 0x2800700060004004800f153a00540098085001a0bdc56c804d00222b6c570804b00164fc43a5828d068a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37073 : (runProg 6 (evenMask 217) (s37073,get4 s37073 0) p37073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h72 h78 h80 h84 h87 h90 h94 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3297 128),Z7407,(R u1 Z3 1)⟩,⟨(R u22 Z1097 22),(R Z4248 u126 126),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1850,Z5277,Z1850,Z1850⟩,⟨(R u113 Z2515 113),(R Z6460 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3519,Z7550,(R Z162 u8 8)⟩,⟨(R u90 Z1287 90),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1993,(R (R Z5415 u84 84) u126 126),Z1993,Z1993⟩,⟨(R Z2678 u84 84),(R Z6784 u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u78 Z498 78),Z3756,Z7682,(R u78 Z498 78)⟩,⟨(R Z1437 u26 26),(R (R Z4864 u8 8) u72 72),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2178,Z5767,Z2178,Z2178⟩,⟨Z2850,Z6936,Z2850,Z2850⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z3974 u8 8) u72 72),Z7833,(R Z746 u16 16)⟩,⟨Z1621,Z5004,Z1621,Z1621⟩,⟨(R u45 Z2311 45),Z6120,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3028 107),(R Z7073 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3320,Z7429,(R u65 Z26 65)⟩,⟨(R u22 Z1113 22),Z4518,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1882,Z5307,Z1882,Z1882⟩,⟨(R u49 Z2532 49),Z6552,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3579,(R Z7579 u94 94),(R u65 Z226 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4774 u8 8) u72 72),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2028,Z5672,Z2028,Z2028⟩,⟨Z2731,Z6806,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z551 107),Z3797,Z7742,(R u107 Z551 107)⟩,⟨Z1489,(R (R Z4880 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u43 Z2222 43),(R Z5814 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z2877 128),(R Z6962 u94 94),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4008 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5031,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u109 Z2328 109),Z6304,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3075 u64 64),(R Z7140 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,Z7463,(R u1 Z44 1)⟩,⟨(R u87 Z1186 87),Z4586,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1931 109),(R Z5368 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2588 49),(R Z6592 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3619,Z7608,(R (R Z323 u8 8) u23 23)⟩,⟨Z1389,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1389,Z1389⟩,⟨Z2061,Z5713,Z2061,Z2061⟩,⟨(R (R Z2786 u86 86) u126 126),Z6842,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z599,Z3842,(R Z7770 u94 94),Z599⟩,⟨Z1523,(R (R (R Z4896 u8 8) u72 72) u126 126),Z1523,Z1523⟩,⟨(R u107 Z2239 107),Z5984,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),Z6979,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4032 u8 8) u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1756,(R Z5201 u84 84),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6350,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3111 45),(R Z7218 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z7524,(R u1 Z100 1)⟩,⟨(R u22 Z1212 22),Z4676,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1973,(R Z5390 u84 84),Z1973,Z1973⟩,⟨Z2647,Z6718,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z449 65),Z3683,(R Z7653 u94 94),(R u65 Z449 65)⟩,⟨Z1411,(R (R Z4848 u8 8) u72 72),Z1411,Z1411⟩,⟨(R Z2097 u72 72),Z5746,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2822 87),Z6872,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3873,(R Z7789 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1598 u23 23),Z4936,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u107 Z2272 107),Z6050,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2972 u26 26),(R Z7006 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z1001,Z4088,Z1001,Z1001⟩,⟨(R u43 Z1789 43),Z5259,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2492 49),(R Z6414 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3184 u64 64),(R Z7260 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3308 128),(R Z7414 u94 94),(R u1 Z11 1)⟩,⟨(R u22 Z1101 22),(R Z4292 u84 84),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1858,(R Z5283 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2519 113),Z6472,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z3528,Z7557,Z176⟩,⟨(R u90 Z1335 90),(R (R Z4742 u8 8) u72 72),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2002,Z5654,Z2002,Z2002⟩,⟨(R u49 Z2682 49),Z6788,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3761,(R Z7701 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1443 90),(R (R Z4868 u8 8) u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2202,(R Z5777 u126 126),Z2202,Z2202⟩,⟨Z2859,Z6941,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z3983 u8 8) u72 72),Z7838,(R u80 Z755 80)⟩,⟨Z1630,(R Z5010 u126 126),Z1630,Z1630⟩,⟨(R u109 Z2315 109),Z6140,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3037 107),Z7088,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R Z7444 u94 94),(R u65 Z30 65)⟩,⟨(R u22 Z1121 22),Z4536,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨Z1887,(R Z5353 u84 84),Z1887,Z1887⟩,⟨(R u113 Z2552 113),(R Z6570 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3585,Z7591,(R u65 Z237 65)⟩,⟨Z1361,(R (R Z4778 u8 8) u72 72),Z1361,Z1361⟩,⟨Z2044,Z5680,Z2044,Z2044⟩,⟨(R u22 Z2749 22),Z6812,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u107 Z558 107),Z3818,Z7750,(R u107 Z558 107)⟩,⟨Z1505,(R (R Z4884 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u107 Z2226 107),(R Z5830 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 Z2881 128),Z6966,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4012 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5043,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2332 45),(R Z6316 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3083 128),Z7163,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,Z7479,(R u65 Z64 65)⟩,⟨(R u87 Z1190 87),Z4604,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1949,(R Z5372 u84 84),Z1949,Z1949⟩,⟨(R u113 Z2604 113),Z6612,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,Z3635,Z7623,Z341⟩,⟨Z1395,(R (R (R (R Z4797 u8 8) u72 72) u84 84) u126 126),Z1395,Z1395⟩,⟨(R Z2072 u8 8),Z5721,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2795,(R Z6848 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u80 Z608 80),Z3848,(R Z7774 u94 94),(R u80 Z608 80)⟩,⟨Z1572,(R (R Z4900 u8 8) u72 72),Z1572,Z1572⟩,⟨(R u43 Z2243 43),Z6000,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2942,(R Z6992 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4038 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1771,(R Z5205 u84 84),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6368 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3143 109),Z7234,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,(R Z7531 u94 94),(R u65 Z116 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z4692,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z1981,(R Z5402 u84 84),Z1981,Z1981⟩,⟨Z2651,Z6725,Z2651,Z2651⟩⟩,⟨⟨Z474,Z3707,(R Z7657 u94 94),Z474⟩,⟨Z1419,(R (R Z4852 u8 8) u72 72),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5754,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2829 87),Z6891,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 Z663 109),Z3877,Z7798,(R u109 Z663 109)⟩,⟨(R u87 Z1603 87),(R Z4946 u84 84),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u107 Z2277 107),Z6062,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2987 90),Z7012,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z1005,Z4108,Z1005,Z1005⟩,⟨(R u107 Z1818 107),Z5265,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2499 49),Z6422,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3232 u64 64),Z7267,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R Z3312 u126 126) 128),Z7419,(R u1 Z18 1)⟩,⟨(R u22 Z1105 22),Z4480,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1863,(R Z5296 u126 126),Z1863,Z1863⟩,⟨(R u49 Z2523 49),Z6486,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3553,Z7567,(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1342 90),(R (R Z4746 u8 8) u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2009,Z5662,Z2009,Z2009⟩,⟨(R u113 Z2712 113),Z6793,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3765,(R Z7733 u94 94),(R u43 Z522 43)⟩,⟨(R u90 Z1452 90),(R (R Z4872 u8 8) u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2206,Z5785,Z2206,Z2206⟩,⟨(R Z2866 u64 64),Z6947,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5018,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2320 109),Z6186,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3045 107),Z7103,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,Z7449,(R u1 Z36 1)⟩,⟨(R u87 Z1178 87),Z4556,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z1892 45),(R Z5358 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2556 113),(R Z6577 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3599,Z7595,(R (R Z269 u8 8) u14 14)⟩,⟨Z1369,(R (R (R Z4782 u8 8) u72 72) u126 126),Z1369,Z1369⟩,⟨Z2049,Z5699,Z2049,Z2049⟩,⟨Z2755,Z6823,Z2755,Z2755⟩⟩,⟨⟨Z579,Z3824,Z7755,Z579⟩,⟨Z1510,(R (R Z4888 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u107 Z2230 107),(R Z5862 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2885,Z6971,Z2885,Z2885⟩⟩,⟨⟨(R u90 Z929 90),(R (R Z4020 u8 8) u72 72),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5050,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2356 109),Z6326,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3090 128),(R Z7193 u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,(R Z7492 u94 94),(R u65 Z68 65)⟩,⟨(R u87 Z1194 87),(R Z4616 u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1962,(R Z5379 u84 84),Z1962,Z1962⟩,⟨Z2626,Z6638,Z2626,Z2626⟩⟩,⟨⟨(R u87 Z345 87),Z3654,(R Z7643 u94 94),(R u87 Z345 87)⟩,⟨Z1400,(R (R Z4840 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2078,Z5727,Z2078,Z2078⟩,⟨(R Z2812 u23 23),(R Z6852 u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z615,Z3859,(R Z7779 u94 94),Z615⟩,⟨Z1578,(R Z4921 u84 84),Z1578,Z1578⟩,⟨(R u43 Z2248 43),Z6008,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,Z6997,Z2952,Z2952⟩⟩,⟨⟨Z993,(R (R (R Z4042 u8 8) u72 72) u126 126),Z993,Z993⟩,⟨Z1775,Z5248,Z1775,Z1775⟩,⟨(R Z2457 u16 16),Z6386,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3151 109),Z7251,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R Z7535 u94 94),(R u65 Z126 65)⟩,⟨(R Z1275 u26 26),(R Z4703 u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1985,(R (R Z5406 u84 84) u126 126),Z1985,Z1985⟩,⟨Z2659,Z6754,Z2659,Z2659⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3713,Z7664,(R (R Z484 u14 14) u26 26)⟩,⟨Z1423,(R (R Z4856 u8 8) u72 72),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5759 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2833 87),Z6905,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z702 78),Z3881,Z7809,(R u78 Z702 78)⟩,⟨Z1611,Z4992,Z1611,Z1611⟩,⟨(R u45 Z2299 45),Z6074,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,Z7023,Z2999,Z2999⟩⟩,⟨⟨Z1009,(R Z4190 u84 84),Z1009,Z1009⟩,⟨(R u107 Z1830 107),Z5269,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3238 128),Z7283,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R Z3316 u126 126) 128),(R Z7425 u94 94),(R u65 Z22 65)⟩,⟨(R u22 Z1109 22),(R Z4508 u126 126),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1876,Z5302,Z1876,Z1876⟩,⟨(R u49 Z2528 49),Z6524,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3560,Z7571,(R u1 Z195 1)⟩,⟨(R u90 Z1349 90),(R (R Z4750 u8 8) u72 72),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2018,Z5668,Z2018,Z2018⟩,⟨(R u113 Z2719 113),Z6800,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3774,(R Z7737 u94 94),(R u107 Z542 107)⟩,⟨Z1467,(R (R Z4876 u8 8) u72 72),Z1467,Z1467⟩,⟨(R u43 Z2214 43),Z5802,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z2871 128),Z6955,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4004 u8 8) u72 72),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1656,(R Z5027 u126 126),Z1656,Z1656⟩,⟨(R u109 Z2324 109),Z6296,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3067,Z7133,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R Z7456 u94 94),(R u1 Z40 1)⟩,⟨(R u87 Z1182 87),Z4572,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z1918 109),(R Z5362 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2575,(R Z6585 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z300,Z3614,(R Z7600 u94 94),Z300⟩,⟨Z1385,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1385,Z1385⟩,⟨Z2054,Z5708,Z2054,Z2054⟩,⟨(R (R Z2782 u86 86) u126 126),Z6833,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),Z3829,Z7763,(R Z590 u16 16)⟩,⟨(R Z1516 u94 94),(R (R (R Z4892 u8 8) u72 72) u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2235 107),(R Z5871 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2898 49),Z6975,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4026 u8 8) u72 72),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1745,(R Z5196 u84 84),Z1745,Z1745⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6336,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3098,Z7211,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z87,Z3434,Z7506,Z87⟩,⟨(R u87 Z1198 87),Z4640,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1967,(R Z5385 u84 84),Z1967,Z1967⟩,⟨Z2639,Z6682,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z414 1),Z3674,Z7647,(R u1 Z414 1)⟩,⟨Z1407,(R (R Z4844 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2086,Z5738,Z2086,Z2086⟩,⟨(R u87 Z2817 87),Z6865,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z634 45),Z3863,(R Z7784 u94 94),(R u45 Z634 45)⟩,⟨Z1585,Z4929,Z1585,Z1585⟩,⟨(R u43 Z2252 43),Z6032,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2963,(R Z7002 u94 94),Z2963,Z2963⟩⟩,⟨⟨Z997,(R (R Z4047 u8 8) u72 72),Z997,Z997⟩,⟨Z1780,Z5255,Z1780,Z1780⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6404,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R Z3179 u64 64),Z7255,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3501,Z7546,Z139⟩,⟨(R u90 Z1281 90),(R Z4716 u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1989,(R Z5411 u84 84),Z1989,Z1989⟩,⟨Z2668,Z6780,Z2668,Z2668⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3724,Z7674,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1433,(R (R Z4860 u8 8) u72 72),Z1433,Z1433⟩,⟨Z2155,Z5763,Z2155,Z2155⟩,⟨Z2843,Z6913,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z715 78),Z3885,Z7818,(R u78 Z715 78)⟩,⟨(R u87 Z1615 87),Z4997,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2307 45),Z6094,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3009 43),Z7043,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u87 Z1083 87),Z4212,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1841,Z5273,Z1841,Z1841⟩,⟨(R u113 Z2511 113),Z6442,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3246 128),(R Z7402 u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3298 128),Z7408,(R u1 Z4 1)⟩,⟨(R u22 Z1098 22),Z4252,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1851,Z5279,Z1851,Z1851⟩,⟨(R u113 Z2516 113),Z6464,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3521,Z7552,(R Z163 u8 8)⟩,⟨Z1292,(R (R Z4739 u8 8) u72 72),Z1292,Z1292⟩,⟨Z1994,(R Z5416 u84 84),Z1994,Z1994⟩,⟨(R Z2679 u84 84),Z6785,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u90 Z501 90),Z3758,Z7683,(R u90 Z501 90)⟩,⟨(R Z1439 u26 26),(R (R Z4865 u8 8) u72 72),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2198,Z5769,Z2198,Z2198⟩,⟨Z2852,(R Z6937 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z3975 u8 8) u72 72),Z7834,(R Z747 u16 16)⟩,⟨Z1625,Z5006,Z1625,Z1625⟩,⟨(R u45 Z2312 45),(R Z6134 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3031 107),Z7077,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3321,Z7430,(R u65 Z27 65)⟩,⟨(R u22 Z1114 22),Z4520,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1884,(R Z5308 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2549 113),Z6554,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3581,Z7584,(R u65 Z227 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4775 u8 8) u72 72),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2038,Z5674,Z2038,Z2038⟩,⟨Z2734,Z6808,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z554 107),Z3799,Z7744,(R u107 Z554 107)⟩,⟨Z1490,(R (R (R Z4881 u8 8) u72 72) u126 126),Z1490,Z1490⟩,⟨(R u43 Z2223 43),(R Z5816 u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2878,Z6963,Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4009 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1668 80),Z5033,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2329,Z6310,Z2329,Z2329⟩,⟨(R Z3077 u64 64),(R Z7141 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,Z7464,(R u1 Z45 1)⟩,⟨(R u87 Z1187 87),Z4588,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1939,(R Z5369 u84 84),Z1939,Z1939⟩,⟨(R u49 Z2591 49),(R Z6594 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3620,Z7614,(R (R Z324 u8 8) u23 23)⟩,⟨Z1390,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1390,Z1390⟩,⟨Z2063,Z5714,Z2063,Z2063⟩,⟨Z2787,Z6843,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z602 80),Z3843,(R Z7771 u94 94),(R u80 Z602 80)⟩,⟨(R u22 Z1528 22),(R (R Z4897 u8 8) u72 72),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u107 Z2240 107),Z5992,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),Z6980,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4033 u8 8) u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1768,(R Z5202 u84 84),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6356,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u45 Z3113 45),Z7223,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,Z7525,(R u1 Z101 1)⟩,⟨(R u22 Z1214 22),Z4680,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1975,(R Z5392 u84 84),Z1975,Z1975⟩,⟨Z2648,Z6719,Z2648,Z2648⟩⟩,⟨⟨Z455,Z3684,(R Z7654 u94 94),Z455⟩,⟨Z1412,(R (R Z4849 u8 8) u72 72),Z1412,Z1412⟩,⟨(R Z2099 u72 72),Z5749,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2823 87),Z6874,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 Z657 109),Z3874,(R Z7791 u94 94),(R u109 Z657 109)⟩,⟨Z1599,(R Z4940 u84 84),Z1599,Z1599⟩,⟨(R u107 Z2273 107),Z6054,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2976 90),(R Z7007 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z1002,Z4092,Z1002,Z1002⟩,⟨(R u43 Z1801 43),Z5260,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2495 49),(R Z6416 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3211,(R Z7261 u94 94),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 Z3309 128),Z7415,(R u1 Z14 1)⟩,⟨(R u22 Z1102 22),(R Z4293 u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1859,Z5287,Z1859,Z1859⟩,⟨(R u113 Z2520 113),Z6476,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z182,Z3545,Z7558,Z182⟩,⟨(R u90 Z1336 90),(R (R Z4743 u8 8) u72 72),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2003,Z5658,Z2003,Z2003⟩,⟨(R u49 Z2688 49),Z6789,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3762,(R Z7703 u94 94),(R u90 Z505 90)⟩,⟨Z1446,(R (R Z4869 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2203,Z5778,Z2203,Z2203⟩,⟨(R Z2861 u64 64),Z6942,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z776,(R (R Z3984 u8 8) u72 72),Z7840,Z776⟩,⟨Z1636,Z5011,Z1636,Z1636⟩,⟨(R u109 Z2316 109),Z6154,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3041 107),Z7097,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z7445,(R u65 Z32 65)⟩,⟨(R u87 Z1175 87),Z4540,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1888,(R Z5354 u84 84),Z1888,Z1888⟩,⟨(R u113 Z2553 113),(R Z6572 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3586,Z7592,(R u65 Z239 65)⟩,⟨Z1362,(R (R Z4779 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2046,(R Z5685 u126 126),Z2046,Z2046⟩,⟨(R u22 Z2750 22),Z6814,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z559,Z3820,Z7751,Z559⟩,⟨Z1506,(R (R Z4885 u8 8) u72 72),Z1506,Z1506⟩,⟨(R u107 Z2227 107),(R Z5852 u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2882,Z6967,Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4015 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5046,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2334 45),Z6318,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3085 128),Z7165,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3413,Z7480,(R u65 Z65 65)⟩,⟨(R u87 Z1191 87),Z4606,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1955,(R Z5373 u84 84),Z1955,Z1955⟩,⟨(R u113 Z2605 113),Z6614,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3637,Z7627,(R u87 Z342 87)⟩,⟨Z1397,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1397,Z1397⟩,⟨(R Z2073 u8 8),Z5722,(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨(R Z2809 u23 23),(R Z6849 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u80 Z609 80),Z3849,(R Z7776 u94 94),(R u80 Z609 80)⟩,⟨Z1573,(R (R (R Z4901 u8 8) u72 72) u126 126),Z1573,Z1573⟩,⟨(R u43 Z2245 43),Z6005,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,Z6994,Z2946,Z2946⟩⟩,⟨⟨Z990,(R (R Z4039 u8 8) u72 72),Z990,Z990⟩,⟨Z1772,(R (R Z5206 u84 84) u126 126),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6370,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7248 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R Z7532 u94 94),(R u65 Z117 65)⟩,⟨(R u87 Z1236 87),Z4696,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1982,(R Z5403 u84 84),Z1982,Z1982⟩,⟨Z2652,Z6727,Z2652,Z2652⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3708,(R Z7658 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1420,(R (R Z4853 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5755,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2830,(R Z6892 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u109 Z664 109),Z3878,Z7799,(R u109 Z664 109)⟩,⟨Z1605,(R Z4947 u84 84),Z1605,Z1605⟩,⟨(R u107 Z2278 107),(R Z6066 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2988 90),Z7014,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z1006,(R Z4114 u126 126),Z1006,Z1006⟩,⟨(R u107 Z1819 107),(R Z5266 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2500 49),Z6426,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3234 u64 64),Z7268,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R Z3313 u126 126) 128),Z7420,(R u65 Z19 65)⟩,⟨(R u22 Z1106 22),Z4484,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1867,Z5298,Z1867,Z1867⟩,⟨(R u49 Z2524 49),Z6488,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3555,Z7568,(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1343 90),(R (R Z4747 u8 8) u72 72),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2012,Z5664,Z2012,Z2012⟩,⟨(R u113 Z2713 113),Z6794,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3767,(R Z7734 u94 94),(R u43 Z525 43)⟩,⟨(R u90 Z1455 90),(R (R Z4873 u8 8) u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2210 43),(R Z5786 u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2867,Z6949,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4001 u8 8) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5020,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),Z6188,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3047,(R Z7109 u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R Z7453 u94 94),(R u1 Z37 1)⟩,⟨(R u87 Z1179 87),Z4560,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z1898 45),(R Z5359 u84 84),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2557 113),(R Z6580 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3601,(R Z7597 u94 94),(R u78 Z282 78)⟩,⟨Z1371,(R (R Z4783 u8 8) u72 72),Z1371,Z1371⟩,⟨Z2050,(R Z5700 u126 126),Z2050,Z2050⟩,⟨Z2763,Z6824,Z2763,Z2763⟩⟩,⟨⟨(R Z586 u16 16),Z3825,Z7757,(R Z586 u16 16)⟩,⟨(R Z1513 u94 94),(R (R Z4889 u8 8) u72 72),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2232 107),(R Z5866 u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z2886 128),Z6972,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z4023 u8 8) u72 72),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5054 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2357 109),Z6328,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3091 128),(R Z7206 u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3427,Z7502,(R u65 Z69 65)⟩,⟨(R u87 Z1195 87),Z4628,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1964,(R Z5381 u84 84),Z1964,Z1964⟩,⟨Z2628,Z6674,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z346 87),Z3656,Z7644,(R u87 Z346 87)⟩,⟨Z1401,(R (R Z4841 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2080,(R Z5730 u126 126),Z2080,Z2080⟩,⟨(R Z2813 u23 23),(R Z6854 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z618,Z3860,(R Z7780 u94 94),Z618⟩,⟨Z1579,Z4926,Z1579,Z1579⟩,⟨(R u43 Z2249 43),Z6012,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2957,Z6998,Z2957,Z2957⟩⟩,⟨⟨Z994,(R (R (R Z4043 u8 8) u72 72) u126 126),Z994,Z994⟩,⟨Z1776,Z5249,Z1776,Z1776⟩,⟨(R (R Z2458 u16 16) u64 64),Z6392,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3153 u126 126),Z7252,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R Z7536 u94 94),(R u65 Z127 65)⟩,⟨(R Z1276 u26 26),(R Z4704 u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1986,(R Z5407 u84 84),Z1986,Z1986⟩,⟨Z2660,(R Z6755 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3716,Z7665,(R (R Z485 u14 14) u26 26)⟩,⟨Z1430,(R (R (R Z4857 u8 8) u72 72) u126 126),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5760,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,Z6907,Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3882,Z7810,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u87 Z1612 87),Z4993,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2300 45),Z6078,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3002 43),Z7027,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z1042,(R Z4192 u84 84),Z1042,Z1042⟩,⟨Z1833,Z5270,Z1833,Z1833⟩,⟨(R u113 Z2508 113),Z6436,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3239 128),Z7398,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z7426,(R u65 Z23 65)⟩,⟨(R u22 Z1110 22),Z4512,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1878,Z5304,Z1878,Z1878⟩,⟨(R u49 Z2529 49),(R Z6534 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3572,Z7573,(R u1 Z206 1)⟩,⟨(R u90 Z1353 90),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2020,Z5669,Z2020,Z2020⟩,⟨(R u113 Z2720 113),Z6801,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3793,(R Z7738 u94 94),(R u107 Z545 107)⟩,⟨Z1468,(R (R Z4877 u8 8) u72 72),Z1468,Z1468⟩,⟨(R u43 Z2216 43),Z5804,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2873,Z6959,Z2873,Z2873⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4005 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u80 Z1657 80),Z5028,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2325 109),Z6298,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3072,Z7135,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R Z7457 u94 94),(R u1 Z41 1)⟩,⟨(R u87 Z1183 87),Z4580,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1924 109),(R Z5363 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),(R Z6586 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z315,Z3615,(R Z7601 u94 94),Z315⟩,⟨Z1386,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1386,Z1386⟩,⟨Z2055,Z5709,Z2055,Z2055⟩,⟨(R Z2783 u86 86),(R Z6839 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z591 u16 16),Z3830,Z7764,(R Z591 u16 16)⟩,⟨(R Z1517 u94 94),(R (R Z4893 u8 8) u72 72),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2236 107),Z5972,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2902 49),Z6976,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4027 u8 8) u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1748,(R Z5197 u84 84),Z1748,Z1748⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6338,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3102,Z7213,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z88,Z3436,Z7507,Z88⟩,⟨(R u87 Z1199 87),(R Z4644 u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1968,(R Z5387 u84 84),Z1968,Z1968⟩,⟨Z2642,Z6690,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z434 65),Z3675,Z7648,(R u65 Z434 65)⟩,⟨Z1408,(R (R Z4845 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2087,(R Z5741 u126 126),Z2087,Z2087⟩,⟨Z2819,Z6869,Z2819,Z2819⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3864,(R Z7785 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1588,Z4932,Z1588,Z1588⟩,⟨(R u107 Z2269 107),Z6042,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2968 u26 26),(R Z7003 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z998,(R (R Z4048 u8 8) u72 72),Z998,Z998⟩,⟨Z1781,(R Z5256 u126 126),Z1781,Z1781⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6406,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R Z3180 u64 64),(R Z7257 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z7547,Z141⟩,⟨(R u90 Z1283 90),(R Z4724 u126 126),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1990,(R Z5412 u84 84),Z1990,Z1990⟩,⟨Z2671,Z6781,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z492 78),Z3733,Z7675,(R u78 Z492 78)⟩,⟨(R Z1434 u26 26),(R (R Z4861 u8 8) u72 72),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2175,Z5764,Z2175,Z2175⟩,⟨Z2844,Z6932,Z2844,Z2844⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z3886,Z7819,(R (R u78 Z722 78) u94 94)⟩,⟨(R u87 Z1616 87),Z4999,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2308 45),Z6110,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3011 43),(R Z7044 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z1084 87),Z4218,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1843,Z5274,Z1843,Z1843⟩,⟨(R u113 Z2512 113),Z6454,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3263,Z7403,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3299 128),Z7411,(R u1 Z8 1)⟩,⟨(R u22 Z1099 22),(R Z4274 u84 84),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1853,Z5281,Z1853,Z1853⟩,⟨(R u113 Z2517 113),Z6466,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3522,Z7553,(R Z164 u8 8)⟩,⟨Z1293,(R (R Z4740 u8 8) u72 72),Z1293,Z1293⟩,⟨Z1995,(R (R Z5417 u84 84) u126 126),Z1995,Z1995⟩,⟨(R Z2680 u84 84),Z6786,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3759,(R Z7698 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1440 90),(R (R (R Z4866 u8 8) u72 72) u126 126),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2200,(R Z5772 u126 126),Z2200,Z2200⟩,⟨Z2853,Z6938,Z2853,Z2853⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z3976 u8 8) u72 72),Z7835,(R Z748 u16 16)⟩,⟨Z1626,Z5007,Z1626,Z1626⟩,⟨(R u109 Z2313 109),(R Z6136 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3033 107),Z7078,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3322,Z7431,(R u65 Z28 65)⟩,⟨(R u22 Z1115 22),Z4524,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1885,(R Z5312 u126 126),Z1885,Z1885⟩,⟨(R u113 Z2550 113),Z6556,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,(R Z7588 u94 94),(R u65 Z232 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4776 u8 8) u72 72),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2041,Z5675,Z2041,Z2041⟩,⟨(R u22 Z2743 22),(R Z6809 u94 94),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u107 Z556 107),Z3800,Z7748,(R u107 Z556 107)⟩,⟨Z1491,(R (R Z4882 u8 8) u72 72),Z1491,Z1491⟩,⟨(R u43 Z2224 43),Z5820,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,Z6964,Z2879,Z2879⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4010 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5034 u126 126),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u45 Z2330 45),Z6312,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3078 u64 64),(R Z7142 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3388,Z7474,(R u65 Z62 65)⟩,⟨(R u87 Z1188 87),Z4592,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1943,(R Z5370 u84 84),Z1943,Z1943⟩,⟨(R u113 Z2602 113),Z6608,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3632,Z7619,(R (R Z325 u8 8) u23 23)⟩,⟨Z1391,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1391,Z1391⟩,⟨Z2066,(R Z5715 u126 126),Z2066,Z2066⟩,⟨Z2790,Z6844,Z2790,Z2790⟩⟩,⟨⟨(R u80 Z603 80),Z3845,(R Z7772 u94 94),(R u80 Z603 80)⟩,⟨(R u22 Z1534 22),(R (R Z4898 u8 8) u72 72),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u107 Z2241 107),(R Z5994 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),(R Z6983 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4035 u8 8) u72 72),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1769,(R Z5203 u84 84),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6364,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3115 45),Z7228,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,Z7526,(R u1 Z104 1)⟩,⟨(R u22 Z1216 22),Z4684,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1976,(R Z5394 u84 84),Z1976,Z1976⟩,⟨Z2649,Z6721,Z2649,Z2649⟩⟩,⟨⟨Z459,Z3690,(R Z7655 u94 94),Z459⟩,⟨Z1413,(R (R Z4850 u8 8) u72 72),Z1413,Z1413⟩,⟨(R Z2100 u72 72),(R Z5750 u126 126),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2827,Z6875,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z659 109),Z3875,(R Z7792 u94 94),(R u109 Z659 109)⟩,⟨(R u87 Z1600 87),(R Z4942 u84 84),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2274 107),Z6056,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2982 90),Z7009,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z1003,Z4100,Z1003,Z1003⟩,⟨(R u43 Z1802 43),Z5262,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2496 49),Z6418,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3226,(R Z7262 u94 94),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3310 128),Z7417,(R u1 Z15 1)⟩,⟨(R u22 Z1103 22),(R Z4296 u84 84),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1861,Z5289,Z1861,Z1861⟩,⟨(R u113 Z2521 113),Z6478,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3547,Z7562,(R (R Z188 u72 72) u84 84)⟩,⟨(R u90 Z1337 90),(R (R Z4744 u8 8) u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2006,Z5660,Z2006,Z2006⟩,⟨(R u49 Z2694 49),Z6790,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z512,Z3763,Z7708,Z512⟩,⟨Z1449,(R (R Z4870 u8 8) u72 72),Z1449,Z1449⟩,⟨Z2204,Z5782,Z2204,Z2204⟩,⟨(R Z2864 u64 64),Z6943,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R (R Z3986 u8 8) u72 72) u84 84),Z7843,(R u80 (R u78 Z804 78) 80)⟩,⟨(R Z1646 u16 16),Z5016,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 Z2317 109),Z6156,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3042 107),(R Z7098 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,Z7447,(R u65 Z34 65)⟩,⟨(R u87 Z1176 87),Z4544,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1889,(R Z5356 u84 84),Z1889,Z1889⟩,⟨(R u113 Z2554 113),(R Z6574 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z244,Z3589,Z7593,Z244⟩,⟨Z1365,(R (R Z4780 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2047,Z5693,Z2047,Z2047⟩,⟨(R u22 Z2752 22),Z6819,(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z565,Z3821,Z7752,Z565⟩,⟨Z1507,(R (R Z4886 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u107 Z2228 107),(R Z5855 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z2883 128),Z6968,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z883,(R (R Z4016 u8 8) u72 72),Z883,Z883⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5048,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2335 45),Z6320,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3087,Z7188,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,Z7483,(R u65 Z66 65)⟩,⟨(R u87 Z1192 87),Z4608,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1956,(R Z5375 u84 84),Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z6616,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3639,Z7628,(R u87 Z343 87)⟩,⟨Z1398,(R (R Z4838 u8 8) u72 72),Z1398,Z1398⟩,⟨Z2076,(R Z5723 u126 126),Z2076,Z2076⟩,⟨(R Z2810 u23 23),(R Z6850 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u80 Z610 80),Z3854,(R Z7777 u94 94),(R u80 Z610 80)⟩,⟨Z1575,(R (R Z4902 u8 8) u72 72),Z1575,Z1575⟩,⟨(R u43 Z2246 43),Z6006,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2947,Z6995,Z2947,Z2947⟩⟩,⟨⟨Z991,(R (R Z4040 u8 8) u72 72),Z991,Z991⟩,⟨Z1773,(R Z5207 u84 84),Z1773,Z1773⟩,⟨Z2435,Z6372,Z2435,Z2435⟩,⟨(R u109 Z3147 109),Z7249,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R Z7533 u94 94),(R u65 Z118 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z4701 u126 126),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z1983,(R Z5404 u84 84),Z1983,Z1983⟩,⟨Z2653,Z6733,Z2653,Z2653⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3710,Z7662,(R (R Z482 u14 14) u26 26)⟩,⟨Z1421,(R (R Z4854 u8 8) u72 72),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5756,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2831 87),Z6897,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3879,Z7804,(R u80 (R u78 Z698 78) 80)⟩,⟨(R u87 Z1609 87),(R Z4949 u84 84),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2294,(R Z6068 u94 94),Z2294,Z2294⟩,⟨(R u90 Z2992 90),Z7018,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z1007,(R Z4116 u126 126),Z1007,Z1007⟩,⟨(R u107 Z1827 107),Z5267,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2505 49),Z6428,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3235 u64 64),Z7278,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R Z3314 u126 126) 128),Z7423,(R u65 Z20 65)⟩,⟨(R u22 Z1107 22),Z4494,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1870,Z5299,Z1870,Z1870⟩,⟨(R u49 Z2525 49),(R Z6498 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3557,(R Z7569 u94 94),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1347 90),(R (R Z4748 u8 8) u72 72),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2015,Z5665,Z2015,Z2015⟩,⟨(R u113 Z2714 113),Z6796,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3769,(R Z7735 u94 94),(R u43 Z531 43)⟩,⟨(R Z1464 u84 84),(R (R (R Z4874 u8 8) u72 72) u126 126),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u43 Z2212 43),(R Z5788 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z2868 128),(R Z6950 u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z4002 u8 8) u72 72),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5023,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),(R Z6198 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,(R Z7128 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R Z7454 u94 94),(R u1 Z38 1)⟩,⟨(R u87 Z1180 87),Z4566,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z1899 45),(R Z5360 u84 84),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2558 113),(R Z6582 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3610,(R Z7598 u94 94),(R u78 Z291 78)⟩,⟨Z1383,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1383,Z1383⟩,⟨Z2051,Z5701,Z2051,Z2051⟩,⟨Z2772,Z6825,Z2772,Z2772⟩⟩,⟨⟨(R Z587 u16 16),Z3826,Z7759,(R Z587 u16 16)⟩,⟨(R Z1514 u94 94),(R (R Z4890 u8 8) u72 72),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2233 107),Z5867,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2889,(R Z6973 u94 94),Z2889,Z2889⟩⟩,⟨⟨Z936,(R (R Z4024 u8 8) u72 72),Z936,Z936⟩,⟨Z1731,Z5055,Z1731,Z1731⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6332,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u128 Z3096 128),Z7209,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,(R Z7503 u94 94),(R u65 Z70 65)⟩,⟨(R u87 Z1196 87),Z4632,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1965,(R Z5382 u84 84),Z1965,Z1965⟩,⟨Z2633,Z6676,Z2633,Z2633⟩⟩,⟨⟨(R Z348 u72 72),Z3671,Z7645,(R Z348 u72 72)⟩,⟨Z1403,(R (R Z4842 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2081,(R Z5736 u126 126),Z2081,Z2081⟩,⟨Z2815,Z6857,Z2815,Z2815⟩⟩,⟨⟨(R u45 Z631 45),Z3861,(R Z7782 u94 94),(R u45 Z631 45)⟩,⟨Z1582,Z4927,Z1582,Z1582⟩,⟨(R u43 Z2250 43),Z6014,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2958,Z6999,Z2958,Z2958⟩⟩,⟨⟨Z995,(R (R (R Z4044 u8 8) u72 72) u126 126),Z995,Z995⟩,⟨Z1777,Z5250,Z1777,Z1777⟩,⟨(R (R Z2459 u16 16) u64 64),Z6394,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3163,Z7253,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R Z7537 u94 94),(R u65 Z128 65)⟩,⟨(R Z1278 u26 26),Z4708,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1987,(R Z5409 u84 84),Z1987,Z1987⟩,⟨Z2665,Z6758,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z486 78),Z3719,Z7669,(R u78 Z486 78)⟩,⟨Z1431,(R (R Z4858 u8 8) u72 72),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5761,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R Z6908 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3883,Z7812,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u87 Z1613 87),Z4994,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2301 45),Z6082,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3005 43),Z7031,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z1068 u23 23),Z4206,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1837,Z5271,Z1837,Z1837⟩,⟨(R u113 Z2509 113),Z6438,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3241 128),Z7399,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z7427,(R u65 Z24 65)⟩,⟨(R u22 Z1111 22),Z4514,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1879,(R Z5305 u126 126),Z1879,Z1879⟩,⟨(R u49 Z2530 49),(R Z6536 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,Z7574,(R u65 Z221 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z4772 u8 8) u72 72),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2021,(R Z5670 u126 126),Z2021,Z2021⟩,⟨(R u113 Z2725 113),Z6802,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3794,(R Z7739 u94 94),(R u107 Z547 107)⟩,⟨Z1471,(R (R Z4878 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u43 Z2217 43),(R Z5805 u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 Z2874 128),Z6960,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4006 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1659 80),Z5029,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 Z2326 109),Z6300,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3073 u64 64),(R Z7138 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R Z7458 u94 94),(R u1 Z42 1)⟩,⟨(R u87 Z1184 87),(R Z4582 u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1925 109),(R Z5364 u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2578 49),(R Z6587 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z318,Z3616,(R Z7602 u94 94),Z318⟩,⟨Z1387,(R (R (R Z4791 u8 8) u72 72) u84 84),Z1387,Z1387⟩,⟨Z2057,Z5711,Z2057,Z2057⟩,⟨(R (R Z2784 u86 86) u126 126),Z6840,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u80 Z596 80),Z3831,Z7766,(R u80 Z596 80)⟩,⟨Z1518,(R (R Z4894 u8 8) u72 72),Z1518,Z1518⟩,⟨(R u107 Z2237 107),Z5976,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2908 49),Z6977,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z960,(R (R Z4028 u8 8) u72 72),Z960,Z960⟩,⟨Z1754,(R Z5198 u84 84),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6340,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3105,Z7215,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,Z7508,(R u1 Z89 1)⟩,⟨(R u87 Z1200 87),Z4648,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1969,(R (R Z5388 u84 84) u126 126),Z1969,Z1969⟩,⟨Z2645,Z6694,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z440 65),Z3677,Z7650,(R u65 Z440 65)⟩,⟨Z1409,(R (R Z4846 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2089,Z5744,Z2089,Z2089⟩,⟨(R u87 Z2820 87),Z6870,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3866,(R Z7787 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1591,Z4934,Z1591,Z1591⟩,⟨(R u107 Z2270 107),Z6044,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2970 u26 26),(R Z7004 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z999,Z4056,Z999,Z999⟩,⟨Z1782,Z5257,Z1782,Z1782⟩,⟨(R u49 Z2490 49),Z6410,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3181 u64 64),(R Z7258 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z155,Z3505,Z7548,Z155⟩,⟨(R u90 Z1284 90),(R Z4732 u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1991,(R (R Z5413 u84 84) u126 126),Z1991,Z1991⟩,⟨Z2675,Z6782,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z496 78),Z3735,Z7678,(R u78 Z496 78)⟩,⟨(R Z1435 u26 26),(R (R Z4862 u8 8) u72 72),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2176,Z5765,Z2176,Z2176⟩,⟨Z2846,Z6933,Z2846,Z2846⟩⟩,⟨⟨Z724,(R (R Z3895 u8 8) u72 72),Z7821,Z724⟩,⟨Z1617,Z5002,Z1617,Z1617⟩,⟨(R u45 Z2309 45),Z6112,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3016 43),Z7068,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z1093 u86 86),Z4232,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1847,(R Z5275 u126 126),Z1847,Z1847⟩,⟨(R u113 Z2513 113),Z6456,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3295 128),Z7405,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3307 128),Z7413,(R u1 Z9 1)⟩,⟨(R u22 Z1100 22),(R Z4286 u84 84),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1856,Z5282,Z1856,Z1856⟩,⟨(R u113 Z2518 113),Z6468,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z165,Z3525,Z7555,Z165⟩,⟨Z1306,(R (R Z4741 u8 8) u72 72),Z1306,Z1306⟩,⟨Z1996,Z5653,Z1996,Z1996⟩,⟨Z2681,Z6787,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z503 78),Z3760,(R Z7699 u94 94),(R u78 Z503 78)⟩,⟨(R u90 Z1442 90),(R (R Z4867 u8 8) u72 72),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2201,Z5775,Z2201,Z2201⟩,⟨Z2856,Z6940,Z2856,Z2856⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z3982 u8 8) u72 72),Z7837,(R Z749 u16 16)⟩,⟨Z1627,Z5009,Z1627,Z1627⟩,⟨(R u109 Z2314 109),Z6138,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3035 107),(R Z7086 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3324,Z7432,(R u65 Z29 65)⟩,⟨(R u22 Z1118 22),Z4532,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z1886,(R Z5352 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2551 113),Z6560,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3583,Z7590,(R u65 Z233 65)⟩,⟨Z1360,(R (R Z4777 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2043,(R Z5678 u126 126),Z2043,Z2043⟩,⟨Z2748,Z6811,Z2748,Z2748⟩⟩,⟨⟨(R u107 Z557 107),Z3811,Z7749,(R u107 Z557 107)⟩,⟨Z1503,(R (R Z4883 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u43 Z2225 43),(R Z5821 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z2880 128),Z6965,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4011 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5042,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u45 Z2331 45),(R Z6314 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3079 128),(R Z7143 u94 94),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,Z7475,(R u65 Z63 65)⟩,⟨(R u87 Z1189 87),Z4600,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1946,(R (R Z5371 u84 84) u126 126),Z1946,Z1946⟩,⟨(R u113 Z2603 113),Z6610,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3633,Z7621,(R u87 Z340 87)⟩,⟨Z1394,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1394,Z1394⟩,⟨Z2070,Z5716,Z2070,Z2070⟩,⟨Z2793,Z6846,Z2793,Z2793⟩⟩,⟨⟨Z605,Z3847,(R Z7773 u94 94),Z605⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R (R Z4899 u8 8) u72 72) u126 126),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨Z2242,(R Z5996 u94 94),Z2242,Z2242⟩,⟨(R u113 Z2937 113),Z6986,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z982,(R (R Z4036 u8 8) u72 72),Z982,Z982⟩,⟨Z1770,(R Z5204 u84 84),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6366 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3121 45),(R Z7229 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,Z7527,(R u65 Z115 65)⟩,⟨Z1219,(R Z4688 u126 126),Z1219,Z1219⟩,⟨Z1979,(R Z5398 u84 84),Z1979,Z1979⟩,⟨Z2650,(R Z6722 u94 94),Z2650,Z2650⟩⟩,⟨⟨Z463,Z3694,(R Z7656 u94 94),Z463⟩,⟨Z1418,(R (R Z4851 u8 8) u72 72),Z1418,Z1418⟩,⟨(R Z2101 u72 72),(R Z5752 u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2828 87),Z6886,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z660 109),Z3876,(R Z7794 u94 94),(R u109 Z660 109)⟩,⟨Z1602,(R Z4943 u84 84),Z1602,Z1602⟩,⟨(R u107 Z2276 107),Z6058,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2986,Z7010,Z2986,Z2986⟩⟩,⟨⟨Z1004,Z4104,Z1004,Z1004⟩,⟨(R u107 Z1815 107),Z5263,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2497 49),Z6420,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3229,(R Z7263 u94 94),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R Z3311 u126 126) 128),Z7418,(R u1 Z16 1)⟩,⟨(R u22 Z1104 22),(R (R Z4308 u84 84) u126 126),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1862,(R Z5290 u126 126),Z1862,Z1862⟩,⟨Z2522,Z6480,Z2522,Z2522⟩⟩,⟨⟨(R Z189 u72 72),Z3550,Z7564,(R Z189 u72 72)⟩,⟨(R u90 Z1341 90),(R (R Z4745 u8 8) u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2008,(R Z5661 u126 126),Z2008,Z2008⟩,⟨(R u113 Z2708 113),Z6791,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3764,Z7719,(R u43 Z519 43)⟩,⟨(R u90 Z1451 90),(R (R Z4871 u8 8) u72 72),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2205,(R Z5784 u126 126),Z2205,Z2205⟩,⟨(R Z2865 u64 64),Z6944,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R (R Z3987 u8 8) u72 72) u84 84),Z7846,(R u80 (R u78 Z806 78) 80)⟩,⟨(R Z1647 u64 64),Z5017,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2319 109),Z6182,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3044 107),Z7102,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z35,Z3333,Z7448,Z35⟩,⟨(R u87 Z1177 87),Z4554,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1890,(R Z5357 u84 84),Z1890,Z1890⟩,⟨(R u113 Z2555 113),(R Z6576 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z3591,Z7594,Z247⟩,⟨Z1368,(R (R Z4781 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2048,(R Z5696 u126 126),Z2048,Z2048⟩,⟨(R u22 Z2754 22),(R Z6820 u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z568,Z3823,Z7754,Z568⟩,⟨Z1509,(R (R (R Z4887 u8 8) u72 72) u126 126),Z1509,Z1509⟩,⟨(R u107 Z2229 107),Z5856,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z2884 128),Z6969,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4019 u8 8) u72 72),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5049 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2337 45),Z6324,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3089 128),Z7190,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3418,Z7484,(R u65 Z67 65)⟩,⟨(R u87 Z1193 87),Z4612,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1959,(R Z5376 u84 84),Z1959,Z1959⟩,⟨(R u113 Z2617 113),Z6620,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z344,Z3641,(R Z7634 u94 94),Z344⟩,⟨Z1399,(R (R Z4839 u8 8) u72 72),Z1399,Z1399⟩,⟨Z2077,Z5724,Z2077,Z2077⟩,⟨(R Z2811 u23 23),(R Z6851 u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z611,Z3858,(R Z7778 u94 94),Z611⟩,⟨Z1576,(R (R (R Z4903 u8 8) u72 72) u126 126),Z1576,Z1576⟩,⟨(R u43 Z2247 43),Z6007,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2949,Z6996,Z2949,Z2949⟩⟩,⟨⟨Z992,(R (R (R Z4041 u8 8) u72 72) u126 126),Z992,Z992⟩,⟨Z1774,Z5247,Z1774,Z1774⟩,⟨(R Z2456 u64 64),Z6384,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3150 109),Z7250,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R Z7534 u94 94),(R u65 Z125 65)⟩,⟨Z1254,(R Z4702 u126 126),Z1254,Z1254⟩,⟨Z1984,(R Z5405 u84 84),Z1984,Z1984⟩,⟨Z2654,Z6742,Z2654,Z2654⟩⟩,⟨⟨(R Z483 u26 26),Z3712,Z7663,(R Z483 u26 26)⟩,⟨Z1422,(R (R Z4855 u8 8) u72 72),Z1422,Z1422⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5758,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2832 87),Z6904,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z3880,Z7808,(R u80 (R u78 Z699 78) 80)⟩,⟨Z1610,Z4991,Z1610,Z1610⟩,⟨(R u45 Z2298 45),Z6072,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2993 u126 126),Z7022,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z1008,Z4120,Z1008,Z1008⟩,⟨(R u107 Z1828 107),Z5268,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2506 113),Z6430,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3236 u64 64),Z7279,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3315 128),Z7424,(R u65 Z21 65)⟩,⟨(R u22 Z1108 22),Z4496,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1875,(R Z5301 u126 126),Z1875,Z1875⟩,⟨(R u49 Z2526 49),Z6518,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3559,Z7570,Z194⟩,⟨(R u90 Z1348 90),(R (R (R Z4749 u8 8) u72 72) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2017,Z5666,Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R Z6797 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z533,Z3773,(R Z7736 u94 94),Z533⟩,⟨Z1466,(R (R Z4875 u8 8) u72 72),Z1466,Z1466⟩,⟨(R u43 Z2213 43),(R Z5800 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2870,Z6953,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z4003 u8 8) u72 72),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5026,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),Z6218,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3056,Z7130,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R Z7455 u94 94),(R u1 Z39 1)⟩,⟨(R u87 Z1181 87),Z4568,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z1904 45),(R (R Z5361 u84 84) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2574,(R Z6584 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3613,(R Z7599 u94 94),(R (R Z296 u72 72) u86 86)⟩,⟨Z1384,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1384,Z1384⟩,⟨Z2052,(R Z5705 u126 126),Z2052,Z2052⟩,⟨(R Z2781 u126 126),(R Z6830 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z588 u16 16),Z3828,Z7761,(R Z588 u16 16)⟩,⟨(R Z1515 u94 94),(R (R Z4891 u8 8) u72 72),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2234 107),(R Z5868 u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2893,Z6974,Z2893,Z2893⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4025 u8 8) u72 72),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1742,(R Z5056 u126 126),Z1742,Z1742⟩,⟨(R u109 Z2360 109),Z6334,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3097 128),Z7210,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,Z7505,(R u65 Z71 65)⟩,⟨(R u87 Z1197 87),Z4636,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1966,(R Z5384 u84 84),Z1966,Z1966⟩,⟨Z2636,Z6680,Z2636,Z2636⟩⟩,⟨⟨Z406,Z3672,Z7646,Z406⟩,⟨Z1404,(R (R Z4843 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2083,Z5737,Z2083,Z2083⟩,⟨Z2816,Z6863,Z2816,Z2816⟩⟩,⟨⟨(R u45 Z633 45),Z3862,(R Z7783 u94 94),(R u45 Z633 45)⟩,⟨Z1584,Z4928,Z1584,Z1584⟩,⟨(R u43 Z2251 43),Z6020,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2960,(R Z7001 u94 94),Z2960,Z2960⟩⟩,⟨⟨Z996,(R (R Z4046 u8 8) u72 72),Z996,Z996⟩,⟨Z1779,Z5253,Z1779,Z1779⟩,⟨(R (R Z2460 u16 16) u64 64),Z6402,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3176,Z7254,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z7539,(R u65 Z130 65)⟩,⟨(R Z1279 u26 26),Z4712,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1988,(R (R Z5410 u84 84) u126 126),Z1988,Z1988⟩,⟨Z2666,Z6779,Z2666,Z2666⟩⟩,⟨⟨(R u90 Z488 90),Z3722,Z7673,(R u90 Z488 90)⟩,⟨Z1432,(R (R Z4859 u8 8) u72 72),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5762,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,Z6909,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3884,Z7813,(R u80 (R u78 Z712 78) 80)⟩,⟨Z1614,Z4996,Z1614,Z1614⟩,⟨(R u45 Z2306 45),Z6086,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3007 43),Z7032,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u87 Z1082 87),Z4208,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1840,Z5272,Z1840,Z1840⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 Z3244 128),Z7401,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,Z7428,(R u65 Z25 65)⟩,⟨(R u22 Z1112 22),Z4516,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1881,Z5306,Z1881,Z1881⟩,⟨(R u49 Z2531 49),Z6540,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3578,Z7576,(R u65 Z225 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4773 u8 8) u72 72),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2026,Z5671,Z2026,Z2026⟩,⟨(R u113 Z2726 113),Z6803,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3795,Z7741,(R u107 Z548 107)⟩,⟨Z1477,(R (R Z4879 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u43 Z2221 43),Z5806,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z2875 128),Z6961,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4007 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 Z1660 128),Z5030,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2327 109),Z6302,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3074 u64 64),(R Z7139 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R Z7459 u94 94),(R u1 Z43 1)⟩,⟨(R u87 Z1185 87),(R Z4584 u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1930 109),(R Z5367 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2579 49),(R Z6588 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3618,(R Z7603 u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨Z1388,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1388,Z1388⟩,⟨Z2060,Z5712,Z2060,Z2060⟩,⟨(R (R Z2785 u86 86) u126 126),Z6841,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u80 Z597 80),Z3835,(R Z7769 u94 94),(R u80 Z597 80)⟩,⟨(R u22 Z1521 22),(R (R Z4895 u8 8) u72 72),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2238 107),Z5978,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2916,Z6978,Z2916,Z2916⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4031 u8 8) u72 72),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1755,(R Z5199 u84 84),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6342,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 Z3108 45),Z7217,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R Z7522 u94 94),(R u1 Z91 1)⟩,⟨Z1201,(R Z4667 u126 126),Z1201,Z1201⟩,⟨Z1972,(R Z5389 u84 84),Z1972,Z1972⟩,⟨Z2646,Z6716,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z446 65),Z3680,(R Z7652 u94 94),(R u65 Z446 65)⟩,⟨Z1410,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1410,Z1410⟩,⟨Z2092,(R Z5745 u126 126),Z2092,Z2092⟩,⟨Z2821,Z6871,Z2821,Z2821⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3868,(R Z7788 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1593 u23 23),(R Z4935 u126 126),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u107 Z2271 107),Z6046,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2971 u26 26),(R Z7005 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z1000,Z4076,Z1000,Z1000⟩,⟨Z1784,Z5258,Z1784,Z1784⟩,⟨(R u49 Z2491 49),Z6412,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3182 u64 64),(R Z7259 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3506,Z7549,Z161⟩,⟨(R u90 Z1286 90),(R (R Z4734 u8 8) u72 72),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1992,(R Z5414 u84 84),Z1992,Z1992⟩,⟨(R Z2676 u84 84),Z6783,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3737,Z7679,(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1436 u26 26),(R (R Z4863 u8 8) u72 72),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨Z2177,(R Z5766 u126 126),Z2177,Z2177⟩,⟨Z2847,Z6934,Z2847,Z2847⟩⟩,⟨⟨Z738,(R (R Z3973 u8 8) u72 72),Z7823,Z738⟩,⟨(R u87 Z1618 87),Z5003,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2310 45),Z6118,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3018 43),Z7069,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u22 Z1096 22),Z4236,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1849,Z5276,Z1849,Z1849⟩,⟨(R u113 Z2514 113),(R Z6458 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3296 128),Z7406,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37073 ok37073)
