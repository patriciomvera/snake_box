import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s23417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379508356586416799760) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 1071972719321268238) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 90170691289124) (lf 130305886871749) (lf 130305886871749)) (lf 2007273)) (node (node (lf 79791760605869320014209028) (lf 92363272028188) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1053944578930204834) (lf 116011630624816) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1728659) (lf 1044925280483213348) (lf 1728659) (lf 1728659)) (lf 3260709)) (node (node (lf 87420906365063) (lf 954849990743326750) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228276263) (lf 936836692550746120) (lf 4228276263) (lf 4228276263)) (node (lf 1585320401457348688) (lf 855781789896474674) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490145)) (node (node (lf 10671546515) (lf 98964368523316) (lf 10671546515) (lf 10671546515)) (node (lf 112713432342661) (lf 1098955282677432332) (lf 112713432342661) (lf 112713432342661)) (lf 1049465172316979368) (lf 13087637600))) (node (node (node (lf 1204363) (lf 954846689523630104) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 14161281072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854107422429315212) (lf 10737877040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056431)) (node (node (lf 110512261243017) (lf 837768490630152220) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877763674252) (lf 116011227922488) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038938879508502) (lf 846774597621006374) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3162419)) (node (node (lf 44533509398543) (lf 918826688061112360) (lf 44533509398543) (lf 44533509398543)) (node (lf 105016045559987) (lf 936823494652854280) (lf 105016045559987) (lf 105016045559987)) (node (lf 1925351) (lf 130854501072952) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 1269787) (lf 109959484866624) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 1044938477173276686) (lf 15503843527) (lf 15503843527)) (lf 1941613) (lf 102261024309283))) (node (node (node (lf 9463472261) (lf 10201071640) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 950367284521107492) (lf 57727649128487) (lf 57727649128487)) (node (lf 1071971074416656526) (lf 130852622024760) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3293449)) (node (node (lf 11476885643) (lf 112158508154908) (lf 11476885643) (lf 11476885643)) (node (lf 837768498751226002) (lf 1062965523287736382) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1007643) (lf 1062952877561839658) (lf 1007643) (lf 1007643)) (lf 3506497)) (node (node (lf 114908697043081) (lf 12080119860) (lf 114908697043081) (lf 114908697043081)) (node (lf 9224227824150619963546) (lf 7231979435594699227144) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 1062953978281427006) (lf 7852564517) (lf 7852564517)) (lf 107212047908880)) (node (node (lf 1302559) (lf 112158508318796) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 103365099159572) (lf 110514274869385) (lf 110514274869385)) (lf 131407344877774) (lf 6641512492847125954576))) (node (node (node (lf 11208351879) (lf 954846689523925016) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 1071972720931880998) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223433) (lf 1099008062188847212) (lf 6510223433) (lf 6510223433)) (lf 3408153)) (node (node (lf 95117487743109) (lf 112160789856286) (lf 95117487743109) (lf 95117487743109)) (node (lf 11363716797751741530132) (lf 846753704886501384) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389402717) (lf 114361826410544) (lf 8389402717) (lf 8389402717)) (lf 3408207)) (node (node (lf 29139004497941) (lf 1015872) (lf 29139004497941) (lf 29139004497941)) (node (lf 175926223028280) (lf 76969572204556) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040927463) (lf 8560226103384309628990) (lf 16040927463) (lf 16040927463)) (lf 878294296917508126)) (node (node (lf 855771900802154638) (lf 1098994316682887176) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15772262603) (lf 1098976173398310932) (lf 15772262603) (lf 15772262603)) (lf 7852679219) (lf 7600770206279531741200)))) (node (node (node (node (lf 155655) (lf 79171280175120) (lf 155655) (lf 155655)) (node (lf 88255274414891845003001860) (lf 116009885581332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724033677) (lf 855774099891798052) (lf 114912724033677) (lf 114912724033677)) (lf 8389615675)) (node (node (lf 92919001325703) (lf 92367298560028) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460059301) (lf 130856044576816) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762089264516544363790356) (lf 1062952877159186468) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3211559)) (node (node (lf 113810124955783) (lf 112161460944936) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639449) (lf 7674584199774221926408) (lf 3825639449) (lf 3825639449)) (node (lf 942181) (lf 855787295239290930) (lf 942181) (lf 942181)) (lf 3342691)) (node (node (lf 31337759285257) (lf 900822184887844922) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111747289221) (lf 1062952875548573708) (lf 117111747289221) (lf 117111747289221)) (lf 7449960491) (lf 548928))) (node (node (node (lf 7158066364012550996100) (lf 6862900447727854010392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92370185240710) (lf 116011631378500) (lf 92370185240710) (lf 92370185240710)) (node (lf 100949364644900102929465414) (lf 127554087092272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16779165886)) (node (node (lf 7379454317793767399558) (lf 102262903357468) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4362477609) (lf 127557509644344) (lf 4362477609) (lf 4362477609)) (node (lf 14094483606) (lf 1044926379994841126) (lf 14094483606) (lf 14094483606)) (lf 3424565)) (node (node (lf 44533509398537) (lf 92367298756648) (lf 44533509398537) (lf 44533509398537)) (node (lf 103916399648939) (lf 9002812823478508863496) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 1062953972912341048) (lf 1990891) (lf 1990891)) (lf 3375485)) (node (node (lf 2080595987) (lf 112158508154944) (lf 2080595987) (lf 2080595987)) (node (lf 40136939708425) (lf 8781695092272004923406) (lf 40136939708425) (lf 40136939708425)) (lf 130307900154029) (lf 116561319460928))) (node (node (node (lf 13221601413) (lf 10201333784) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061861) (lf 1071972720797663268) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465229) (lf 114361827065936) (lf 5436465229) (lf 5436465229)) (lf 3244301)) (node (node (lf 15944059559947) (lf 116556554731548) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376418857106) (lf 1071972722945146948) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2056413) (lf 1062947375842476080) (lf 2056413) (lf 2056413)) (lf 3195205)) (node (node (lf 936828446616682632) (lf 12080382004) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12685099188) (lf 7674728314962298044424) (lf 12685099188) (lf 12685099188)) (node (lf 15638241477) (lf 1062957276816310340) (lf 15638241477) (lf 15638241477)) (lf 107212585041944)) (node (node (lf 10551960982613777367054) (lf 116007603699720) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035269) (lf 93462246801428) (lf 128107132035269) (lf 128107132035269)) (lf 7449944145) (lf 9663905808))) (node (node (node (lf 7305658333200028598407) (lf 954846692208443416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044928033423917192) (lf 116009885696042) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858317001) (lf 7674593222366639472676) (lf 114912858317001) (lf 114912858317001)) (lf 3440925)) (node (node (lf 774698310208405636) (lf 10604216350) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460773) (lf 639585917098639368) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241820701) (lf 134153036005424) (lf 6241820701) (lf 6241820701)) (lf 3391829)) (node (node (lf 46732801187861) (lf 116561923440716) (lf 46732801187861) (lf 46732801187861)) (node (lf 565315) (lf 103364831576076) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 8781713142954398154832) (lf 16040911015) (lf 16040911015)) (lf 107212987432990)) (node (node (lf 10805821592) (lf 116011094343692) (lf 10805821592) (lf 10805821592)) (node (lf 1679437) (lf 114354578456596) (lf 1679437) (lf 1679437)) (lf 1126034063570387122) (lf 6641584550441164013584)))) (node (node (node (node (lf 1138821) (lf 927820694518611984) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 14161510420) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306960629957) (lf 1098968479770247204) (lf 130306960629957) (lf 130306960629957)) (lf 2056379)) (node (node (lf 92918464454789) (lf 12482723868) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125901) (lf 950363986925699122) (lf 130303739125901) (lf 130303739125901)) (node (lf 120960574963908) (lf 9002947946860493013028) (lf 120960574963908) (lf 120960574963908)) (lf 3195179)) (node (node (lf 927828394321764486) (lf 6862999535715749363752) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737953542169) (lf 846767998537875464) (lf 35737953542169) (lf 35737953542169)) (node (lf 942187) (lf 8707908135768241799218) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 10330573028832560988168) (lf 900822186498523194) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8412634141899923931268) (lf 936836692953399310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726091) (lf 13826023502))) (node (node (node (lf 2483101701) (lf 756688304577249304) (lf 2483101701) (lf 2483101701)) (node (lf 126455045701766) (lf 130856044986478) (lf 126455045701766) (lf 126455045701766)) (node (lf 131405666967755) (lf 97867272749106) (lf 131405666967755) (lf 131405666967755)) (lf 3252619)) (node (node (lf 2885787659) (lf 6442975260) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 104466221785150) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 1062952877293404198) (lf 6510288969) (lf 6510288969)) (lf 3359035)) (node (node (lf 10035389090457605734408) (lf 1409088) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015911276699) (lf 1044909887320424456) (lf 105015911276699) (lf 105015911276699)) (node (lf 8929278100447367282850) (lf 1098992666072973368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473789)) (node (node (lf 10671579275) (lf 116556554731584) (lf 10671579275) (lf 10671579275)) (node (lf 57729259970569) (lf 10737877012) (lf 57729259970569) (lf 57729259970569)) (lf 1067481769849749676) (lf 10939760704))) (node (node (node (lf 1006706695) (lf 7822230218754297856024) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 950357389050527782) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510223439) (lf 936853186835775550) (lf 6510223439) (lf 6510223439)) (lf 3293455)) (node (node (lf 9887580933094851559428) (lf 7527028273677414498334) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 1071984268823871592) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728667) (lf 104457765847088) (lf 1728667) (lf 1728667)) (lf 3342661)) (node (node (lf 3422724115) (lf 116560715481146) (lf 3422724115) (lf 3422724115)) (node (lf 4362592315) (lf 9002947931467330224136) (lf 4362592315) (lf 4362592315)) (node (lf 15906676901) (lf 1071971073140834384) (lf 15906676901) (lf 15906676901)) (lf 10939269148)) (node (node (lf 88521357582479) (lf 116007603929096) (lf 88521357582479) (lf 88521357582479)) (node (lf 1044949476249747652) (lf 12616859668) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7315726385) (lf 79171279880208))) (node (node (node (lf 22541666230281) (lf 810734797835190300) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 950373881993625642) (lf 1400875) (lf 1400875)) (node (lf 114912791199944) (lf 936838887815643172) (lf 114912791199944) (lf 114912791199944)) (lf 3359007)) (node (node (lf 918828891648401540) (lf 900806791725056030) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134152566751396) (lf 87970057191432) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832804045) (lf 1044942872669356080) (lf 14832804045) (lf 14832804045)) (lf 3359067)) (node (node (lf 1677910035) (lf 14228095060) (lf 1677910035) (lf 1677910035)) (node (lf 1663171) (lf 846767998806310924) (lf 1663171) (lf 1663171)) (lf 7047258185) (lf 954870333990141982)) (node (node (lf 303139) (lf 950350790370050062) (lf 303139) (lf 303139)) (node (lf 44535388872717) (lf 130854501072916) (lf 44535388872717) (lf 44535388872717)) (lf 13724904574675183108148) (lf 98965710602256)))) (node (node (node (node (lf 1138823) (lf 810731499300290584) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 130856044576788) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898132676) (lf 1062940782262845478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1711436586065756268)) (node (node (lf 110512261111941) (lf 13825064988) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884109) (lf 1062965522482430002) (lf 130304812884109) (lf 130304812884109)) (node (lf 729159) (lf 855775192826642470) (lf 729159) (lf 729159)) (lf 3326251)) (node (node (lf 26939175854093) (lf 7527109343968265453608) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638576115755) (lf 74770549178376) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892581) (lf 104466221613112) (lf 1892581) (lf 1892581)) (lf 3506545)) (node (node (lf 10738671766) (lf 918844280247222336) (lf 10738671766) (lf 10738671766)) (node (lf 5302198343) (lf 936826793187737614) (lf 5302198343) (lf 5302198343)) (lf 16040943787) (lf 107214464090164))) (node (node (node (lf 4630618117) (lf 918828892184739864) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 950357388916310052) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 107762877497400) (lf 131405532717199) (lf 131405532717199)) (lf 3514795)) (node (node (lf 11476770955) (lf 954873077803057180) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 127557510332520) (lf 102816485367955) (lf 102816485367955)) (node (lf 1007709) (lf 9002812842170206535722) (lf 1007709) (lf 1007709)) (lf 3375425)) (node (node (lf 88520417992841) (lf 1409148) (lf 88520417992841) (lf 88520417992841)) (node (lf 138001260109995) (lf 936852085713534984) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 1099008059235991608) (lf 7852630117) (lf 7852630117)) (lf 878285499884830736)) (node (node (lf 1279038238836817932) (lf 927851480844189768) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754527527676485877768) (lf 129753110380564) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1957999) (lf 684626310076760080))) (node (node (node (lf 10134560903) (lf 7822257240352062128152) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 950367284655325222) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436448841) (lf 1062977066146562152) (lf 5436448841) (lf 5436448841)) (lf 3178773)) (node (node (lf 9887797112474236461060) (lf 98966650126366) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339638464533) (lf 1099009165123027054) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126020867216195738) (lf 130849266139184) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3391821)) (node (node (lf 15944596496403) (lf 13690830912) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819325087) (lf 846754804666581004) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 1099009163579523182) (lf 1892455) (lf 1892455)) (lf 10939531292)) (node (node (lf 105014031999119) (lf 950367282642059272) (lf 105014031999119) (lf 105014031999119)) (node (lf 1044949476249731208) (lf 134148203610132) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1657385143260479536) (lf 6862900443329807499280))) (node (node (node (lf 79790579942186610048679940) (lf 86867861291036) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380117200906) (lf 1098994318964588586) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 696403) (lf 846774597486788644) (lf 696403) (lf 696403)) (lf 3522847)) (node (node (lf 9961376916589078724614) (lf 86867861569566) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7986421811) (lf 1098953083653881864) (lf 7986421811) (lf 7986421811)) (node (lf 778271) (lf 1062977062656868400) (lf 778271) (lf 778271)) (lf 3375457)) (node (node (lf 253975) (lf 900818886352961588) (lf 253975) (lf 253975)) (node (lf 97926681115941660810297348) (lf 1062926485121531916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257833) (lf 92363272028195)) (node (node (lf 1351843) (lf 116011094360078) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947084) (lf 1062977062656868372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443547861) (lf 116557896908816))))) (node (node (node (node (node (lf 90117) (lf 900799095143661584) (lf 90117) (lf 90117)) (node (lf 10773132748219717271556) (lf 14161281044) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130305886871693) (lf 801730904363253796) (lf 130305886871693) (lf 130305886871693)) (lf 1999080)) (node (node (lf 84122371432583) (lf 900812289282998300) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053936882281627786) (lf 116012436029488) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1744981) (lf 1098968476816965668) (lf 1744981) (lf 1744981)) (lf 3309861)) (node (node (lf 113809185431687) (lf 11544100904) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437512784544570687510) (lf 6125057697579801018376) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1585320401457315920) (lf 882803388063350834) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3514795)) (node (node (lf 10671546503) (lf 918833286473154612) (lf 10671546503) (lf 10671546503)) (node (lf 125908377215173) (lf 882808890453426188) (lf 125908377215173) (lf 125908377215173)) (lf 1925227) (lf 13087752250))) (node (node (node (lf 1335435) (lf 83569326391320) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 116010423418930) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898083468) (lf 12617777200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056383)) (node (node (lf 7379382255801213173892) (lf 98960341893148) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 116011630624824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728711) (lf 9002812839971183280166) (lf 1728711) (lf 1728711)) (lf 3227955)) (node (node (lf 26939175837705) (lf 927833887450071080) (lf 26939175837705) (lf 26939175837705)) (node (lf 105016045559979) (lf 1044909887320358920) (lf 105016045559979) (lf 105016045559979)) (node (lf 1990887) (lf 134153036005432) (lf 1990887) (lf 1990887)) (lf 3449251)) (node (node (lf 2080612379) (lf 927853678659469376) (lf 2080612379) (lf 2080612379)) (node (lf 13893165191) (lf 1062952875682791438) (lf 13893165191) (lf 13893165191)) (lf 8389501029) (lf 102261024383034))) (node (node (node (lf 11074084997) (lf 112160387203096) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 950373881590972452) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071970524325265550) (lf 134151156957240) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3326217)) (node (node (lf 13624500363) (lf 954876376337989660) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376486105250) (lf 1071972722542493758) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 104576584825608356753915930) (lf 97860293378096) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522881)) (node (node (lf 114909770817677) (lf 109963242962996) (lf 114909770817677) (lf 114909770817677)) (node (lf 9224218816401005428890) (lf 7674701293364533772296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6778560549) (lf 1071961177536184382) (lf 6778560549) (lf 6778560549)) (lf 107212048171024)) (node (node (lf 10551960965571011592206) (lf 954876379022393422) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035271) (lf 936838887815544852) (lf 128107132035271) (lf 128107132035271)) (lf 7449976937) (lf 7526956208386795044880))) (node (node (node (lf 13355835527) (lf 83569326686232) (lf 13355835527) (lf 13355835527)) (node (lf 128104447385737) (lf 1098994318696153126) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750363153) (lf 747687701318516772) (lf 53331750363153) (lf 53331750363153)) (lf 3424537)) (node (node (lf 112709673787525) (lf 113260301500446) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915996995749) (lf 7674476113383164837896) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510321693) (lf 127555966140464) (lf 6510321693) (lf 6510321693)) (lf 3457359)) (node (node (lf 46731190542357) (lf 112163608428616) (lf 46731190542357) (lf 46731190542357)) (node (lf 175926223028272) (lf 1098955282677137420) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257863) (lf 8707800059272789360708) (lf 15638257863) (lf 15638257863)) (lf 10940039198)) (node (node (lf 855771350710796430) (lf 116009215295500) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13758980235) (lf 12616925204) (lf 13758980235) (lf 13758980235)) (lf 16846332147) (lf 711647912404434960)))) (node (node (node (node (lf 548883) (lf 79173159223312) (lf 548883) (lf 548883)) (node (lf 10773348927598900822020) (lf 14160363540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960662733) (lf 936838893184614436) (lf 130306960662733) (lf 130306960662733)) (lf 8255332411)) (node (node (lf 110511187370119) (lf 1409052) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 134154579509296) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 1071960076413943844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227943)) (node (node (lf 711647915559436422) (lf 116559507521576) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362543145) (lf 8560027915313891016712) (lf 4362543145) (lf 4362543145)) (node (lf 827459) (lf 936852088532107314) (lf 827459) (lf 827459)) (lf 3342697)) (node (node (lf 10330428896601853558792) (lf 918836583665762362) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125908377182341) (lf 1071960074803331084) (lf 125908377182341) (lf 125908377182341)) (lf 7181262891) (lf 1597504))) (node (node (node (lf 1089541) (lf 711652308303462424) (lf 1089541) (lf 1089541)) (node (lf 126455112851618) (lf 116012436684880) (lf 126455112851618) (lf 126455112851618)) (node (lf 100948774286038799349235726) (lf 129753110380592) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3162371)) (node (node (lf 7379454317793767399556) (lf 112155286831132) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288670225) (lf 129756532932664) (lf 3288670225) (lf 3288670225)) (node (lf 6510288981) (lf 1062940778772758566) (lf 6510288981) (lf 6510288981)) (lf 3359031)) (node (node (lf 10035389073414974177288) (lf 7822338313941447966760) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916399648923) (lf 103363220275208) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 1098986069003108408) (lf 1925315) (lf 1925315)) (lf 3391869)) (node (node (lf 2080595979) (lf 113256140750912) (lf 2080595979) (lf 2080595979)) (node (lf 57729796874309) (lf 90170691190804) (lf 57729796874309) (lf 57729796874309)) (lf 130307497500845) (lf 10939531328))) (node (node (node (lf 13221798021) (lf 10201563160) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 1098994318561935396) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523155985) (lf 127555966599272) (lf 44535523155985) (lf 44535523155985)) (lf 3293453)) (node (node (lf 42333143932939) (lf 8322285596) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 1062965524495695952) (lf 1482805) (lf 1482805)) (node (lf 1810587) (lf 1071954575231434800) (lf 1810587) (lf 1810587)) (lf 3227973)) (node (node (lf 936836693155233932) (lf 12080611380) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12685099180) (lf 8560226073697495678984) (lf 12685099180) (lf 12685099180)) (node (lf 15638241445) (lf 1071964476071067716) (lf 15638241445) (lf 15638241445)) (lf 107212987154460)) (node (node (lf 88521357615255) (lf 116009215262728) (lf 88521357615255) (lf 88521357615255)) (node (lf 114912455598217) (lf 1098971775351734292) (lf 114912455598217) (lf 114912455598217)) (lf 7449944113) (lf 79169132396560))) (node (node (node (lf 1122313) (lf 83571205996568) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 116011094589482) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858316945) (lf 8560036937906308562980) (lf 114912858316945) (lf 114912858316945)) (lf 3473693)) (node (node (lf 918813498284261508) (lf 6862999530218191224862) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103366241173668) (lf 846754804398145544) (lf 103366241173668) (lf 103366241173668)) (node (lf 8389369933) (lf 936853181466918960) (lf 8389369933) (lf 8389369933)) (lf 3424597)) (node (node (lf 83418980840614172431630340) (lf 13690994764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 614467) (lf 855771899526365196) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 8781713156148537688168) (lf 15503777959) (lf 15503777959)) (lf 900809546275553310)) (node (node (lf 10805821584) (lf 116008006352910) (lf 10805821584) (lf 10805821584)) (node (lf 59928820162635) (lf 129749620293652) (lf 59928820162635) (lf 59928820162635)) (lf 2007157) (lf 756683906530738192)))) (node (node (node (node (lf 1204357) (lf 927820696397660176) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 116011630624788) (lf 99517145063557) (lf 99517145063557)) (node (lf 121509793800333) (lf 91270202916902) (lf 121509793800333) (lf 121509793800333)) (lf 16846315707)) (node (node (lf 110510650499205) (lf 524316) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460010125) (lf 950367285460631602) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184283858) (lf 846770199574429734) (lf 134155184283858) (lf 134155184283858)) (lf 3244331)) (node (node (lf 927828394254614662) (lf 810740296198815784) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737953443865) (lf 7674593206973476683784) (lf 35737953443865) (lf 35737953443865)) (node (lf 876611) (lf 8781695112063214223410) (lf 876611) (lf 876611)) (lf 3375473)) (node (node (lf 10330573028832560971784) (lf 918836585008037946) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670170696942895236) (lf 1071944681774759950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726059) (lf 14228676692))) (node (node (node (lf 4630585349) (lf 7527028270378879615000) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 134154579869812) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 103366039699506) (lf 131405666967751) (lf 131405666967751)) (lf 3285391)) (node (node (lf 2885804043) (lf 8322023452) (lf 2885804043) (lf 2885804043)) (node (lf 3959857203) (lf 116011228954686) (lf 3959857203) (lf 3959857203)) (node (lf 6510288921) (lf 7674701309857208188966) (lf 6510288921) (lf 6510288921)) (lf 3391803)) (node (node (lf 79724190736521) (lf 13691617356) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015911211163) (lf 1062924286098341896) (lf 105015911211163) (lf 105015911211163)) (node (lf 7852597349) (lf 1062977062656868408) (lf 7852597349) (lf 7852597349)) (lf 3506557)) (node (node (lf 12550660251) (lf 8322285632) (lf 12550660251) (lf 12550660251)) (node (lf 57729796874249) (lf 12617777172) (lf 57729796874249) (lf 57729796874249)) (lf 130307833036972) (lf 8322048064))) (node (node (node (lf 2617319431) (lf 810731502253277208) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 116009617260582) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412305) (lf 1062953976402378814) (lf 53331750412305) (lf 53331750412305)) (lf 3375377)) (node (node (lf 9887797105876965343236) (lf 756691605259616286) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 1099005866588143720) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056395) (lf 114354578456624) (lf 2056395) (lf 2056395)) (lf 3424585)) (node (node (lf 12013723795) (lf 12483035194) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244511) (lf 720654015100207116) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443547845) (lf 1062977068025610344) (lf 16443547845) (lf 16443547845)) (lf 13086752796)) (node (node (lf 105014166282391) (lf 950357387037261832) (lf 105014166282391) (lf 105014166282391)) (node (lf 936859236700815496) (lf 127550328537108) (lf 936859236700815496) (lf 936859236700815496)) (lf 7315529777) (lf 79173158928400))) (node (node (node (lf 40133852274697) (lf 86865713807388) (lf 40133852274697) (lf 40133852274697)) (node (lf 1342104577679573002) (lf 1044951123436044330) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 114912791199888) (lf 1044925280483147812) (lf 114912791199888) (lf 114912791199888)) (lf 3408159)) (node (node (lf 1171471) (lf 918821190502973470) (lf 1171471) (lf 1171471)) (node (lf 134153036538020) (lf 801715503818244104) (lf 134153036538020) (lf 134153036538020)) (node (lf 14832795852) (lf 1044949469739221040) (lf 14832795852) (lf 14832795852)) (lf 3391835)) (node (node (lf 2080579607) (lf 1015904) (lf 2080579607) (lf 2080579607)) (node (lf 1613893) (lf 103363488645132) (lf 1613893) (lf 1613893)) (lf 7047028777) (lf 107212987695134)) (node (node (lf 319523) (lf 950352989393338382) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 134153036005396) (lf 59928820162573) (lf 59928820162573)) (lf 16443662549) (lf 102264245534736)))) (node (node (node (node (lf 1204359) (lf 83567178907672) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 134154579509268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8117504253868195217548) (lf 1071947981517602854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1711436586065756252)) (node (node (lf 92919001391241) (lf 14227767324) (lf 92919001391241) (lf 92919001391241)) (node (lf 846771849111306380) (lf 1071972721737187378) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 974937) (lf 936839987327270950) (lf 974937) (lf 974937)) (lf 3178801)) (node (node (lf 44531361898509) (lf 7822257249148155150376) (lf 44531361898509) (lf 44531361898509)) (node (lf 11585104751532957909018) (lf 103363220209672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 114361826410552) (lf 1925349) (lf 1925349)) (lf 3178869)) (node (node (lf 10268885128) (lf 927851479636181056) (lf 10268885128) (lf 10268885128)) (node (lf 13893181639) (lf 855761998687174670) (lf 13893181639) (lf 13893181639)) (lf 16846250155) (lf 107214464319540))) (node (node (node (lf 2483200005) (lf 954857689203769368) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 116009483042852) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532684431) (lf 114359947362360) (lf 131405532684431) (lf 131405532684431)) (lf 3178761)) (node (node (lf 10403045515) (lf 109957605818396) (lf 10403045515) (lf 10403045515)) (node (lf 133603213615283) (lf 129756533588076) (lf 133603213615283) (lf 133603213615283)) (node (lf 761883) (lf 1098971775351849002) (lf 761883) (lf 761883)) (lf 3408193)) (node (node (lf 114908697059465) (lf 954875282731991116) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010609527555859234970) (lf 1044938476770623496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 882809993186279486) (lf 7315693637) (lf 7315693637)) (lf 734173610343907344)) (node (node (lf 1279072873654468628) (lf 954873080487510088) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754527527676485861384) (lf 134151156957204) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449927759) (lf 5829855753602429288464))) (node (node (node (lf 11208302727) (lf 837753100017549336) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 950373881725190182) (lf 57728185999369) (lf 57728185999369)) (node (lf 6510223437) (lf 1071984265401319528) (lf 6510223437) (lf 6510223437)) (lf 3227925)) (node (node (lf 95117487743115) (lf 102265185058846) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864357) (lf 5239505895649074839560) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 134148203675696) (lf 1810525) (lf 1810525)) (lf 3457357)) (node (node (lf 46730922074131) (lf 13825065024) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819316894) (lf 7674485122781442850828) (lf 12819316894) (lf 12819316894)) (node (lf 7449944167) (lf 7674728344649111994430) (lf 7449944167) (lf 7449944167)) (lf 13087014940)) (node (node (lf 720663361889681550) (lf 950373879711924232) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5302231115) (lf 97860293378068) (lf 5302231115) (lf 5302231115)) (lf 1657385143260282928) (lf 711647910256951312))) (node (node (node (lf 79791760605864921497911300) (lf 86869740339228) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 116010422517808) (lf 102815948431499) (lf 102815948431499)) (node (lf 1745107) (lf 9002812838871671652388) (lf 1745107) (lf 1745107)) (lf 3178789)) (node (node (lf 9961593089371192508422) (lf 86869740617758) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4228325415) (lf 87970057420808) (lf 4228325415) (lf 4228325415)) (node (lf 12986944728738600517712) (lf 1071984262045827120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408225)) (node (node (lf 10268893331) (lf 918833285130879028) (lf 10268893331) (lf 10268893331)) (node (lf 97926681115943859833552900) (lf 801717703244398604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638241481) (lf 92363473551400)) (node (node (lf 1368227) (lf 950363984509779982) (lf 1368227) (lf 1368227)) (node (lf 114912724082885) (lf 1071984262045827092) (lf 114912724082885) (lf 114912724082885)) (lf 16443547829) (lf 9664462864))))) (node (node (node (node (node (lf 155653) (lf 918813493921579024) (lf 155653) (lf 155653)) (node (lf 10773348927599102173218) (lf 116009482878996) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 121510062301381) (lf 90170691354660) (lf 121510062301381) (lf 121510062301381)) (lf 2056315)) (node (node (lf 92918464454791) (lf 954855485616750620) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913990596238000266) (lf 127557509644336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135043605) (lf 936852087592583204) (lf 64327135043605) (lf 64327135043605)) (lf 3326245)) (node (node (lf 113810124972175) (lf 954857690277511208) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362543157) (lf 738665108900970504) (lf 4362543157) (lf 4362543157)) (node (lf 843877) (lf 1062947375842525234) (lf 843877) (lf 843877)) (lf 3539297)) (node (node (lf 711652314142883974) (lf 954862085371232308) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 117111478853765) (lf 936852085981970444) (lf 117111478853765) (lf 117111478853765)) (lf 7315742763) (lf 524323))) (node (node (node (lf 1597579) (lf 86871619387416) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 14161281080) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 104464342564912) (lf 1695823) (lf 1695823)) (lf 1958079)) (node (node (lf 7379454313395251101828) (lf 98962489376796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877763625100) (lf 114354779979832) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728663) (lf 103365233541158) (lf 1728663) (lf 1728663)) (lf 3277107)) (node (node (lf 44531361882121) (lf 954855485616947240) (lf 44531361882121) (lf 44531361882121)) (node (lf 105016045559963) (lf 801715504221143048) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892547) (lf 936853181466918968) (lf 1892547) (lf 1892547)) (lf 3187075)) (node (node (lf 1946378251) (lf 954875276826345536) (lf 1946378251) (lf 1946378251)) (node (lf 8486430125394151096454) (lf 1098981672701820942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389501005) (lf 109964249595968))) (node (node (node (lf 13221568645) (lf 113259898847256) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 1044951123033391140) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712209) (lf 104466222415934) (lf 1712209) (lf 1712209)) (lf 3178765)) (node (node (lf 7453250302387237781643) (lf 113256140750876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089970077883973778) (lf 1044951125180874820) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1810643) (lf 103366038798384) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 114909770817673) (lf 112162266251316) (lf 114909770817673) (lf 114909770817673)) (node (lf 9224227823600260169882) (lf 8560145008904202862600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 1098982775300456510) (lf 15906709733) (lf 15906709733)) (lf 13087473688)) (node (node (lf 10551960982613777399830) (lf 113258019946574) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455614601) (lf 1098968476816801812) (lf 114912455614601) (lf 114912455614601)) (lf 7449976913) (lf 711647907975233552))) (node (node (node (lf 11208417415) (lf 83571205734424) (lf 11208417415) (lf 11208417415)) (node (lf 92919873962120) (lf 116009885630506) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436416017) (lf 747687701855387684) (lf 5436416017) (lf 5436416017)) (lf 3375389)) (node (node (lf 112711552868493) (lf 116558836432926) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859460787) (lf 720654014831771656) (lf 134702859460787) (lf 134702859460787)) (node (lf 6241820749) (lf 129754989428784) (lf 6241820749) (lf 6241820749)) (lf 3490127)) (node (node (lf 46732801155093) (lf 13422559304) (lf 46732801155093) (lf 46732801155093)) (node (lf 1441187619047669808) (lf 87970325856268) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257831) (lf 8707908152260916215888) (lf 15638257831) (lf 15638257831)) (lf 13087522846)) (node (node (lf 88521357598865) (lf 950352989259120652) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893197963) (lf 104457765847060) (lf 13893197963) (lf 13893197963)) (lf 16443662515) (lf 711647914283483152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7600977371862391160848) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 116010422517780) (lf 99517413531813) (lf 99517413531813)) (node (lf 121510062301325) (lf 1044925284241702948) (lf 121510062301325) (lf 121510062301325)) (lf 2056435)) (node (node (lf 110512261111943) (lf 116559775957020) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125925) (lf 116010422566962) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206597) (lf 1098981674178215972) (lf 134705007206597) (lf 134705007206597)) (lf 3309863)) (node (node (lf 927820697673220230) (lf 11275075624) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362543129) (lf 747672308155727880) (lf 4362543129) (lf 4362543129)) (node (lf 876647) (lf 9002893911361545863218) (lf 876647) (lf 876647)) (lf 3244397)) (node (node (lf 10330573011789929414664) (lf 954865381221597242) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172896167502018) (lf 103363622633486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040960235) (lf 13423370312))) (node (node (node (lf 872488965) (lf 7526983234382605828120) (lf 872488965) (lf 872488965)) (node (lf 1035920284480454790) (lf 127557510103144) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465358) (lf 130852622024752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3187075)) (node (node (lf 1138699) (lf 113254932676636) (lf 1138699) (lf 1138699)) (node (lf 4362477585) (lf 130856044576824) (lf 4362477585) (lf 4362477585)) (node (lf 5973385289) (lf 936852087726800934) (lf 5973385289) (lf 5973385289)) (lf 3211577)) (node (node (lf 10035389090457605750796) (lf 954855488301465640) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 138001394393267) (lf 855758700152291336) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 1044949469739221048) (lf 1925283) (lf 1925283)) (lf 3416479)) (node (node (lf 3959676955) (lf 113258019799104) (lf 3959676955) (lf 3959676955)) (node (lf 44535120437257) (lf 10737811476) (lf 44535120437257) (lf 44535120437257)) (lf 130307833233612) (lf 13087014976))) (node (node (node (lf 882795696314450053) (lf 6862999526919656341528) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 57727649128485) (lf 950352991003951142) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750412361) (lf 129754989854828) (lf 53331750412361) (lf 53331750412361)) (lf 3326221)) (node (node (lf 15944059559941) (lf 92369580261406) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339638579237) (lf 1071972723750453328) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728715) (lf 1098976173398310960) (lf 1728715) (lf 1728715)) (lf 3260741)) (node (node (lf 936836693155217544) (lf 12482773050) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12685050028) (lf 8707800026287440527368) (lf 12685050028) (lf 12685050028)) (node (lf 16443613413) (lf 1044949475376562256) (lf 16443613413) (lf 16443613413)) (lf 1335324)) (node (node (lf 88521357615247) (lf 950349690455752712) (lf 88521357615247) (lf 88521357615247)) (node (lf 128106595131529) (lf 97859890708500) (lf 128106595131529) (lf 128106595131529)) (lf 7449747505) (lf 918813493921284112))) (node (node (node (lf 22541666164743) (lf 756691601501437980) (lf 22541666164743) (lf 22541666164743)) (node (lf 127554691580040) (lf 950363986388828202) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912858284177) (lf 90163711967268) (lf 114912858284177) (lf 114912858284177)) (lf 3490077)) (node (node (lf 918828891648401546) (lf 7822230222052832739358) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098981675319574692) (lf 7674485120582419595272) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241755165) (lf 1044939574134423600) (lf 6241755165) (lf 6241755165)) (lf 3359063)) (node (node (lf 83418980840616371454885892) (lf 13825212494) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1614019) (lf 936836692819181580) (lf 1614019) (lf 1614019)) (lf 1071984270166769830) (lf 900827138461597726)) (node (node (lf 88521290481808) (lf 116009215311886) (lf 88521290481808) (lf 88521290481808)) (node (lf 59928551710733) (lf 134148203675668) (lf 59928551710733) (lf 59928551710733)) (lf 68727329169461) (lf 756683908678221840)))) (node (node (node (node (lf 1335429) (lf 711652306021744664) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 127557509644308) (lf 125906229469349) (lf 125906229469349)) (node (lf 130305886822541) (lf 103365234393126) (lf 130305886822541) (lf 130305886822541)) (lf 16846250171)) (node (node (lf 92919001325701) (lf 13422362652) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812884133) (lf 950373882530496562) (lf 130304812884133) (lf 130304812884133)) (node (lf 134154714497220) (lf 91263223595046) (lf 134154714497220) (lf 134154714497220)) (lf 3260715)) (node (node (lf 1187857) (lf 810740298346299432) (lf 1187857) (lf 1187857)) (node (lf 11511056563710483300376) (lf 8560036922513145774088) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 942147) (lf 8781713126461723738162) (lf 942147) (lf 942147)) (lf 3457393)) (node (node (lf 88520954929289) (lf 954865383906115642) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670172895966150788) (lf 846770197963816974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846282987) (lf 1597536))) (node (node (node (lf 1409392645) (lf 7822176175558769311768) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 950350791846445092) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858267791) (lf 12617777208) (lf 114912858267791) (lf 114912858267791)) (lf 3293443)) (node (node (lf 5033517067) (lf 918844280247222300) (lf 5033517067) (lf 5033517067)) (node (lf 7718002739) (lf 116011631607876) (lf 7718002739) (lf 7718002739)) (node (lf 5973286937) (lf 8560226090190170095654) (lf 5973286937) (lf 5973286937)) (lf 3506491)) (node (node (lf 88520417992845) (lf 14228488276) (lf 88520417992845) (lf 88520417992845)) (node (lf 138001528610987) (lf 1098953083654176776) (lf 138001528610987) (lf 138001528610987)) (node (lf 7047258181) (lf 1071984262045827128) (lf 7047258181) (lf 7047258181)) (lf 3539325)) (node (node (lf 12550627475) (lf 7600977402648716738632) (lf 12550627475) (lf 12550627475)) (node (lf 99135164195684672269221896) (lf 104464342564884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1067481769849749676) (lf 13087244352))) (node (node (node (lf 2617368583) (lf 837753097870065688) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061833) (lf 116011094556710) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465169) (lf 1062963872007028816) (lf 5436465169) (lf 5436465169)) (lf 3457297)) (node (node (lf 9887797112474236461066) (lf 756691607138664478) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64324987412517) (lf 1071986467847127148) (lf 64324987412517) (lf 64324987412517)) (node (lf 1663131) (lf 127550328602672) (lf 1663131) (lf 1663131)) (lf 3293515)) (node (node (lf 12013756563) (lf 12483264570) (lf 12013756563) (lf 12013756563)) (node (lf 4362592287) (lf 6124958620587021942796) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 1071984267280367720) (lf 16443547813) (lf 16443547813)) (lf 116553869975580)) (node (node (lf 105014166282383) (lf 116007603994632) (lf 105014166282383) (lf 105014166282383)) (node (lf 1044945627757707400) (lf 129749620228116) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7047094321) (lf 86871082516496))) (node (node (node (lf 40134926016521) (lf 918821190502694940) (lf 40134926016521) (lf 40134926016521)) (node (lf 1342130966965346338) (lf 1062965521945559082) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 114912791167120) (lf 1062939679261065252) (lf 114912791167120) (lf 114912791167120)) (lf 3473695)) (node (node (lf 43432789811215) (lf 927828389891932190) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228325427) (lf 74770548949000) (lf 4228325427) (lf 4228325427)) (node (lf 794719) (lf 1062963868517138480) (lf 794719) (lf 794719)) (lf 3490139)) (node (node (lf 1677910023) (lf 7527109350565335220276) (lf 1677910023) (lf 1677910023)) (node (lf 46734412161093) (lf 882782497342357516) (lf 46734412161093) (lf 46734412161093)) (lf 13282128667113555558440) (lf 107212987924510)) (node (node (lf 352291) (lf 950357387439915022) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 1098986069003108372) (lf 59928551661581) (lf 59928551661581)) (lf 16443662517) (lf 9664200720)))) (node (node (node (node (lf 1335431) (lf 900803493189877784) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 116009618112550) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8707800064226900869260) (lf 93469226237994) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1711436586065690716)) (node (node (lf 110511187435657) (lf 786460) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 1098994319501459506) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 729111) (lf 1044926379994775590) (lf 729111) (lf 729111)) (lf 3211569)) (node (node (lf 26939175854089) (lf 837761896110571560) (lf 26939175854089) (lf 26939175854089)) (node (lf 11585104751532957843482) (lf 855758700152225800) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 127555966140472) (lf 1990885) (lf 1990885)) (lf 3228021)) (node (node (lf 87971199107208) (lf 954873077803057216) (lf 87971199107208) (lf 87971199107208)) (node (lf 15503794375) (lf 882808890587643918) (lf 15503794375) (lf 15503794375)) (lf 15772246187) (lf 102265520652346))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061863) (lf 116011094540324) (lf 31339370061863) (lf 31339370061863)) (node (lf 1071971074416656582) (lf 127554087092280) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3211529)) (node (node (lf 11476787339) (lf 927853678659469340) (lf 11476787339) (lf 11476787339)) (node (lf 133602810945683) (lf 130856045215854) (lf 133602810945683) (lf 133602810945683)) (node (lf 1007691) (lf 936852087995236394) (lf 1007691) (lf 1007691)) (lf 3440961)) (node (node (lf 114909770817679) (lf 112161729544268) (lf 114909770817679) (lf 114909770817679)) (node (lf 9224227824150620029098) (lf 1062952875280138248) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 936853188714823742) (lf 7315693605) (lf 7315693605)) (lf 878288798419763216)) (node (node (lf 1279072873654468620) (lf 109959485063240) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 114912455614661) (lf 801730896981164052) (lf 114912455614661) (lf 114912455614661)) (lf 16040943823) (lf 6198790635077291409424))) (node (node (node (lf 13355786375) (lf 900803493190172696) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 1044951123167608870) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750395921) (lf 1099005863165591656) (lf 53331750395921) (lf 53331750395921)) (lf 3277077)) (node (node (lf 112709673787531) (lf 10603724830) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864341) (lf 720652915320127496) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321749) (lf 104466221613104) (lf 6510321749) (lf 6510321749)) (lf 3490125)) (node (node (lf 29139004465171) (lf 14227767360) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356228145) (lf 8781289767206029213708) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047274535) (lf 8560172060188781084734) (lf 7047274535) (lf 7047274535)) (lf 13087244316)) (node (node (lf 855771900802187414) (lf 1044951121154342920) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 99740291179273090748661770) (lf 103366038798356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1657385142991847472) (lf 7379409277394614468624))) (node (node (node (lf 79791760605869319544422404) (lf 11274616860) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 14160429104) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728707) (lf 103365099323428) (lf 1728707) (lf 1728707)) (lf 3195173)) (node (node (lf 87420906365067) (lf 7527172388865490616350) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228325399) (lf 87970057486344) (lf 4228325399) (lf 4228325399)) (node (lf 12986944728738600517712) (lf 1071986461069115440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440993)) (node (node (lf 10671562903) (lf 954862082686713908) (lf 10671562903) (lf 10671562903)) (node (lf 117111747322053) (lf 9002812825677532119052) (lf 117111747322053) (lf 117111747322053)) (lf 15638241449) (lf 107213658521640)) (node (node (lf 1400995) (lf 1044951121556996110) (lf 1400995) (lf 1400995)) (node (lf 130306155323595) (lf 1071986461069115412) (lf 130306155323595) (lf 130306155323595)) (lf 16443416757) (lf 9664692240))))) (node (node (node (node (node (lf 90119) (lf 927820693310537744) (lf 90119) (lf 90119)) (node (lf 10773348921001831055364) (lf 116009617113108) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306155323589) (lf 103365100175396) (lf 130306155323589) (lf 130306155323589)) (lf 8389615731)) (node (node (lf 110510650499207) (lf 92365419511836) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944578863022218) (lf 129756532932656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102762974726248130400632900) (lf 1044938478649671716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3162407)) (node (node (lf 113810124955787) (lf 11274813480) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639465) (lf 846766899026231304) (lf 3825639465) (lf 3825639465)) (node (lf 876645) (lf 1098976173398360114) (lf 876645) (lf 876645)) (lf 3228003)) (node (node (lf 1253401) (lf 98964368785460) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 1044938477039058956) (lf 125908377247941) (lf 125908377247941)) (lf 7449960523) (lf 1335360))) (node (node (node (lf 1597587) (lf 6641539518842936737816) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 14161510560) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 61028331806735) (lf 114359947362352) (lf 61028331806735) (lf 61028331806735)) (lf 16846282943)) (node (node (lf 7379454317793297612932) (lf 102258876825628) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416572945) (lf 116012436029496) (lf 35737416572945) (lf 35737416572945)) (node (lf 1630359) (lf 855775192826708006) (lf 1630359) (lf 1630359)) (lf 3375413)) (node (node (lf 44533509398541) (lf 92365419708456) (lf 44533509398541) (lf 44533509398541)) (node (lf 138001528627387) (lf 7674647250169005228040) (lf 138001528627387) (lf 138001528627387)) (node (lf 1892515) (lf 1044939574134423608) (lf 1892515) (lf 1892515)) (lf 3219847)) (node (node (lf 3959660571) (lf 112156629106752) (lf 3959660571) (lf 3959660571)) (node (lf 1646665) (lf 8781532962685419290638) (lf 1646665) (lf 1646665)) (lf 13429788191944845590604) (lf 112163272884288))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 1062965521542905892) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412365) (lf 107764757299268) (lf 53331750412365) (lf 53331750412365)) (lf 3195149)) (node (node (lf 1155085) (lf 113258019799068) (lf 1155085) (lf 1155085)) (node (lf 8929061900174174208146) (lf 1062965523690389572) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810635) (lf 1044932977064558640) (lf 1810635) (lf 1810635)) (lf 3178821)) (node (node (lf 720655664502898824) (lf 116560312827956) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399665325) (lf 8707718961494147710984) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443580645) (lf 1044942878306795588) (lf 16443580645) (lf 16443580645)) (lf 107212584779800)) (node (node (lf 10551960982613777399822) (lf 116556554829908) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595147913) (lf 801734195516096532) (lf 128106595147913) (lf 128106595147913)) (lf 7449976881) (lf 94567663894544))) (node (node (node (lf 13356032135) (lf 918817893310365720) (lf 13356032135) (lf 13356032135)) (node (lf 127554691580068) (lf 950357389318963242) (lf 127554691580068) (lf 127554691580068)) (node (lf 6510223377) (lf 846768000416923684) (lf 6510223377) (lf 6510223377)) (lf 3391773)) (node (node (lf 112711552835717) (lf 10603986974) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573477) (lf 6124958618387998687240) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369941) (lf 130854501072944) (lf 8389369941) (lf 8389369941)) (lf 3539279)) (node (node (lf 29139004465157) (lf 113263388508236) (lf 29139004465157) (lf 29139004465157)) (node (lf 175926222979120) (lf 87970325921804) (lf 175926222979120) (lf 175926222979120)) (node (lf 16040911047) (lf 8781695128555888640080) (lf 16040911047) (lf 16040911047)) (lf 89620801388574)) (node (node (lf 88521290481808) (lf 116007872430092) (lf 88521290481808) (lf 88521290481808)) (node (lf 8634004080183119200394) (lf 107756703383572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846315699) (lf 92368640737296)))) (node (node (node (node (lf 1106053) (lf 918813495263854608) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 14160429076) (lf 95119098552453) (lf 95119098552453)) (node (lf 130306155323533) (lf 1071946882005975076) (lf 130306155323533) (lf 130306155323533)) (lf 2056427)) (node (node (lf 84122371432581) (lf 12080021532) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884139) (lf 116011094655026) (lf 130304812884139) (lf 130304812884139)) (node (lf 1098999269653364932) (lf 8560226089090658467876) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162411)) (node (node (lf 927828394321764490) (lf 11275305000) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825541145) (lf 747672308692598792) (lf 3825541145) (lf 3825541145)) (node (lf 843843) (lf 9002947954557074407474) (lf 843843) (lf 843843)) (lf 3342701)) (node (node (lf 10330573028832560988180) (lf 102262903406650) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7822338331541218279556) (lf 87970460073998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16846266603) (lf 13691805772))) (node (node (node (lf 1409359877) (lf 92369177608216) (lf 1409359877) (lf 1409359877)) (node (lf 1035920284480454790) (lf 129756533358700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929432590) (lf 134151156957232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3227907)) (node (node (lf 1006739467) (lf 116553870213148) (lf 1006739467) (lf 1006739467)) (node (lf 1369129474381381648) (lf 134154579509304) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 5973385241) (lf 1044938478783889446) (lf 5973385241) (lf 5973385241)) (lf 3277113)) (node (node (lf 10035389090457605750792) (lf 12081004596) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015911276715) (lf 936823494652919816) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990851) (lf 1062963868517138488) (lf 1990851) (lf 1990851)) (lf 3441021)) (node (node (lf 10671579283) (lf 116554675683392) (lf 10671579283) (lf 10671579283)) (node (lf 48933166948361) (lf 97867272699924) (lf 48933166948361) (lf 48933166948361)) (lf 130307833233580) (lf 8322023459))) (node (node (node (lf 1105927) (lf 7379508360984463310872) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 116009617195046) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465225) (lf 882809991307231294) (lf 5436465225) (lf 5436465225)) (lf 3162383)) (node (node (lf 42333143965709) (lf 756691603112132638) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 1062977069569114216) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056403) (lf 12616925232) (lf 2056403) (lf 2056403)) (lf 3293509)) (node (node (lf 1204243) (lf 112162668904506) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 8781587002582412951560) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1062963873886077008) (lf 15906676933) (lf 15906676933)) (lf 1597468)) (node (node (lf 105014166282395) (lf 950352988990685192) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107132035209) (lf 3758489620) (lf 128107132035209) (lf 128107132035209)) (lf 7315726417) (lf 927820693310242832))) (node (node (node (lf 40134925950983) (lf 10603446300) (lf 40134925950983) (lf 40134925950983)) (node (lf 127554691563656) (lf 950367284923760682) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912724066449) (lf 103365099257892) (lf 114912724066449) (lf 114912724066449)) (lf 3522845)) (node (node (lf 918828891447050372) (lf 837756396404949022) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134153036538034) (lf 8781289765007005958152) (lf 134153036538034) (lf 134153036538034)) (node (lf 8389369885) (lf 936856480001851440) (lf 8389369885) (lf 8389369885)) (lf 3424599)) (node (node (lf 1237015) (lf 14227865684) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 1062937482385784844) (lf 1630403) (lf 1630403)) (lf 1908841) (lf 918823944785068062)) (node (node (lf 10805772432) (lf 950349690858405902) (lf 10805772432) (lf 10805772432)) (node (lf 59928820162629) (lf 129754989428756) (lf 59928820162629) (lf 59928820162629)) (lf 13724936101522781667380) (lf 11543904272)))) (node (node (node (node (lf 1597573) (lf 10200776728) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 129756532932628) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306960629901) (lf 936839992696242214) (lf 130306960629901) (lf 130306960629901)) (lf 14020088513050675347548)) (node (node (lf 110511187370117) (lf 13690830876) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 1044951123972915250) (lf 130303739076749) (lf 130303739076749)) (node (lf 729171) (lf 103365233475622) (lf 729171) (lf 729171)) (lf 3309867)) (node (node (lf 9346855575561) (lf 837761893963087912) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 7674611221371986198536) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 9003074055346641010738) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3482023)) (node (node (lf 87971199107208) (lf 102262903668794) (lf 87971199107208) (lf 87971199107208)) (node (lf 1630279) (lf 103363622862862) (lf 1630279) (lf 1630279)) (lf 16040943819) (lf 1597564))) (node (node (node (lf 2483134469) (lf 11543969816) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 950352990869733412) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967695) (lf 104464342564920) (lf 131405666967695) (lf 131405666967695)) (lf 3350935)) (node (node (lf 9597722763) (lf 927851479636181020) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 116012436914256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 761931) (lf 801734195918815274) (lf 761931) (lf 761931)) (lf 3350935)) (node (node (lf 114908697059469) (lf 1409120) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816351084699) (lf 855787292420718600) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 1071986461069115448) (lf 7047258149) (lf 7047258149)) (lf 3383707)) (node (node (lf 12550627467) (lf 918844281589432392) (lf 12550627467) (lf 12550627467)) (node (lf 99135754491495030974873608) (lf 127554087092244) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 130307430383788) (lf 13087244384))) (node (node (node (lf 9597689991) (lf 7527109335172172431384) (lf 9597689991) (lf 9597689991)) (node (lf 57728186064937) (lf 950363986120392742) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750395977) (lf 1098992669026058320) (lf 53331750395977) (lf 53331750395977)) (lf 3522833)) (node (node (lf 9887797112474035109892) (lf 11544018974) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412501) (lf 1099008065611399276) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056347) (lf 129749620293680) (lf 2056347) (lf 2056347)) (lf 3375437)) (node (node (lf 945853788618670227) (lf 13422362688) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4228341791) (lf 639588116121894924) (lf 4228341791) (lf 4228341791)) (node (lf 15369543845) (lf 1071986466303623276) (lf 15369543845) (lf 15369543845)) (lf 116553870237724)) (node (node (lf 87421577519247) (lf 116011094310920) (lf 87421577519247) (lf 87421577519247)) (node (lf 1044949476249747592) (lf 130849266073620) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1657385143260479568) (lf 6641539514444890226704))) (node (node (node (lf 40134926082057) (lf 954849988058529820) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342130965958639626) (lf 1071972721200316458) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912656949392) (lf 801730897383931940) (lf 114912656949392) (lf 114912656949392)) (lf 3490079)) (node (node (lf 43432789794823) (lf 954849988058808350) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825623079) (lf 936823494652624904) (lf 3825623079) (lf 3825623079)) (node (lf 778319) (lf 1071971067906097200) (lf 778319) (lf 778319)) (lf 3318163)) (node (node (lf 204823) (lf 837768493180338228) (lf 204823) (lf 204823)) (node (lf 97926681079912863791333380) (lf 936825693676109836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257865) (lf 13087604776)) (node (node (lf 417827) (lf 116008006647822) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947140) (lf 1098992666072973332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 134706483601589) (lf 112159850332176)))) (node (node (node (node (lf 1597575) (lf 918817891967795224) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 116009886548010) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854109071898132620) (lf 103365502828586) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1711436585663037532)) (node (node (lf 110512261177481) (lf 1015836) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 14161510456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 581655) (lf 1062940778772693030) (lf 581655) (lf 581655)) (lf 3309873)) (node (node (lf 44531361898505) (lf 900812289283194920) (lf 44531361898505) (lf 44531361898505)) (node (lf 11585104749883086422042) (lf 882780298319101960) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876163) (lf 129754989428792) (lf 1876163) (lf 1876163)) (lf 3277173)) (node (node (lf 10738671752) (lf 109957605818432) (lf 10738671752) (lf 10738671752)) (node (lf 13490512007) (lf 936852086116188174) (lf 13490512007) (lf 13490512007)) (lf 9224444023324234301610) (lf 107214866481210))) (node (node (node (lf 4630814725) (lf 102264782405656) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 950363985986175012) (lf 26940786663433) (lf 26940786663433)) (node (lf 936862535504150670) (lf 129753110380600) (lf 936862535504150670) (lf 936862535504150670)) (lf 3227913)) (node (node (lf 13624270987) (lf 112156629106716) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 134154580099188) (lf 133603213598867) (lf 133603213598867)) (node (lf 614427) (lf 1044938479052324906) (lf 614427) (lf 614427)) (lf 3473729)) (node (node (lf 88520417976457) (lf 102266661453876) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150620029082) (lf 1071960074534895624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 1044939579771912254) (lf 7852564549) (lf 7852564549)) (lf 13087408144)) (node (node (lf 1279072873654419468) (lf 927853679867445324) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128106595147973) (lf 90163711868948) (lf 128106595147973) (lf 128106595147973)) (lf 16040911055) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 918817891968090136) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 1062965521677123622) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448785) (lf 1071986464424575084) (lf 5436448785) (lf 5436448785)) (lf 3375385)) (node (node (lf 112711552835723) (lf 109961766567966) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 630578717843881992) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321741) (lf 107764756545584) (lf 6510321741) (lf 6510321741)) (lf 3359055)) (node (node (lf 15944596496389) (lf 786496) (lf 15944596496389) (lf 15944596496389)) (node (lf 1441187619047669808) (lf 801717702841499660) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449927719) (lf 8707746012778725933118) (lf 7449927719) (lf 7449927719)) (lf 756694358199435294)) (node (node (lf 855771900802187406) (lf 1062965519663857672) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13893214411) (lf 1062947375842476052) (lf 13893214411) (lf 13893214411)) (lf 1657384043480219696) (lf 7526983229984559317008))) (node (node (node (lf 79791760605869320014209030) (lf 837761893560287260) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129204227498123) (lf 14161510448) (lf 129204227498123) (lf 129204227498123)) (node (lf 1990867) (lf 936838887815708708) (lf 1990867) (lf 1990867)) (lf 3227941)) (node (node (lf 113809185431691) (lf 7600977379558972555294) (lf 113809185431691) (lf 113809185431691)) (node (lf 7986470969) (lf 103364831543304) (lf 7986470969) (lf 7986470969)) (node (lf 1585320401457348696) (lf 103366038847538) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473761)) (node (node (lf 10268893319) (lf 98962489475124) (lf 10268893319) (lf 10268893319)) (node (lf 125907840344261) (lf 855760899175546892) (lf 125907840344261) (lf 125907840344261)) (lf 15638012073) (lf 107213658783784)) (node (node (lf 1466531) (lf 1062965520066510862) (lf 1466531) (lf 1466531)) (node (lf 114912724082829) (lf 1099008059235991572) (lf 114912724082829) (lf 114912724082829)) (lf 1103514964915290292) (lf 810727102059282448))))))
set_option maxRecDepth 524288 in
private def p23417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c24590824903fe0d7415789db15c604645768d7180c209d4137822893b72cbc0158b0916420924078835d15ee2d2c33e87270d3a0abc08a834f03fe3774483826f0aca08c4007801b05923824075432d965e2c841ae8af700562c24124840315da276c05c8ae302322d2c19682ae93b703c40ff8d87050e164c6b8440381e207fc05e8da51b0e35c2196cdc90cf903c60788db084eb15946eb40f1967203c45a18b2100562c24597835d062e09240f889db065a0cac57b8b4b0cf619f439287270d1e1a746e88275055e2b8c5a6811508060a640764b4b965e00ac5848b2104922d2a705c0c109b103c61908b3881db03b400880f09c1307fc2918d850462381e1ef806100ce10fa702c17d03352d2e0158b0903e22d2c10144238ad21664211823095ef2cbc0158b0905b22bda701c5891bfd1a4602a81f10d22089c282850d040a37cc6ff469183e21a1c34487250e4e19ec34882050a0e37fa700c05f095137fe05982769bfb07541ad4dfb8afe180a6fcc0bd050537de1b483f506f537d61f480d29be736fc33d46cf8dee1b3a20bcddb0cf5100e201841709b137c61cf80289bdf0da424283789bcf07fc29085290462006c1644ddd83fe006401082310a460b225a5c02b161200ec57b4b278abe16246f3492f815e0464068422f80ce08ba345c56b095100ae59c802b0d162c9c12f8b4b16420a546ee468b96721a2c497802b164e37b612f8deb85d2180a6f2c1b7036a00a26ebc06104612c9e5898b2f1bae0bdc5934dd7965e2c4c6eb82fb1685375e6eb868b1bca2ce26f3c1f50d0e1a3c113800704ed3796171892e9baf18946eb8d708c8f1c9c3234ddf8d2618c46d6462b8c5600326ecc119055d372e0da833e96a315442d74b498b361362386c7210e190e561b68415072924161b4853f090a0dea38fc65b0e421922387c41108021362015c02b16711a8639286a08e13134c20f46cd86da0e52316c067095116d62b0858080571c3c5a88b2103f2276c57b8b2f0056011c149821f1b6a152c5a48b4b090a095c24a8904805700ac1718b2715ee1c3c5a8868b15c600d43168db516920da429f84850c660dec1f486cd07ea2d342a885930b691b36571862d1b6a2d243878b510a7e00ac57b84850d160b8c59385e103f22c5c3848551043e003c6e580b100560b8c59381f7165e07e434782770b120bdc5a78b130ad208b2319c5e10d9a18cc38f85f08c5b00ac57b803505c62c9c3878b510bc207dc3458289052a085c10c8b17169a1614058853904ee1a3c31686450e3637641f483f516920db41ca84830be1376659080d31bab0ab4155890680572c846ef870f16a237a45a4853f06d207e410e822105120a4c14a802b162e2b8c5a68af703ea02c42c283f5090a09dc1bd868f0e4a1b1a6e9c06104593726393869c9b0308a411580190a420a1a387c55503f236046e4468b8d161c3c6f34d819bae3792387c2cb1ba607e4387822115ee011c571802b0d1637a45a483691bb214fc59c8289052a2c5c5a68d8101620fd413b8dbf1b5d1c3e2a88dd48d17374c16581f9043a154434546378c6e1c3a6edc7250d0d37660fa8b171bb607dc59381f51bb22c5a6eacb4d1642152c6ea4de983f2012c2ab82209bc714e41b4803907ea0dec2f685a68d172d3416581f91b6a086c5a480470d162b8a6c0cb4d059607e42c18585162e376c6c0821a9ba7374c5938de3165d379e59c8b51052a37965a68b210ba218045a5470996922b8c5a6868b883a0fd449946318c621a2a28bc5170c6e1c226f1c2cf15ed37861b780630876159c1d24dd39ba62bda6efc54b0aa22d2c6eec5d1169936c66d88b1684eb161413a458f8b5a163c2c884d89bb70a2459c4dd9859607e46ec851b0a3a2ce419482c700420a126ecc2cb03f2088c00880131b620b1c29482849ba70b2c6e98dd916a20b745974dd983f215542f2822300260b126ebc2951671374e5978b2105ba2ce45a88295169a374c12f8dd58ba22d2a6e9c60104d9374605882729b9f1a246e6c7270d21372e316871b0be1372610e82e91671371e2c982828d4b18cc3524dc59b7e19126e1c36d0096155c1c84dc186da012c2ab83929b7f1c943474dbd8a7e12142f84dbb809e08ba211c0190505107621184c70839192e37b864a9b7319246dbc7210d9536d60fc804b0aae087a33fc7210cfd36ce29e803b041536c61948b389b5f191436380d702d20dea383c6310e0e145a2dbc599050516ce2d9851b0b6d36b60fa8055044d044639b8670821f043c00c81109b57014c2ae82269b53030c26c4da7817e13626d2c0bd0b260a1a6d1c47b095136861df84a89b3f16642e04a81950212a26cecd9d0baa174c6994d9d99aa173c66b4d9b8c2a184c2984d999afe078c6cbc1b10051165e1ce839f046116562cb859509b1365637d8d938e5a1ba26c8c1b10189363e3338d8d8e5a1bea372c3e5088509ae0fc81fb04d518e631c86e49b170e6c1ef8469087d36265868b19048a2c8a6c3c599050d361629185290bce17043144d838ce21cdc32f433d834e0c6a19dc33d09ae0cea6c0c011050535fe0c081af03c535f62de810c9af713e40d18d729af306cc0ee4d77860a0d44159830285c30acc1704d7386aa35ca6bac4f50956137427f4d7382f207126b8cb4f169a171c5904d6f896613ea6b6c1f1040d) (q (ReplayFast.packedGroup 6 0xff426c4b13801a192257bc30f1add185e2f586168e6f0114248472d80ba12a2393c39b07a51b5e22485a507ee10a436f86d68e4b17cc57b472386d236ba390c4e1162d1c5e27a8e308e2313d4715467189ea19c2319c2d10c651c2e0fd8dba8e07137458942078a86081a37bc1fd1b011bd60f98dfe8de714ec6fb442383fa108a378c2471b551bbe0fa8dd089f307c46d941c789f2071a281c4f50a050ade0fb82b6844f07cc113427783ea09da139c1f504e509e60fa827886ef0da41bb437986d20de21bdc36906f508160f88204841707c4105442b89ee10aa245c4790915121e23c84868a0313d428041c389f2070a0e4c4f9039110be27b842e885313dc214442d89ee10b2104c1f10411080e0f8820289871c0c261400d8e42003232dc7210cb518fe390863e8d931c9c364467d8e4e19f236dc7170db5195638b865489431c8c25046a98e461aa2317c72d0c5d1b6639686d88dab1cdc36a46b18e6e1ac235bc6b70e151b4635b86d087bb1bdc1ee46518dee1942320c6f70c811abe38886ae8cbb1c4432e462b8e4a18aa327c7250c9d130e37a84c28dab1bc4261462f8de6130a250c6ef09410f7636a83dc801b18bc00644fb89ea13ea73dc179038b13e40e244fd89ea13f2247c4f1091d39e60be81dc9ae713e46b94905807a241213ac1fb04e9380e0fa8e029bf307f46fc4dd383f6374a6d2c1fd1b49165e0fd85969cef15a46cf4d8783fa361a111c1f9044508860fc8220871b0db41c6439386da0e4a2f4c47f0bd1055e2408156843f07e410f421b83f2086a118c1fb046108b60fd822c845707ec115422983f608a2248c47b09210f9e1b883e6871f0db41c7439186da0e421d2c36f07490a1e0fe8286850307f4140428583fa0a12141c1fd05050b1e0ff82c6859307fc16442c583fe0b12160c1ff05810b0e0ff82c29ceb0e6c23683d69ce70f6c1fb4d6f82ee12cc27a81911c5e35ba706ce0d005139c61cd84a89cdf17ac3014e6d8ade0eea735c2dd05be31f2726c6b30ce52a2e1e384a8950318041e683c715162a02375c5ed0dd51c3627a830f1c991b2e38686ca9cd313bc70c46698bda19a236ec7330e061b72375c47909de1baa733c54b0b011bae30d81690dd535c627a8d709ccb03f408080288cd313bc3344e6382fa38ca27fc4f509fd398627c81730389397e27481631c3108760fc821c9517121454584a88da71c8c36946638cc61c8c35e83608d8b1c1470c866f8d8a19ba351c7210d45388e1cd846d1c4539761ba83ba9cb7038c014448988f2122272cc0cf0379395e33386ba8ca71b7c3294e4986163922334c1690cd139560b481ba8c6b003437b86349ca7138c0d1867989f219e22dbc1fd0b6d39462a285309b8f05cc0c746578d8a195a36fc7370dbd064e0fe8dc68317064c24e818a9c9f130425c81ba891f11ec247444b819e112c096440388f6100a38ac7170e2939360bb8e309c7312bc71c4e4b82fa07940cc4e4985520d926c4cc9d04b63622380c7010e061b041b34e4782c606ea348c4f90d211a3e1a9817306c21a3c5974e458e561aea721c3df09b1390626a84208cdb19b438187329c7f023c04180288d671cb43594e3d88f20dd424346ab8e6e1aaa376c7370dda1282361c6c50d851b8e38b86e29c7701cc0c84e3982c6063a71bc35106c138d6159833c9c670d646bc44fb8962118427d4e1788fe136210ec54b043935c62718d708ce31ae436087370e0619c43808e17038919e66b881730e0a071436286789c63138c2598d71031e38be37e8e2d8e46198a348c691038938ae35c86c10e6e1c0c3388701038a12ec27f471d8e421c72707ce0f0ce138a621b85c09c4f183c30685309baf11fc30685e8892b11ec24a46778cee375c1b14e258c220d643144e23820a10fa249c47b09e2124a710c47b0925123e1be848e9c3f138427a86b90df21ca41b185010ba6187270ec47b091d386e38187009c33069c0dd4d838cce1982055cd83031d02a60c1839f0951003e054800f0155385e24e84fe9c2b17d42fd85308cd311e43344e138c12186a708c2b31a110c0e18483029c1f1cdc37c4e0d836203f40ed46e9895e11e43744e099aea379e1b08ddd8e02375e38186c09b9313740b28b129b6306cc6bc833f03020b126c6c4bb0c3535c625984fe96df06b430484f902f20acc1ab831b0d661cb433981c4969f0e6c1eb4b4b9612186a395c72d0e552cbe27c8353035a0712375c72f0dd6122a593c0cf0b4a2dba58bc61b161235d2375c7230dd52c4e23c84ab091636546ba46e98916063c374872d0cc119a624586eb0e4619a40dd4b099b1a1caa57bc47b0bf216542984aed8e0619da571cd8f0375199e396866693b70d546bd869186c21a3e33887370d711a1e0d18d7b0376199633887370cc9081e01f8206880713c41be8490845f07ec2b5822e82ab14a42968155058d0cb6350867a81e300ac0788265165e2c245908249065a2d0c1ae8906865b2cbc0158b0916420924078832d15ee2c4c5a5867b0e4a2c5c5938ae2865b0cb42018aec865b03c45898af7169619ec3928687165e00ac5848b21049207c43488055162e089c196855f15c62d0a078c0f115ee2d2c33d87250d1e07fc0158b0903e2276c5a18de71bba35c41438aed162e380c571c625169d276e57b8b4b0cfa1c9c34e8b2f0056) (ReplayFast.packedGroup 6 0xa84171829e9fbb05a47ee4fe389f6118437f87150bbd3f86226839908510f9e26c80bf07cd1b5e1ed84eb0dad19a633484c10dd53f7e0d981da9fbb13742558ede9fb711f41b784a89fb334f41ae8d1a9acf026c2c04d6588de3f525e2cd6519e6171c6b34b0b977a2fb41668bc496072c0c5854fd786da0dbc1ea4333866613627eac36d06de02741e94c7b89ba31ec77f4d079a0e0712343c16909d21a1a75ec0ff07ca10fa30fc5791d79186630c84b90c3d3f4e050857f04dd0e56024854f0729064e05c81929fa3167c29846f183e61bc2196c32d056d3b160238ec49f9f152c023821e9f9b1c046ba4fcb9be63dea7e4c56504553f1e2f082b68503164c19182809f8b09344814fc38cb61a4a7e0c60105e13efe2a582630086087a7dec2611f4d3eee03d8fb98c821a0a7dbc3cf01493ed6790820a9f67161413b4fb18ad208aa7d7c06104513eb646e895b01ea1fd27d5c05b04593ea602d82289f4f016c7d2c56504593e8e08b805100f13e8633f8f7a9f3f0e9c2384f9d9cee09a24cec4b113393c8679080d09f37007c2984f9980a63e127cbc3a70722146c1434f9580b63e4e2b4822c9f2302cc13b4f8f822a043a7c6c05702253e2e2c482769f1304540754f8780aa3e12005c2b70016145a113c055044d3e162af82269f0716a42984f8180aa15741134f7f817a361a77fc4ab1dfd37366e682ae9efb15a46e94f7b806e080a7bcc0bd1eef01840894c8d85b23232714c58d0ad238a27bac3cb1b8537366e682768c871b443214f73816209da7b8c5e505893d6e02081331eb526d622d89b4936f112422789b6936b114423089b49edf16342d64f6d820e36427b5c3cd0a9201141c94f698962113427e4f5189623d427b3c4b10a053d960308f529ec7138c6f384fe9e2315f43014d2f8c06066c62fc0450a920f341c84c5b9a5e334c2e88d2c985b317c61685d118b503be145804701dd2f6e0b1870c961b0a1c14d4b0b961a3204635824316152c365868237049e2c52586cb31047232a2582c7150dfd2c0e582824d048209645814b05960a094c11d8b0c960b2f6c5824ec58aa2087a6cac4ab1b293a1632b87049a0f12ac7884c7b9b1e06f263bc6671d092f862cc828097b7091c6314bbd97b62f8463d82dd17792f8616d82d917c12f6e6838bdb05be31da0dfc5691d8906e60dc84bb037d3d7e253818103063d7c21f4f6189be13f2084c1091ebf041c0144f5d80923d6e05b80ea9eb317ac2474f5780961242292c5250a5617027aac51b0b813d4e11885690c513d4627084fc9e9f1a2c118447388ea100c2394f4d9afe3d2c0f18d9909aa0e8c21f4f4b894e060c21f83e500513d2602484909ccb06bc7328d97835e07840ef81831b2d3d1e048808500513d1605b810c9e8712cc27f4f418a3a0b0a79fc1b303bd3cf625383d49dfb11bc1ec4e7b9dfa39ea79dc5371ada105c1134f399c9a0c6a0d7c1af0302077279bc5ed0e05122e26e848a9e6b3bac1bb4dff835e37fa799c6fb1ae13cc60bb87169e5f10dc2394f2d808203aa795c44707b610b2374c1650dd13ca60da82c48bcf179c1624e8383063a0a055c163095e068c0554f278b4a182430e4f2585660d5c68444c389861cca374c4e70dd13c8e30786289e4319fc3244f1f853636941524f1d8aaa088a055c1730156398278dc3c309510a462b184a8831f05dc0c741938522064a78cc27d0a6137366e6869c9e2f069c27781bc95cb2d4c5728123171d3c5623385009da3138c768471186aa05e438883608e2f058438b4f139b7e09da781c1611e053c467078efe9e1f058c38b4f0d9d7210ba785c565046103a602380e89e1302f40144b518b262d42571cae31ae13c1e7348f059b1e35c2781c309031d3c063828657025d3bfe26e84fc9dfb383c6ba4efb8bda384a77cc5610a8e14c277bc357035a1be40888e7a9deb167406182829de71534778c58d0a613bbe308833e9d6703d4759842c9ddb36dc1bb4eeb8da21a12774c5bf0b7a14c2773c1a303893b961d284a89dc717b40b48bf29d6f3adc0e14ee18aa60e3276fced11b1e13fa76ece1b09fd3b6e30886289db30e6c21e4ed7811205fc0cb4ed58df63a06333872b1d013b4e25e83f89da3068c0dd4ecf8e663b3670d85009d970224764c17f03353b1e1ed86d49d0f01241c7445789ba12ac22b83751d0d3a26081802889173a242454ec580c208c2761ce0f09f93b0604d819c9d7f129c0cd4ebd8afa14c275dc5570d993ae637186fe9d6f127c2154eb586ae06b473d4eb3897e070a758c5b90c513abe2b085c09d5b01241c84eab8e6e09ba754c4e702ca17b42454ea7893e0642752c4d308413a8e2fc83831c393a861fc86db0cd53a7e02b80a29d3b1b8c33a4e9b808a010420e4e9987c214c219cc33909b13a5e0d981e28b6f02f42db44398bd638821f3c59508720f9a74ac39b087d3a4e25e842a9d230f8426c4e8f89c613fc0d18e8d8df204440e14e8b813e15fc73a4e899b261bec27f4e878912364c742c6fb09f918e621485d70c721c62741c18100513a06727861a9cff15bc3014e7d87be10f2718c399085d38ae25f842a9b2b13f46ca848a9bff06040ab4df78ad208c26e8c549072136ee2778e129b6704e40488d989b5f16942eb4dab8c5619626c0c04b0aae088a589cb1301a535be1ef843e962f))) (q (ReplayFast.packedGroup 6 0x66a85fc0df01ce00a282dc4471ec2194c37c4c45988a416c61a4ddf9bbe1bd2196c5070a220cb410550bd8aca374a7e8c47d08fe13342678fd0a11f423c31450bb8a920e4a7c8c5851f21307e6228319183d1cde349867f0d461cda85cc58504f142de2b290b5845e08b403284a8a167301c6118235182942c608d8b6483e30b7c0f8853f041612141b4867b0d021a0c315865d0d9e05b40658904a15f05440b54fb980663ee403d50ad9eba3d6c1e950ab861a38da0c7c30d031d38ee25a8e3a9e8b015c7a241db82fe079408081da9f9f0a4c7e750a985560aa43fa50a3803600840864e8d83463a342804fb99f72081a806c4ed09de2702742cde90442152c1ea412d8e263a140964c0da1463032321c53507620004321837684374034150821aa14f010c63bc54b044117962f282c28de313ac0678c771e2d1b2629a86f106ee1b2434450a5817a0a1a24fc4530d1d0ee624e849f07713fa60d986111c4a16dc1a04f659ea63d940c181e2945728ac26c46e986221ba2640c4910bfd0a16171828906520a1416380211fd131b66368c8104823192606cc01180a095c6064bbf977e0b5c64150a3a14609341248c3ca14730a41288c209d8f1a2c772471389be117428044b78e261c6436f8e1b0a02140c25b84990851194e27b84df1d8d112e329844aa14311ec23f85fe850b004c008832905120a1429482c68e4714ec1fa8722a13f04548418465133d42761aa8179034619ba380c2ad0e023c5284bcde51c8536562f68d94a11f15ec2bb8e268d1f138428041c7a11e1be40e343878bf20e1a2cec3110d1d121e255848681871674061400b83ee002a391c0390e453d2e0c08f4a9b63415c6d847258e4a123a7fdc4e11ff6410274ec5e50bfd34de2709078838f03d422990970a0612ec25b8499038e3a7469b4eb381ea114c84b8501069e1be431481110dbe16e47594ed39da61c1284dcf6b008a0e4c2a98602a133118c7b3509788a6140484786f8a12b15dc1ce83d08e230c14388509388a21402707ce0f0a0118562a685fe8c27184c30a8b998c3e180a5adcb5b02462e62848c48108fe0b12730c4b3061a1c4232fc65f1c5a044437e8e6087470f7c1d1499b88c2266a7a1c61f04dd01c603890909cc33d0c25d8e6095ef01dc57b5091861e0642847c6df022203d4715c1c9038e127c715508d82e60722845c4b32081422623390889e7b028479e50899bba140a2d8c551041a16c27fcc46d1ff13cf679e819aa10f0f8c062508588ce1fe2841c46108ce200a840c5670b8141fe045819a88830f7c220507d8c1241ee270904120f32c2430e448789ba121a83bc48108fe0b22822c3df208a110a839c06b03353ade36f8111098212f475b438987121242759d07308a63aca83ac20f054941ce24f842e9c2f0f7c2df85311b36385a76fc4e31dbd266e228899aa0e3058c768506f86ae2632836cee908e141ae2a786cc840b14f4102506782221184833506988c2140a833c6f91ecd3b7676e86c0a0cb05e41aa81c8a0c7383c6bd5061960a177282fc5cd1875417611f8f98a0b70d7461150598c4a314282bc1ff03fa0cea821c46f2085415637d86671da119b6336861c9adf11ac6b7505386ae19e2782cf051e2d38060318e008cf3138433c4e4d9c9a0c72828c0570051395e1b18e57037920460da8810a09f0ab43fe504d84de09940bf8f0aa09702540cf4e8788123a1a824c2a9121d1c7e38f80d2870f0e1c70e504785620bc27a4c3df08d6107a769c6c306c51cde15b850904151cd6030810a8cef0e1439b8f491eae0132337c677038919ae2d284ef019e117c0de866b0cde1b6c39a8ed29dfb0df404e8efca08b128c26c504381ca05327f6c6091fda186a820c4e109fd10ce21984a887ef13ac30e84bd07ed40fe38a8730a07b0ab43df42a790fa0a9c3e4503b9bc212a281cc449118d40de15483669d43033c7508e58a06b223c0b1883ca02b05fc80a50338a9e0e32818c0a1033540be15683669be30dbc6f8502d8c8e18f2815c2a9121940a603b8190a04f31f467f82d317c540962668442a04715a413650098a324022810c26504ea09ba80fc17f0461407602b810aa0370f2c1e4826f1d77012c75d438f871e0e346e180450a9209ba80cc20d05e5405e114822b00ca1a2a061c0c3050d40561cf8da2a02707e40fe829aa0230834152500fa01e153c26c86150b5937461e48dd0a01f153c2c885aca01b1544110500b8b2616b2804c5210b59401e2c982869a6f03d42154d3399ae34cc2e58d369fdf099c7f7826ea00b147429485aca007111c7b04e8981fe3a22800c27b06813ffe2aa822087470e8c2214ffd8736368a7fdcb091c253fe61cd8ebc9fef016c0524ff58a9a3fce7b78f230b593fc63088da906813fbe02d82309fdb39141b14ed38c3a12e625c8ed2959f169430c4a87950e2b3c2e58ad49fd708341324fe9850a146c1114f6d81b6038401448118572055a0cbc4a5032d055e0bd81568103337c674848517a101fe22f845b08922042000c07f0002020274ac46d1d29316e6ce8c5a8dd317b43744f2789d63c9a72cc4ed1cb13c0e0bb8f028e4317b439049b788a226da6cac4dd1b29323616e8c8c87bb0dac1ee43e587ca3db2077c0b901dd3aa62578ea8840f07c410346f380721bca7f3c2bb1bad3f96158831f04e2) (q (ReplayFast.packedGroup 6 0x407259ac03f1dd51b7625786dc96630a345a84b2f85ae3f1a58cc1371b592c5629f8dee9627138c8064b0f852e3b121c3c4f1070d2c2e2de8e16871f406c1c74af9836e3fc2273c4e71df51d7625890688c5b08c4032862c8e6309847d546db89c61d72096c45d025919b627686db097e12f43368e588db713b406783f91d421b6c26087310c392bc6156866f06c6127484447b58a863cd410347ad870a0e04279438989e20e223d3c7a70f5a31c41208c8e8f5b08ec11a8cf28f4f32d464d824d18d11e9668283011a511e6e3cd87a51b12095c12a8b148f4b1e6c5878c9504b232a23cdc79b0f4a08fc1208b308f4b1e6c58c824719a91e6e11e824504862c8a3ccc79b0f3231b411e824518e51e6e3cd91130492094464e479b98ca318c12b8c6a8f3308d411d911c83bb136425281dc8f2307f40088025017a365a3c0cd0f17ee0b3c698477f966a2be41678b288eeb2d845b182d116bd1d6e616875b0b8e172c62c475b9856170c61442d385a61d6a282cd6d0a0a089a1d2c3a707491dce1068f0a81ef02bc07b8b128dd712ac375475389c63b52245c16309151d2e8808f3e804f009c3ca4741813a066a292c07302c62bc2013c525004e1e0a292c5250e821d923a4c36d0e8f13c424847418e961e443c5874f1af61144707465389c6391a27bc419083603942d744c386a2395a229c60909ee0f6c26141e183de078216ac5fd091d071e5858bbd05a20b545df4027838e009c3a387ad0ea635c437d86670e561ed41b68e691b76058c2f584950f51071e01387910ca61d043a487ad08a60d5c0e34771814215fc7eb475d9d863b9a3adc2d918611d2e3a5875b09de1eda3a5c4e10eb9194e3c880270ca51bb60d681a70e95194e3da87ad0ca61e9c6b287a509621134397876909c23b0c75a46538f5a1d4c0d386ed0c121eb424b865322351bb637687498e5e1da2376cef720050be630484ef1e2e39a430e803501620b860698dc51f65009e17c82e10dda1d6c2978317004e3ad486e89db059219cc3cc830b0e561dfc3c087b7041a433c6dd42e185f20b8439787488edb079476047618b8e1872376c77305f31e446c68e5f05f21dd43c88d8d1cbe0be47ed816f165e044437c879a893f05e478942f99fb605bc270860909ee0db47898351093e1be437d87050d621b7c39586c30c3a384c1b183610bd60c2c3b084951bf61dc43b685c708f212ac1cc8fe10dda12fc17c831a893f13847b48501093e1db42228fd50e793c4e3048353165e387e0888e1e9cbf0b843a24d8d85c21cbc3a2479b8f361d76271875c8f37424c3c8472f82fa3f6a38bce2d031d0b8617087170eba397c33386fb1aea1eda38bc2e1095e1d3c72f86670df641043ca46a98a7217c62f88f130e350b8617087928d4f0c4c81b42e186da3f6c0b78491092a44c426d85eb0bfa1a9c3048e1305c21ccc0b08e1b1ae21e62353c79b06121c5c3db42e1a1560c341a8879905c20acc35386a90d621cbc6c6831aa2631d74855875a8a4b14947124c838bfa1252585cbbd16160b3c1698c82a14f098c853512f899e12a2076c14301d944b63528fc7062e0d2a895c39906ea1b5a76acd7102c23b5280ec1d5203944a62c28f72a24f10240754add82322b72892c2e91ffd448e15088368a2f07cc2af85169e833d04110512181363c2a88fcd8505893c2e1328f0b04dd3b060be8ec09be30f5c1ec83811be1447611b8cd4860705dc15983029b1f363c38944c389863c9a88dc7291e4d44661f38edaa22f0c440b28dc69d8f13a47234e398c5a3b1a332c1a31da219940e24d8f9b1e39626bbc6ab1aed360e72f8d831c71445600f8027030a3f6a889cca9049a3252888ce6b1621443e237841ea21b12cc781407182ee01c2708c3511c2137462048dd09d5b1524756510b83ea02cc028862a9bdf00f46f74fc782a23f1a884c4850c661bca883c2dd18413c761748f1c87731af43698e2d077238ea882c3110e2d38ae37086731c553bae2a183791dd6081a881c061021944060f781eb02fa3a5a055c355061a02aa87fce830951293e53e8a7b05ee293a865c5c70ba22b4236ec1630911077e1ac86112196077a19cc6dd0c390cde19b833886f7032431586c706f543f62fe8492a1f70104051801901d53f7e0be81e51fbd43e604a819aa1ef17f4710507385221602097d073025d43d604d819a9ebb127482040e389aa132c237838101c6106a6d6c4091eb91bd60d9861106b20d02225cddb1b7e36b428686f488570f6c225842a97532ea45d383b115dd43ce7d88628a1e315142d650ef89e20df420c50ed82f606626f3cde71ae143ae1f1810ca1d307fc0fe8344858f11fc16350e785562012872cb65022e2bea46dc35506a2236a871c17f0e593ed629e8fb4a1c325341ab88dca10312a42ca9080a1bf05f41ad4e6b849e090c6334d2397c639ac69140978116025c800c0291bca400286ec30513b539562748e54a1b7079473150d98a62366c2fa82bb0bd1435e13d8028a1ab116c2804f618a3215942ff860296132c247b04f0782c23c1a571c16115c50cf6304833ca1a70c141b04edd9dba0d8a868cdbb0562433e2f582f0a19b083430f82669d233a4429850cb87ce18a2864c0670459431e138829ea15713842598edd2155431625884610bbe1c6470d9068a18718d434b50c1894a) (ReplayFast.packedGroup 6 0x28345288a7b07ea121411e892a8ee3190c3b88485141e0bdc5034771818e13141b984cd0842098c07680b108f61dc449589a5043a0aa4505477187ea2aac321874f85ee297a321c2631f4d087629f89050d8e18cc6df8fb3155503b623d80ed146e29ac10e86431f7e429c7b58293052a0ba41718a6f13ca29d453c8a691412299c29f91088c8703b451b8a6b0c06088e23f847b0aaa0ba42ff421d94d2273c53580ed146e1294504819b0312087453982230c86279402382930f1e1d3c78e884f05ba29e2321c223043a29cc0768a3714d629943218d81052a1e32321ca65139e048c111821d14e628240c484a5033609542518a6f07aa190c1d883f5109e29d416e873514f1088e10e80ed146e37ac535421d939e03b451b8a6b14120624252819b14ca09540fc84cd08fe11f423d84c50a96088c3b8825f0aca20d4298821d05d229e42428a6f1d7637046da83c90b52107a10ec9e514d603b451b84cd098a08746f4829514de108453a83f510651dc63b88a4c844703b451b854b14d6011c1498fcf0446097c1718a4d05ee299a3c7c47b09460f541eb84091d751e2e2aa86028f0715142c0438d8ac20e32076c0ed14d11d3e23d874e8cbb12141fa893a80670ec401940ed81da29aa1c6c47f08fa151477843798b1a1702076ca1f14ca0e341bc813f0ee22934020805b049211ec32e80ed14e609847b58903014a29bc14c83cf0f6a29d41f78a7081db03b43cb465d8ee2293402d8041027e0e9c052826114e61e5453783ab14e203b6076878c86f30e34532820108f6273c1bc8a7304de19743a7c3a707620ecc5378e8714e11976018874f0492080c34186410ee229342e5877714ee3df44f94379939e00c4124874f0ee2293410186830d9e190432e877713e628241bc81890f050de60fd8a090aca03b453a853d16322d8c5378fd106f2151c2428a788eef014408e807a8cbb28244e780310e9e092410186830c8212940c4819b0f16197453740ed8532103c076465d875a29c40a181ee871b2994124874f0ee2293423d89e5006e080c341864b0c821e3c3c989cf02461ddc1d3865d14de15241c683e91412034c0c4800700f1197601b874f04061a0c320864b0d021974504818900f2001c00480d306ea05aa3bbc1230eee00023c9c56513ca080423d82611ed6240c537829f0a8a16041d383cf0f6a0fc4538478f93ca00dc3a78a650492080c34186410d9e192c3b88a4d03f613342628a730f1e1e4c5048a6d14de2ccc59a89050f6a29e41d58a71028a07ac221842108ed110e26784cd08fe11f4251854d08ea3ba422181d50c512cd61f483f114e2051423b4b3394de29cc01b82030d061b3c1d385cb0f6a2c5453b83e907ea29e453a8b278a9a3dba536c79507961e5e2ea8a708f2b011423d83930a9e1e323c9ca7314ca279401b820108f6273c13781231f8a01e4000829f000e0e9c1d880d314de0fa4819478f94e629943c78777139d1e3e0c389e50ee229340fd84d1099a11f423d848100b61e4c3c78a6f008a00a406281391d3e1fe41e5812714e11e3e4f280370e9e092410186830d9e1dc4526847b166a1bcc1d58a7514e205143fc811913e638a43c74793941200dc3a7824904061a0c3258771149a058c49789f3037e1e3e2e58a768f1b174453a478b88f6012485d8dd1074e1e0e538812900011dde0c48a088ee31dc417b8a6708fe1204164832114d51dc617d8a6c8e9f0b2c166909114cd1d16020847d090202dc828473f942206244eb47358a9a42822ebc3f3158d14ae05b87348a4b147c19081c6895b12b471e451f9a4632345e082db17e50cd62c48f991b9e09da199c335066513de15687fa82e734dc28140eb981230041ae8c04814706cc777401f8f2e1e2c00f851f0a561e54013837106de028c3b281051c46110c21f878d0b7211142358bbf09623d443c785ad0df61bf437f86d90e5638b438a8f270bae176c3c181b31fbe0d6439f81e30e8a2d1c1d8816f06ba0642051c01f004e028c3c7846b09ed028e28f852b0f2a1e5c00f878b01461e342308f510dfe1c5437e8e2d0df61cac36c86f9022212c4013837106de0fa42d285ad01d605cc22185b90bae176c2b987770e7e0ec4292814501363f6c3a2816f0c4a06441ae8c528e7f16941fb452586de009c1b884430f1618945a3835d166505ce079906481d7009c1b6837106de10fc21e8c551ac616e409c85d707622d32051c02706e211b474a8fd501e61d1425981731d1e1d3a00fc01f0f261d3c59380ea803f1dc43c6873f002e007c3a78b270e8a028c0f78524964f1e543c587710f1a1d7437c811117791dc63ca878b0ee21e4c6ba86f902221d3c5938bbd9af61cbc3b24b27977a1dc43c9874f0e8a07bc0b18bac8ee31e5439f878b08ce1e5c34787050d861dc4075c7970e7e005c29580250a3e1d3c3a481ef0f1e16b40758b268ee31dc43bb830b205d30b62788e1c89ef009c1b8836f087e04143b2851f0a561e54079836d09ee1d3c2788793095605e47474bbf804e11ac2d2878e977b1e2c156873e968f0db46af8371004e0dbc21f8e950f1a0ec45a3814518a52d8e05b8137086e440a0f8c8db21c100ee01d81f096c300dc7da46c986b23fa2019c0330d91190e01986428de3138c746445d88ba1bc23dac03f0f692d7e0168fa2891712ac2454b51817a)))) (q (q (ReplayFast.packedGroup 6 0xc6611a8a52856f08240028319154208243128aac8413054400580370402001418c8317056202c40fa82cb08fe11f4124821305e219ec34186851b7e192c35b8f8b041207ec7d982770b06141c289850d0c56013c6fb8a3115aa1534298856515a215d42ea83a70b5a2b341f480d3022a110c0f5422b88fe11f4779420981623e2c7d982f714c2295c50e8a5f0a9a082408c8dfd13e1082605880d307d23dba005c00b041208ac17b8a3484570824502803500160ac41788005147a0c5c05882cb08f608ac5248f8b0d261a5c31f865b0c960adc4e6812304aa062400080d3215e0e9c1f483751dc2290215bc5cb1f7a2912115c2f104e2031c300822b00b60adc196c29f06950ade2d0858d0ab508ae5228257140a12944e6819b04de0624417420980160ac413880c708fe11f425281f90456082415b82ef157a15542b485310a1216340cd873f22450ade1158209065a0ada284c25d1f550cb6165800505d2142408c8317016211ec50c8ad9006a178419682770d261a5c38e864b01a60fa475d8dbd15910cb62c28ad5052a0d2a15bc22b0412001418c8317056d0c4e0ea81e8856f0adc4fd81bf15850ade15b81bf1bfa28c215bc62514010826005822b05ee07e453082090bd60adc0068a5e856f09c423d85d30ba2296c52e821d14b20f246e0422b801602c41658f8b0d2a08ac17b8a070412295415b85c714bd0ade14a912c84f308642dc81f904e2128c2b6807d052a3f42115c0b11f161a5c2dc82b70456086410b83130aca09e2189c1f9016209c40fa847f08fa11ec2988fd10b520a548358a11156a00d40a883690e1618d2115c2b701623e2c34b86930b1209c44818db504ae09541158fbf13ae2764174806f13c108ae05881f5142a2ae4562803502a20ba41158ad2856f097c13cc60305d201f62e58ab8801702c40fa800b147601f42c48f8b0d261a5c5078a9f006a05441748aaf04f2097c2e58aa884f308ac5518db5052a171c555422b8bc20da429f86350e0e1564385407d953e2ab42b48ded0455002e51d8005063207e40588a9f14a62a84174800b1f663e2c5558aad001b0e34301400b953e1a4c3188625155a41744ea85cb0b8e2aa455582951f7d00160588005001628ec5078a9f05d201f4557400b800a02c4165803700160544507400b865a1cdc13c4005816207d41658005062619ec1098533006a05440058b2f056e145428882f704f21a4c006804f1bee08222adc47f08fa07ec2b4822d0a620854178854d148d14ce16580b1000a0c4c33d82131422281417482cb01620c4c33d8213140a0bdc50385099f62097c30143139b7e09ca002c00501620b2c50c8abd02a20c4c52482130cf636fc35082790a220ada189c0b105d22b6403ecb2f00171a9434a8272800b02c413880c70596133423d84c51f161a4c6df867f0d360014005807d1422084c50282e91436087417b8a13140e3aec6e08f6b0792097c3b8841e842700dc124820280fb1a8c33f80b103ea0b2c01a8151165e0adc17b85090a2a082c006804f00fa08cc7d2820994aa298c1748a3480fb376410989ef04ea28d2005c0b11f16172c34986a30cfe0b2c0058a1515722b4c01a815105d20adc5228509049235b2005cb2f0b962852002c0b11f161a4c351867f0d32162413882cb041228440028a1504ae156c7bd8a0505d2286c29985e10015001631f86a305620b2c23d860114360bc410e85e114260adc6e08f6b06160c340028009074e01f44e4420981623e2c34986a30cfe0ac40fa82cb006a054459782b705ee0c2c28485150412003402785cb06263f04522431384262ae41748ad284270c4c12f820d0426295478e8a628627240c7d2821714aa4494531406f843a01bc12f8a7f05c6293a037c21d0c8603b405881f5094a066c29f803906d20b2c23d89d114fa29fc505818905c6121441a8a7b02a218cc8578b150cb201bc31542e1818e13141b984cd084211ec242883b127606241fa8aaa843b190c1b980c7099a11ec262831308421e4c17089df07ea1e0c4ef83f5018e03b405882a105c6272410e89d285c3031c076847b094a048c32e82a105c6066c3cb825505c2285c242818910690b8601c80b105c120ce6df8fb28f2f02c45558a0f151a0fd410ec4850439197606384c506e61334210847b12060954507865d15551e4e18980ed0c8600e4058820d0f2a048c3c98aab05c30fd417047938c860c4c106879508f612943c984850312066c41d479381da152c12f820d0f2a08cc01c81f908fe11f43c985610a62160c50381230162014c7b98dcd0d2618fc18680788f2b031c2628373099a108423d89df07ea1e0e49d848513910c4e0768643016207e423d84a5071a0c4c119825f041a1e0c3c98485033620ec18689308f27097c11980ed016228644e48335140d1e0e4ea8aad066a294a189c64301da07e41c6831314221dc614a8a0f13920954481431380720da4058847b094a12140cd877105c60a5441d89030f060c4c498478383ea27545468aad00da05448618f8a8ee312940cd847b153e275c39f82551069190e07681f904c6190c3b8838d0f261e541f483f1156e0f3c80487828f2b02c448286c71b7e3e2c55e47938c8628423c6c3a70b011dc63218fbf018e0a82321c2631f7e0dcc06384cd08f6131417182950842190c3b88a8d1532) (q (ReplayFast.packedGroup 6 0x13e11981fd08fe11f423d8273140a09341258a15139242f42b28f6b13d6284c05781190a86082c341864b01a609e4005c5931ca10026004800b141d0026005800101da00242db8f7f068e2a7a006c2411f01002600682730016000407682cb001201bc02741f380aa07cc6ed862b0a1e089a037ca3b13ee2a7c11a80af023201541478203155619ec33e8b610c9e1a7407c89db1bb1013e004800d04e6002c00080ed059611ec54f828f068e28ec4fb8a53155602bc08c856909f2361c34180190c9608b406983e900de0fd41c78aa28013002c00080ed0012108c5294009801a002c00080ed044a2a7c0fa8fc10011003600080ed001611fc0068aa1153e0a241428423151a0c04529400d800203b40058a9f05120872005c00b000203b423f800d05120a142118be1000203b4191893106ba295c17b8a90801b002c00080ed0b3207f423f847d001a15a429882151f610036005800101da16640fe847f08fa013c29882150432152c0068902809f29542b0800d0ab2002c00080ed0b32013c2db8903142200d44fc816b015e046411386890b62191c6fa404f800203b4146816a801b08f412b8a5c8017000407681fd018e003402782f3054a08ac2b4800b05d60004076832f14aa0bec559400b800203b40fe8599009e0bcc005800d018e0a9411585690f3215641658f7f147a084c33d8ddb13f2089c52a404f801a0d1c027907705e1013e00080ed001a0d1c14782730b3207f416582e500160c643cc804f01da07f42cc800b1efe084c33d86831bb6192c15b80af0232034c1968a511f022a5a196c3e908f60bdc52f83f514b2361c2a980110d990c6600080ed001a0d1c2b48d87003208c215bc9ff0ba227f213cca1707ea284a027ca470ba22912006c00101da16640fe804f03ea0034178421d86462f820fac32917c1013e00080ed0b3207f4179800d88460024005c47f08fa3be2004c2670f32240a002c3471261000600280090002002c17281ff0019002e1658005001600041718271018e0a7c196804f06ba24c2027c0b1147e2b040fa82128003031c005800904e20b2c00082f3053628f4109867b1b7e44a455d858d0a9a16ba000c00505ce00041388abf043a013c55a421d88f63aec6e08407079205ae55d85d11571002e002800b153e0b8c51d400b800a07fc004800b153e0b940068aaa801700dc05882cb0a7a07d41054001800a0b2c00582e305ca0874139860302d6000455385d3155505ae52385d3148500060588213049219ec3418dbf0c9619047d980b108f6285c565812701a605ac22c8f6b0002277a139c037006a281210ec00500160b940ff800d0011002e0058ab70ba62aea0b5c3f10bad01be55583f3154d002e55b8005001207fc1c685d5157100160048005141a2a3c01a80b104e2002c51c821d0d06192c037892f01ae03444fa83e9022a049c7978a9480df00d413880b1001628e410e86830c9611ec251806f02d62a5409380d307d20fcc54c906b20660054022838d07ad08761658213151905ae03782710162002c165816b043a153c7b7421d94722a6427c81f5906619ea0b5ca39006a02c413880c707d2101c14f8a9909f21a0c3258931055a034a037c2710162002c51c803505962a4c2a1820b0cf61a0c32586cf0c8201bc54e8a8d049205ac3da80d3074e04540938119152a27d421b847482d70fa41fa8b27153101be1b48a23006a11ec2428905019e0fc43fc8a95028a04f44e989f50496442c0ac8b5e80170ba45468a9d00162a4c027c06f0c05002e01a847b1d7637041f483a70016034c324863f009e274c12a800183120002027c47b1ed60f2c54b85d51529002e0938123152a0f2c4e94009800a02c4165847b094a002c02781f505c60ba454d8a0d14a22a3454e85891f1600d42af823d0d260cd46ef86310cb6274c4fa82fb1f0a2a440048a23027207540f3818702d612145498dc11ed640c413c890283eb0014547804f00160b9c058827108f6295455e8abf153e08f40fa83351572275c10e8f6b1569082655784851545013e0058005059609cc1048a3d00160b2c00282730596013a139c0b11536294451c8f8b046a3f2a104c2cb08fe12040278a3b146a0bec15b8a3e809f00dc027867b04260c64101404f816211fc2408dbf04e60c5c164400b800a02c4165800b1422283450c8a0f05c63e2c1ba8a048017001402780b10596002c104850705ca2b6455784431495141e0588abd153e28f4221cf8b06eb37cc109420985ce0b8c55f400b800a013c0fd827108fe11f423d820100160b8c55c856504be152c10e8fd10a622ad475d85a91b69002e00282010bd600d402780b105960bcc1048f8b0d2619fc1ba800b14750dd619682cb08fe12041098a3f06ba24c41a382c8865b11fc24082b786420b22104c1fb016211fc23e8aad14922b4410985650cf636fc13b85830b0a14c42a28ad4840317ac73f41f58b962af2027c0b104e20b2c54d8a8f1f161a4c33f8a8d042628e402785cb152d013e1748a9d03f6159412f854b043a3f4454982951b69002e2a0820a800b00140278a110016080418b82b1016209c406382cb141e0bc4109867b1b7e3e2c50c82f7140e07ec2b4822b0659013e0058037016207d4165815104120adc7c586930d2e19fc101820b0466093411a850b0c6a013c5298fa51551) (ReplayFast.packedGroup 6 0xab47694587813a39d21dcc07307720d9a2bac25316550a167ab8eaa845b0a14116881a8ab70c1418488308ab3131c26580c489cb0ae46e544ad89ca12b22a0cccf17a20b3c662453d85ba304229cd035128d14ce2998bc919760b5c65b45338a662f2c1678cb88a670b741688bc68a2b06b47268eb48a2704a408e8b5a8a2315cc72e41738c1205ca287c68b1f55143619d85e70681142e61a8c0705b22eca284c17f20fd13e609f819884f309e4466449189c23c9c22d8ece80df0d4471a806f21a509e60e0827902f213e4248891d124e141e30481a306ae35ec33986b3063a1cac3338f27213a0ab417c44918346124424f8eb502221be4339872b06ae068c2778f270eba39ec7098921123e3d6449244f990fe221c78988808923245c1aa8d7b022239ec37c891b0d1e43f422d891884f309e448a8911093e244a13cc49104f221fa248d0dd16de245a23ec3910929110e22f85a5045d10e622d8dae8847393c30e43f98336067c0be81ea87bb03cc378438f8c220d121bac4ef08be033c2d2822f1cb10dae29d83190d96169a19cc4e30d8a35d219ac4ef1d010cb625a86d31c5a3a9c1da40a386b2028a191c057086e04ec18143198a7600e41bb4303817a0432180cc271602048c5b642f78a6e094c6b642c788b6208a15ec2bd0bd10a364af88e7129225bc343889c850313c4721422f897e130419c83f8844b3d740e2421f983e30ca0fdc31d018e431a0fbc45b16123c9a03ec22f03ee0a0403e860d0c220d24163828d0586257c31182b31e4a181437586231a12188427784d31866257410f86fb19fe140482082fb088a12c465081fb11e2114476c88f483f707ec2648225099e05f40f2868b21063a8c71342e19e4e0be2027c04f16210b1e140828d045e07dc03e895f1e0e210215bc21f1e650a3603e8940850b05a40b0886083b7076c706428180fa18444a6427996de21b2139c46115ed08be03e8892845b05944574213835a414a0fbc07d12c102d6259830d06a23d8a03ec07d129601f430883490c1a135c30282c3045e08b431086231cf207944478949127e1fc41a88d431562342405a86bb04260d8a05ac1f7034e138427a86670d661cac3178e59063a186c30e836b0b0e02d413b85e10a721a4c34b87070b760f72116c61100fa08b41ad861100fa0d243108d4304e6236430284ef213a35ec339872b0ec109ce308807d0c0a22844528871035a387c6b9422f80fa08bc186883c845f184403e822f04e609e440c88531c6e382435d821f10a109e6308807d045e09cc855894884e722844268977061a379a117c351127d08b61a8835511d508ae6718ce10b92339a109c2ad0fe101f6308860d058618441a4807d0c42188c1098d431a120b446a286011a7e172c66e404f809e32ba113c603214e147a03ec61106921834161834f1c2201f2112c36d092101f61a7822b00fa135c0f1817d060a18441a48be31122058441f407d860a184430682c3069201f4112822c80fb0c1403e822b04e6074430883490c1a183c26784a91fb632940fd868b045e089c29842738c220d2461a422d99fe0c04652422b8c22236a113c5f91e2101f603e86110c0a089c3908952844f18444a8421f89de1814264872b0872186a10ecde90aaa320210ac3051a31084e3118d1884133c0c24d830280fb1844182860d05860d244aa82b319fd01be35886b8809f094c633400b89020b1a004c1d5027a07aa000c009001601f4037800101da0c8c027847f0902084c1048a86842701f40378009000203b4191804f08fe120486582098c020b24178406f8012133c314400b80fa00040768593051e37e400080ed00fa0a3c498804f04e60b2c005806f04061a0c32582090b260a0c056888b0426046406983e90b65084e25284d103c627ec1ae89db11ad0826147828080fb002403e804f0c020bca037c04f001201bc02782090012084a104c04f000203b451e85450b260a3c2d7406f9492172c522404f80de013a03ec07d157901be0378dea83eb285c56b8485158d01be0058009000203b406384cd08fe1294262806f041610840278289050a0ba47df819b03ea240c12f82090b8e2862104c20915262a8c17b8a58841311ec1fa893b10721214104818913c107d6252819b018e082c23d8a1713be2b1c54c8ad7155612140c4883504be1d3a027c06f00122aec2e38abc8017002c11a823d1476002c120823f047a000407689d5153e0a247df8aa88017002c0278a5f0012171c530404f809e01be0008b3101d9013e0058a350492294a005c2330012000407682cb08f6013c01a806f03ea42f42b2800b042a092412589d51ed62aac27c85c70d062804564864b015e04641fa80d2842b159400582139492171c523400b83fa11fc23e800a83eb01bc0fa8249049a2aa20faca4504ae28ea037c06f0a120004076806f03ea08cc109821513ae27841448db50f2a276210ac213000203b403781f5009e08cc2528255153e0a246da8aaf03360b84551421385d2275c12a8a9e8417133423d84c51d7637041e4841e83eb07f423f847d0b261544298406f8aca01bc12a8259155101be2b2806f13ba095c4ea406f8466000407685190086087c1448565157208cc00080ed0a32010c10f828904ae2a7a027c04f0aca285412b8a0e809f0b2c00080ed009e14244e48255141d))) (q (ReplayFast.packedGroup 6 0x169c17a82ff05fa0bec1a784a1072e44bc254848108fe13441648f6514a104be097836306a21fca097d04f05f21fca044c72f02fa12ac27484ff0e0a195c36181b30c220d643a58f6501e6141c044809588ce04ba044c089097e1f9a044c3590c2206cc87488110e961cbc1fc8089012a00a405e86f5068e1fba283c3590c2206cc8748811055a0aa43f787e7068e08347f586f50b62022486b43358e56197205bc28d016e13dc4b989490d2a05a41828334890f0c2c1828914816f0a3405580b7090d122630884a5094e05fc0148de504f60f8c06f84d906860a8c06282bb0b5216ac205810f0a6216fc21e448789ee427447340b789ee02dc0be848712a60d441b186b90d761ac4333872b03363ea44b984e91c32066c1a88fed09120cf42f583b90562180c5278a8120e5121e27b817d09d2121c1a883630d721aec358872b033625cc1a88fed091217ac1318602890f02dc4a94107855a0aa43f640b789ee0d643a580b7121a0c2c66780bf868e24da05bc97306b218440d990e91022389439785b902fa120c0cd8ecb2062025484d8de112ca00a42548107016e13144b68475225602fc20d896a86f71dcc49b428d81560a342438e4b098212ac27484ff0e0a1b0c37c811111b6141c1b182a906f61a82243d0db090e130625584e909fe1be40888d7b11b219fc4744487a1b612ac27484ff0e0a1b0c37c869b0c02121c08886a4890f12ac27484ff0df6364c34d85eb090e0dcc2fa90db01363cf413584ab09d213fc37c81111af6007c2f584ab09d213fc37d872b0df2044447488df0c3611842608c7b0a0e031c1a3820d0be11a6e86d84ab09d213fc38286c30df2044434d86a5897e1a866bd88cc8d37436c28383472031141e6bd88d6851b02ac14685070d4225cc08a869b12a51a8672588e68a0f427486d88e6851b02ac241902b126e25cc3b6809b11ce141c4a9828d041a09bc300834705e5080630c82010bb10b860d382e10c120c7a34dc3530c12069c1b186b90d761ac4333872b0d410cd61b383350d751a1e13c88d48cff05a479b41a5a07e176a055c0ab0cfe02ac0d2884903de40f425584e909fe1c14361868706c60d4441f4687836618441ac8f65095613a427f87050d8640f41b1836705f6304a055c1a501561a1c0b184af0d351a1e0b181ef06b22ed43438bb08cc314a42e041a58d4a198436284ab09d213fc37d872b0cce1be43588115034a212c17c883e897f0c2c81b448986a2197217cc1a709220d4417c86090639069625584e909fe1c1436181a502d206e61ac861103663d941ac8611036643a441e8837068e028c37a82bb04fa06e41b1836705f6325a0dcc01f0552433441741a59c4a16e44258703095613a427f86fb1b26122429f83730e56199c37c86df022a393c0dc81bb0c3a031c01c84bf034a16842d280d30c9236dc1bb8fe11086175c42246c59092198625781630cc21a6e34d8177061a360c4a9466182c612bc34d866112e51ade0828d6e8cc312bc3348163061a063c35b86611c5a168433386bd03720d9c0638949126e40ac1a390108d6f058c25784e9031e1984211c6670e56108a1f3c4f307cd1a96055867f904a068c1aa867e8d4705a429c46a185c20c72055c0ab02c612bc473869b9ae21c5c37e4695929217b44b9468786ba2eb2342d0dd107919fe73d88488cdb116c2ed4663861a198c0c746658bd62b3a32fc5a50bb11976868833c80d3040403444c3834e130a32dc1a7037919661ac874a8c873ecc7e190ae8be30a6c13e8f428b4705840dc42b589de069c30483511c6e01bc35c86bb0d62199c395833d063a3c5c6dd861d056a161405885a30be101ce232807281c7038c6f24635803e3992319c0f3025918c62d2845f0cd916be04e90428357049c280416d82da138c4ae83510c1e06ac72585ae8c5f138c78a451581420fe20d5c16d0b5e061c28a81ab11c9183e3fc85a78b4e3c520d5c351093e06aa28ac60f0596069c271831711ee26c48378eb502f2182433981110cca145433386b30df206f419e8501006a02c485784670e3d183e307849b11da127c4c2460f91ee25f45b789b08bcf1324269841a8baf11ac20e45bb813a359a2dbcfe505e116ce0918c208b5f05b442380b512b905b60b6889a82eb17747138eb082db25440b681750b5d16c604a82648b5f138c4ae85af0ff22394842817d06b21d2c78a82ad01e61c1432b812e8b5f436c4724571860a1c020bac17502d9127676686c08773152c3c5417582ea068c271895d06aa19c47248af112161fe449a837b9d96083489041ab8346138c33881c107723924088892d0df2140478a84fb08a21fe44dd8e8b138505d64ae90dd128d05b60ba884712a205b444d40dd81ba396a0b6cd710e0a1b0c37e8e2d02da06cc0bb84b306b22574186819106ce01ac3088f65055224d47f5890a835301ac2b7825904da242a0b6c17709660b2c1bd87550eae2324457887720820c341aa865f0df2371c0c88679022200bc0d481ab20ca05b40288daa877324046bd89b086f735c437c811111ca35ec4ae432d894e3a5a0c5c409054905d644d88471ae21bf4716910d128d05c61ac86110366129c25191191d2d01ce81786bf0caa1af471682ad00e60ee471d818b02620cb42b8817102ea057c1bd449b860a0d447b18e37093a126c6bb86b88b4f) (q (ReplayFast.packedGroup 6 0x3fb42f584930372219a039c4ef06ce1e8c3d0899310b60c340398403132110ae05f87fa884743f469740cf825a022405f87f90cda05b406784e30e261bec333865b037a110c4ca428380c610ec18141dd88f60e1c2788d9b1d2104b604480bf0846077423d80bf0cb2389407985b9085610b40be84a908760a0c06782ad02590ad622382b51e550a0e276845b0a021be437d86df0db21cac7958283102510b61f486591c4a3cbc0df81ef08b6416460b82fb187510ae05f865901e6389423d842d02fa12a41cb843b0ff613b4156845f06ce10ac4e2442d817e0fa432c8e251e5e07bc3fd82ad08be309a0eec42308f606cc32c83590c22389407990e90b7210b40ee817d0e5e12a41cb843b0ace37846cf84871626176478a84670df21b7c21789668bb326fc22a842f0dce1b0c49e902f07fe0c144c141dd885a19640f781dd162625ac42185b1861a1c021c2c385092907761ac8d79030606cc30890e91c4a1d240ee442d9c4a16e41ac81b30c2243a432c80f308f610b40be872f09520e5c21d85671bc2121c589880f101a168e2288f0d0a01121e2788724885b0d640d9861121d2389432c81ef1af205bc0c1842d090e1ce40ee87c2890f44143fb90fd0fe110b61ac8d79030606cc30890e91c4a203c3a181dd870e13c40ee8b0b21d5108e3fc8695162625a406782ad06ce271c319865886cf033c221866a85cb132c710420986a2082215aceb90a0106a622d85010df61b643958282817f02fc17281a908460d2458982b506ce10b422d83db0a021db40f286fb0db21cac1419049184510b64a7849b12890d9e424876d0b62121c1b386bb12d625cc3958f2712a50ad621682b51ae21bec2d1852f8db21cac33286ca885b06e46b886fd1c5a443405a89748847392c5898423085a0f6c7258842885b392c42444238bfa108c216852f0b4702d44aa452f9ae21bec39586d90d9510b605a894e884706e415ac973061a254c7938e451c6d06e64c982b5138102fe0d482e51626436c05f81b910921a841edc45b0a021bec36c872b10960a0e56785eb0d8906e60dc8d710df61cac10083db0bd62b3c14143db9ae21bec39586d90d960a0e6b886fd1c5a44344a542019ae21bf4716910d128906e671285b912d606e4815848706ce1aec35f86670e561c54100856f0c0617ac56789728403197c2ee85d9130e0fcc2d141b9962625ac308835903663d9471285b921d206e47fa85f30bf21804136809f061a080462d87b720d908062d2830d07b60a0c6bf8f70837325cc4b585a5040218441ac81b31eca38942dc90e916260c341ed8e971afe1b3c0c185230a5214bc6eb90050b823db40dc827b065241d474141b987ca06e21edc5a501e604144b683db089210b44a486e102c2108a367c61106b235fc16280a307f20a3c14146a7887e009a141c7a5195508067128359069a1bd405186c91dea16641418d7f00220b1424a851d1b0a3a541c841b9853e083c74140bf96260b2c05f82010d42436c22d85010e0a1b0c0dc46a1a1b6210a100c3591c4a16e42fe861103663d9435082011ae21c1436186fb0e561b64353890f0d97116c362c5a507ee0dcc24a42018d4235c437f87151e22180c7f9856f040210e449c46a18d4235c438286c30d4e2422350cf111fe624cc100c347041a3114132813f054902fe2fe90db12e621241ac896b017e40ac18683670d7e1c5435d872b1c4a16e42d28200817f3c447f9830d0b4a02fc68f4383870612520d4c2e5011206a44b4866d1c961a846b886fb0e5625c479389508d4321a424888588cdb02244b741a99c4a16e4308835921b606cc4b4896f1eca25c40d48846865b169433641a99ae21bfc38a87050d861bf471684b3061a05dc1b38191035210e2172ce4b05ca0fa419686a1109243f441f849b10791a962f584928d430fa419690fd0d42063e6b886fd1c5a12cc0c78161016a24fa350c3e9065a43f41a486a1061a2f8a351c5a916191a860b08977056a261a345c46f21290cb60448660856b022418682b485cb0d64196808905ca1a2c34dc0e501fa0f8c13d8d908d171a2c34ac3e90cc11a2e23d8e2506b20cb40d984f10b2a17042b384a90c22009c87483891d050cb6082832d0d6d0b961f4808905ca19860b6896e85cb389430881b308f613c426c85951dea170437a83f90ac20d3417286028cbb43d40f581988beb13440f145f1803e00a2188c3111e6116de737848a8b6313dc3b6902a86ff122420e841f06fe3a62283c4a90d164322260c30b13b5128633983358d660cd2244c5ab1f0510366bf82c487ff0d1c37a43f986b206cc1a24375982630a41238afa85ff0ffc20684d885fb006c0bd8ee485f3120c35142f596964102146c1ff03f20bc2097c5230cc102de15488cc8157031c2d085b6811302dc14680ab011207ac26084ab09d213fc37c8111025e025446d85a6825f43b425584e909fe1be40888d7b0e0a1b0c04a86fb0cce1bf427a84790e02169c25f82ff05fa1a8400f88e90ec612848258375072e235c4708347041a289c24484a8812b35ec3ea4089816e0a340558089012a0bd4097409582fa12ac27484ff0e0a195c1ac874b01e604bc1568094825f1fc433f87fc811302ac05b828d011212ac27484ff0df21ac437d86670e561c14361812f05eb05f425584e909fe1bf423c84f50e02) (ReplayFast.packedGroup 6 0x3aba32dc39b21590b5616a8b728c87065425446338b32367c7fc82868c370a9c44940d99d06078a06ac0bd03b2044a001c0d5000603622fcc02d00f5177600089e88bb31764570811915d5176608e812316b116f60918b88801f0294871800e8b632afc55a84851421166e2cd8b3b04aa34722cdc25904ae2caa0eec1dd18990e461d383908b2f0e9c1d68ead1a91042e08a810a8b2b050c62645718ac21cc2260c057098114a61e784be84c3016c13084e88a4f03ec21285c08a2b0d5434844f780623c8410044ed8792370a274c04102823eda261c00700f5077e01c83f503be36e406c44c18276029212ec25d1f2912fe2b082631ccd127624e8644896f02bc08b80d0895f12bc88b449d9b7e1bba24dc4371b3d041e08382ad0556249a083c107101111f644983511121110e44982ad0f9110b62cd90a4885726dc4dc8459137d108e2c980c31c160a1a1fcd0e712410f6e47985a511f50ef60618b4886f713c47a4436780de256a1b1c3df21dd0d7e037894c84d7366c135433d80de257218cc06f12c10c46037894085fb01bc4af42f780de2372172c06f10810b5658d8117172d0a161de84a884d73c641a0421d8092449a10ac5fb1e21082630883f8840300c417b41df87ea0c620eec13916a106e627486dc835701246e84097a0ae025a0d4c5231ec1063e57290e5023a2b720aac1b303bd04b6249847c819f088415140bf9bca077205bcda120e502560aa87f881131cac352861a80df022403780b7025a02fc0678095031e06ac6bd90dd098204443f486f90a2a1d74400418f825a01bc104409591ce0254271857111b1025603e88e709c61f943eb818f09361f7c3ec81a90df2044404a41a989e21cec39e847b0a021d7422887dd0fc2405433b9096817f06a405f81b90357138c0d18d7b0ce6199c0de81110df206ac84e41b986aa437472987c0817f02fc0d4c8e70352138c0dc8571104d06e627185b083531eec18887d682ab363c0b6412d80de02dc0f580890372033c064c5fd21fa320c064819e816f01bc096815504020cf405b81a921ba252a0d4c18f21ba25142018d7b20ce250a0d2c1790962118436d418f89c606a205bc8e911b202dc1a4835b11b6085205bc8d904d6063c10e80b7013a11b43008b4e816f0dec2fc85f30bd602dc76d86010b720a140d288e0850b11ac3b28ee90ebe1dac18284610ae634b210ec2d5092623820c7c26b016e236427182850bd60874172834f06c61aec3958acf0806063a172c5eb09c63b6c30085b91dfa063c0d2c5a508b60694567421d91b209ac14285f30bd6009c03e847b06ce0d3c76d835f09e2087417285270ace12a40bd817f1ee20bf41a683891bca00a413d838e85fb05fc19f83891bc90b962e08d9f0b1a0bf4172834c86bf138c0c789b51d9e2b3a172c0e5053d0a1627182d5031e123c3018367069e3b6c2b082e484d7236404d835f08460a141bd85f90be63b6c30085bd0b7e09ac7cd83da8847026c46c84e30afe40541ed834f0846165c1eb84450a021c1436190d28847026c13643db80fa3d4c13642fd86763ca41a0428586be026c142860104d50a1646c8367069e3b6c1af809b0c02408c23d82fd1ee211ec17e8027013618946cf838f099606dc142802904da05fc71c435f8c0615e404d8493092a3b2c118835e85cb11ec17e82e51db60dee1a7836791be434c6ee875c85cb18942e08d9f0a520b14172838e831f23fc0c788d0867b01bc0aa820991ce43744a44201825a055403782090402398434242d589c60cf2100c20911d208042f5882509c63b5446c4201904a35c437d86d90e561b2c2498200841302fc4734155825a01bc0aa81b9041217f487e82d486bf37ec6e18264867b116c28086fb0db21cac36242d58346138c1aa8d7b0ce2392408886f90a021d7422d89631bf62422104c8e90bfa138c87e8c831c42180c066817b02fe082462f88db06b60b5434380b706163342104c5491fce15bc26584c906da0824263836d067a02dc76e836309621b0470d850108b611443b788fd11fe1eb47448e94867b317c16acdfb1b863c2a104c34f21d218a44708ee90b72116c47184b7087106e6096806f02aa06e473084e307b643f442141b9837223a41048829092243f441642099ae21bec39586d90bfa1b2c87e88e0837323a42fe8fe7222a180c104882509c612cc0dc85611db60d3c05b8edc8413180c88a8579104a06e66b886fb05ca1cac36c86cb0ec60774470418f88a2127425f4155825a055405f85fd21fa320c066860302de05fc62f81a306aa19bc1bd902a817f02fc424415580de239a096c08900de033e330897112de239422d90630d1d02fe18689da816b428c6bf406f825a033c05f806f016a05f40668155019a138c0c784e30e020c1449f41558fe6126c3f840b589c602d40aa818f86a2169a0aac155031e20fa0aac4e321fa16c427183db10ad02d63f980b5093605542fe87c082ab1fcc27180b509260f6c3e1407382aa1652037c42b011201cc4b9818700de254a066c5fd0846320a064cc5f0c0501be1a88609034e13bc15684c300de0d8c06480cd0d721aec35886670e560cf418e8e690c861872039c42b017e13dc039899710d6069c1a8830d02ee0d7c35c86bb0d7a1aac3338e2d1cb2082471d89c1130e0b544de407389de02241b3807306a2))))) (q (q (q (ReplayFast.packedGroup 6 0x389c80b80710ada0e740d2c4ab1339055e00081f102ae0d2c03681590c0207d40f885610596069410b866503fe1d04284858302de05ec01480ad11ba25342708609035a071433981110d661cac37c831d0636384c30e8d750bc21aa20d2c1f1034a23744a68609035a0bc43a082b102de1b72102c98f0e720d5c0fa41ff84320b8c6eb853082af0d2c036815900020d6c7e481f10c52423c30084c9099e134c26b81f521ee09e40d2829304320b8c10b8289052a37042108e2702ae0a440bf8029018a03fc4cd84711a4a32cc11e8cea834b411c0d241f59166263c39c8eb509c6068c0888e7b0df226c428090fd08b626a20d2c1f5114e23bc0d2898883eb18240fa81ad06361ad470d8aed044907d643988f1066a118437d8f5081970d5c06541759cf61ea20acc159126105ce45987391362068c68341598e920c5c000835b02b20c5c03682330002061c165834b03d6083406481f1186e302418a86ad0cfa3dec103820516d6313c1ca8c5282b301b418b809b0696083413782650af2407c87a40cb89423ad2000c001019502ae0ff81fd04121e72000c95f00da05640ba896102fa03340558e4b112613742558317069605f40b9815f1f92066c0cc83c70c86410418b848108fe0b240d386fb0cce06f40008a4e82e7069c255815f0c120d3c0be90831dfe31ec37c80c70d620c740b982710b420a7c0cd8199042e19940ea800f014a00043358a8282eb25840ac806d02fa033405583170696392c449806d02ea07ec22284ab02be15ec26e84f508f203340cd81991ed60f1c32184c5099a1c943008ff31aea07d437c86fb0daa199c1f58e6907f22a020fdc1a70956057c26e84f508f2033477f8c7b0df2031c36a81730b420fb40cd8199079e3dac1e3841d0c860fe45414175834e12ac0af860909ba13d423c80cd21063bfc63d86f90df61bf406386b10daa199c3698e6902e616841f6819b1fca01ac7b58ffb0ade17ac24282f1077619944cc86770c510566036817d019a02ac3b6815912c20d3c18b834b041a12ac0af857f210605cc2d08609062e0d2c4498eff0df21ac40d381fb18f505664b0806d042a1db4397817d019a02ac25583170696057c2b785790afe420c77f86ff0e2a05643a8844302e9057e30185eb1ff505660d3860902fa43e43b6820d09563f4c8418eff18f61be406386b11d9605cc2d0829f1fca37fc0fe8f091b3102ae4d788af034e392c04a407189c20bd2036c95f00da01c4432881b10561d5c0d18eb506ae19cc73d872b10c23c9c87e885e80e301b403888b30e72394c1ab815e80e3224c03680ab00e212cc82086fb0e56138430482b70c3a43f410983da80db01b43ab806d02be01b40558071800a13844538d7102b201c437d85fd080612544c5837308b60a362d283f680db2104036874f04e717f4301415f800a263a0acc91717b62632036c06d019700144a64071922e09cc4c4406d90820c5c1a580ab059612cc14687b30e7e24a43d788b30e1a05dc27181a71ae2058c0af81590df61bf44d886671c5a17f487e8e21092a06f403881911352131c405806d00ee116c065862b13421c6c71183c90e7634c4552905b0c1617ba146c28d11260ade2598d710df6199c329428d912617f430484e11ae23c1415b86fb018e1cac30e85a121fa388424a84c706da1524146845d069e189419a82e30512370c6eb859f0aee14c222ec54906da11ec31485610b6a36841e4838509663a0c7af8d9f1b2203f422e465383ee194a30fc01f0c3d1d5e00288548ca7194c0b6474f8e9e224a055c0ab12bd194e0d386528eab007c71340ab9262224c4b08347129a02ac420874f834e35c437d86671d8e2572055c347129a17f46fd820d034e1824271874f0df21bec35886670e563c5c055861c8e9f35c482084b110b91d261a3894c88bb256422e86ba88a713ac22946d58c12069c36a4743861e40a239fc30f12510c36186830510311cf603782ae8e77231c03789ac8e7323ec037887a8e6f334469485d11a4d1cc618789208e5b01bc448472588320a6420d472191ee01bc43b471f8fb601bc3e240dd81ba10722d9cafd0b662d9a38ec30304110a9e03782a68e2f0d1c389c06f11151c2e1b983f78db21cac1fb470980de225a383c06f10dd1c06090812715b51bc60928b568ddf01bc44f46eb80de205a362c06f10f91a9e03788948a730ecc7dd820086e307040f442f986e21d62099c1331e89059629c82f902ca205a313c6270d890b060a982c0885726d4215437180de1eaa1b7c36f06e21a9a373c06f13551b8600982c08dbb3ce40e245dd8bba29fa36dc23d04823472367c25f1f91166e0328f0a84b7166c6718ccf04b62c6a365c25f079e010c7fb45d983d2313216ac5d905a903a605c828b01d11b1626c83330182361a35fc3a708ed1af62b0849a8d771fd403787c88d57016439646a180863ffa34ac13f18991a1e02985f88983010c29483cf08ea029426083a28d0b1324384467789923a92338c17d03c519be4af866d80de2272335c475074611da332c54b0b6908e639f8a9e846f08dc8888ca4846f08dc11c8e6b18f908de5838237165515d62ba8c79059e2f022bac2cd05b22f72123c247190e2c1c12d8c7c848f091c12782511675091e2ba8d1c809f013c332823b048e2c1a332cc87167608e4657465f8b32) (q (ReplayFast.packedGroup 6 0x33cc67c85c519f5058e0b185cf0b9233f20b1c16319e90c3e5e285cd0ba635aa186c5cb0baa35a2040c08117610c0e0a2813906de3d1a17ac4b309622072179c4b50e85057e07284f102bd0bc680b879885df1a8c15242ed9bd23d5c7ff8e1c85d311a41b142e585d212b20d4c26703523fba170c3bd050d09ae6cd8de500520cfc15f826a85772a2c83942b38dc23d02142c4d50996106c14b84188317101c0c541f7836e00840fb4025804a00640088021042509f622884670f9d09c62e785d319c5084e82b900083f717dc7f341db88b610e4582868e8377116c2d2868f0df61cac30c85eb0e1612520d2cc03059e30120c6c6a51ff5057e1be848f0d1611bc2f9837e815744bc314409780021392040c2db1755005e0af81b3012e045400b817d010201bc0c68fdb0cb202ac7128da301e616e41cb8de10876159c243806f08ce18bc37c86df085e26b431889a2831b025c0af8017022a1964040806f01560634712817d1fb6000440880a30dea1b2415d81a502123ba410b81ba834b0c0c02b819a812f005c040809706be05f4271806f21b619647128da301e616e421d83970b46201a04bc01702fa0204037835f1fb60d6486d86590c2206943fc880b0cfe1ffc00088110d92025c0cd41a580de069400b808106be05f42718fdb21b619640558e250ff2202c401908301e616e46f084ff0cd212a437c87ff08fe1b7c71888071dd20ee40ddc5fb045d069e0b48456832305f40f281da831b01bc4ae89410cfe25820afc06f01022532067c5fd190643f46e1822e819b116c22884031345020613e815f019a069c18b801702fa138c0378225031a363c040809508063ff4239897b13521824159862f08ce24c437c86fb1a161ac433382c30bca0c7c0de851d200a37ec1c28271018e033a040c0cd02be063418b8225002e05f403784ab032226042338ffb0bd637ec48982ab14fe02041428ce0831b069c00b817d00de1ffc4058191012a100c7fe8805031a201a0afc0cd09c601bc84185010df61cac33386f90d62069c0fd8d8f062e089427185010dfa1b4c37d872b002e05f4037819b00d6057c6d18397037617ac6dd89a1135212c41da83730e8d06ee249821312f5057e27185010df6199c0d381bb0dfa1b4c03781a5012a05a44c089791ff6057c2428e6c83f701bc3ff880b05660b82066c2e5034e005c0be80cd012a40c403787f5002e05f4037846703f62582172c01702fa033418b82ed0bd601bc2719083034a13f437d872b05c90bb60cd822f0c06098c0cd822f04f2010c052801b059211fc87142e59b762582140c4fb08c215cc830427d9c96005a0b1c5c319ed005e00b816305c907de13d850c837311ec14040b5816a447a0c8c1690671058e25981631ae10636229849703ed058e37e8e2d1e05005e00b8310804f11b4393401785d60bbc00086f504f6028c15d861103660d647b2831700de02ac172801703de19647128e3300be0c0c141816f094a10dc01382f10bfa12541b68e8307163ba2013cd710dfa38b437d8d93096601bc0b181b91e1e06341b9806b07a6420c82c82fb182d005e17782eb00021bd413e80a3057618440d983591eca0c5c03780ab05ca0bcc17680170322258200bc20d219a099400b8027028a04e4163419180de38942dc81910bfa35c437f871521fa0c34490419182ee35c437f87150dfa38b4259806f061e064487e8959065a096421c42ed85d60bbc172831700de02ac30881b306b23d9400080a305761bd413e8e2505da25740bb8d710dfa38b425981630e1a06340358feb1ae23c3c24585eb0b721bfc38a806f05ea1cc4186ce7f08710bd6037877d1ae21bec6c981b906e603942db85610b8212242eb42f3862e01bc055861103660d6400086f51c4a38cc79f84a5020a367c01385611cca16dc17885fd21fa0e14238899b18910bc61f383e902d902de2a480b685df01bc172894d05d601bc4b081a71ae21bec39586f90d62138c3048f051b76031c2f5861d0b423f9413c42ed80de05dc4d8848b1e1e17ac158873e85d701bc49842e98bd608ba0b2c48302c90b8e1b78f4a858f0dbc7a642b780de0c3215ac02d096d035602f80d48563000480c427980020bba117c00105e508a600082ec844f00041a6422580020d2207bc0010e6903d607a80f6842b02146d942138596089a102c00105d501ce25d822e8017002c03941ff89be0ad20fac3f506d506b67f38b9882eb41e427d41739f5e08a40c18e9682b312ac259882082af23e403788788197132c72040058632227a000c0050cda0002002c0010e2600040378005113e0d1c0378707093e2242002c00100de00140be80cd1c96032c1a583591d2e03cc0cd806b0f8e22346ba82ad08ce3c02065c347000a0004037817d019a392c06588a90fa623241a884dd0b4d032e270834702fa0334037847d1c96110c76e84ab0c1d001600080050e2e0d2a038c2c7103d00161a3800100de2244000806f113e0014000406da156205a002d0ab0dd500064af8005000201b40fc87b10ece1e74065875080db01b4000815700e207ac0648159131e1ce4405817906ae119c0b941598002055c038815903d609e41ad81f1215230920abc36d0f3e1bb43b48c8306ae05d2038c1590002055c30185eb0bf617f4174820504f20d6c0388fb10f3101c631484cf0c0a) (ReplayFast.packedGroup 6 0x5e408b830506c21ae438884b10d82386c34884bb0a023824088906501e601bc45c845b08a225a46c588c2822f000418840dd8a262d6c08b8b7680d30fb403485f081471894051820f0cde005c0fc80dd113211ac08282c681bb03740fc80a3041e18d40f2820d046603943378017022a0fa4212812f018605d46bf82c516fe2e6c6808be5000602bc01a81510c8a07cc653856904be10e439b41758cde005c051820d03f2083c31a81e50186037411980e5022a0fa409c813d037e2dfc5968d25194e000c226902d0d0d037633780dd08a207e4051820f0cde005c0ba40dd83f219bc00b80a3041e03740bac47d0366121c06c8105113103760fc866f002e028c107863503ca0bd4106807d01ca16e423e80c30366121c0c88f6507da0364281821501e604f437c826d083a2a9c36f8e311b422252061c2b710360c2445140a381ca07e406181b306b2121c0ba8191083a11ac09782810512028c06e84a1042e0362140c46b025e0d641ff820906fe04f42504191852a2cc437a417586b218440d981f9009637a406c809707fe04041ab40c38cde005c449866f002e227c3378017044a03940ba82a10b320a1c43e80191f2619bc27081f9002e089407282a10b320a1c0d880110042064417a80c31efe16e41548281112a11bc319910f083a052c0a48561098a41041a5870503a61b0c23e8c9919da09141b241758cde005c2dc85a1092e079424584ad111221fc44184e10c1205d2256c893113e138415482811129125e2d0866f03f2125c00b8890892f005c17a907d113d0bd624b82f489433a5c6bf84a7058a1adc09740dd81fa0404312862103f21bd45988d9f0ace037424fc5f107da120425440dd820207e4009804b042e037409e8db0892f057c0ac431b861e231422788ba861f118422888b6861b0c6c18685d1061d123e0d8908685d7090c64b401f803e0baa245c5af05d5057e0af82ea85df0bbc175426b84d60baa142c28505d5122678f82ea88af115c175418b83160baa0fbc1f705d5009601282ea8427084c17542b185620baa243c69b05d510e621c82ea87ff0ffc1754483a0860baa1dac3b505d511e62d482ea852b0a541754297852e0baa107c20f05d5085e10b82ea85270a4c175428b85160baa073c0e705d50a2614482ea84ff09fc17540df81be0baa106c20d05d50a9615282ea853f0a7c17544718b560baa108c21105d5086610c82ea85370a6c17540db81b60baa070c0e105d509ee13d82ea81cb0394175445d9ee20b1428e85230b02180a19ac5990599007e00f833482bf007c0af426b803e09aa0c8c01f0321115e00f90be8213007c0844213803e084a0d6c01f0359114e00f90fe81b3007c06c40bf803e02fa21cc01f0911085600f821487f3007c7a343f7803e3a221f6c01f1d050fae00f90d887b7007c30943b5803e3db21c2c01f1bc90c9e00f8d96864b007c7744303803e3852169c01f1b310b3600f8530853340e446040dd803e0372147c6290862361213ac3070ab5089e479806f10e900a600f84a500be37946d3802881c7266c4cf844f1355013600f80e30a9a0134113829506d617cc13a858d0a6215842b482678f32099c18f427581c6013413a8225064a0c9c23d8227052a1804178828f0e8e40247f7831e851f11ec387848d201d09d676d822481ef007c25490ff03a23642071c04d044e0a541128525092612542a78ff2809b089c147822500020dac02680e306b2398c10490db02fa0f6c3a5819b0c0638941c68a8b1bc2190a071c04d000201f41138295044a0dac071832106560f6c30186290a8a3dbc07b81a983d6020604081a905b214f20d4cc4305be301207bc01f0ac216342a28531071a16ec13a819a81c7007c0268227052a0a3c112800106d6071c07b86150a4640140d281eb03520e3c0d081b7036a180471f826f033642d40b7817f0f32038c1c28881077a145443641a9844e0a540e380f70002185480283e90c0206a213ac17f0769069614c82d3034901361138295000201340f48275053208b416982b718090a665d78bb1059a2eaa13ac227052a0894000832107b603aa026c227052a0a3c112800104120f6c0268275056e310c60282df010109d61168080809b089c14782250412000403e829505320dac0f783591c4a007c2c681b30c0615142b090f1071a14c4387869b057e09d42c080a90052024c0264275803e06cc181804d04ca09d406c40eb83d2020411680eb05be0b64621408181022eea1c2c06f070a249c49281a7123d0f6e2a68e9c835300041a781a905e20e141de888511023824443438580de0e1449342f184660bc21dec305060e22021dac70f0ac215140978f0b1c86160420587268717420c84f8808870b01bc0b68fdd119d0dfe0d782c504110dbe1b7837f1a0a0b5c69c437f86de0b741678d1686df2ffc5ef82d117d501fe03f836f08a21154407436f80fe203423389be86db35d471784ae86d71e1c037874c86c7404c175429d853a0baa1afc5191ea90d5e00f81fd1e110c46188888e86a30eac5a242a185420baa151c2a305d70bac445434d9d3637c2186c30d061d0d2e1e084a8819b03341a4c33f08920d1e37388c4867f269c03788be819b1144066845b00de22f219cc45108b6259a19ac1fd1e310cb6467806f10d90c7e3628906863b005c337431b82c6))) (q (ReplayFast.packedGroup 6 0x48401a804d06de0a2429985850162000485381e10efe336c695812301a60fa41f984ed0f01078601a80b10002429c08b82d71986340c5928de9024608cc0efc0d100de3732090c1210ee9071e0e3811682e3045c0f4808081d714742a5854703be000408b81c70586424416281e10a8a0ca414f81530a92125407584f9033503ae08b81c706520a7c0009091002600841b5811701ca03ac279817108a507862a581170a8e071c0a980131db615f42bd800f033612a40f68de103c1077e08b80010a4a0b0c0e3419781c20ffa0b5c16b05ba0b3c666416b97b20b445e6412182422df41678b8082430b7416b8b7a820f0c8476d40c1818236a2077c0071f7103b60fc81fd053902d605a820881d307ac25789268067354c0198d4881af17cc19240698aea409a02dcb1b05d6333a023c5990b1a0a7201ec03d01d237a423d804701d200f423d8ebb09a2133c26684c501ae1024072805b1ed601a40f78a2b1406272c5108a250252062412a87bc80d300f423d805b1ed603a406b8ebb01ca37a400084a5033a041c0f5405b807a035c145847b1d7607e4240845701ca10242ab84d1094a1e3c3a2805b011603b4077806903cd03be26884cf099a13145158a210ba628ba06bc03d08f63aec26684c5221e082c20f83cb094a066c06b40ed8946077a074c03d08f6155c23f820d0bfe37ea06bc1ef08f600f475d84a307ae101c1dc40698c4a078a023c39500d100f601e8121008d00f60238001074e07e407780e901da035c3a2829702d60f3c5088ab513f22aec55b803d0a763e441f78eed0d2505ae14b816a81d3011c074806881df03bc251860107a903be02380ef0243000453f40ef81ae011c00085b101de04840a18a26824307e424084a3032e0f4a077c47b0ff2011c23d820d024103a607480ee83bf15b47e84197810e0ed2090c2ab055a249206bc04700d300042ee404783f2011c03480430946429c1e881210512077c076804d0446134426784cd08fe12041128197011617c406280d700120b141a240d7809a035a0efc4d1099a1204043813b018a17c20cbc1ef01ad04860348043032e02840904197894601a485383d1144e05140f740698472013408b8069032e128c1ea8047074e15fc13a81970b66077a11cc4a307aa18040348197047101a625183d50c0212940cd8069047311ec2d8823909690886154889280d3128c1ea83d3008e01341448069022e0e9c252819b03de045413a81df88f6283c4f38aab154608b403781de80d307e426884cd0902128c252820f04be066c0f481ef00d204f406240d793c628bc51483f501ad011e02384a304420f542bf8e848443429c11082112142180a1dcca2f144217445164221808e04861dc822081af11ec4f18a291466280c05880d681d3125c26684c5024210840fc847f0872106423783a7094612940cc857701d20f5224bc41908de07ac26684c50242108423f804d08f6125c30a8a7f088601bc00b89b312fe3b8c4d7449783d6083408342a7802e110a090c1f90902129422b907f0241041e53f82a7020e125c00b82ab11010486149841908de07bc51340e983de28a41f481f9024228b45018535007a0ddc3638dbf096e0a5c0748745145e03b47c889ec896f13342628421009a289a20cc4cd098a106414b841a896b21840378820895b116c23387cc87b7147c1884109835e0424193427d87b609f422a88c4888f35e43c883ec87b709f43e8437f888e39ca1a6c4df21a90cd61b583da85e70d641bf421b84360a6a0bbc17705e50ade0fe83348243098c260401580220054009834c8237015c1ab40dd856e03745a98127171d037609090b08057037401584ad02362ba21ffc20f0549037606e83fe895f005c4404343870a0d0a256c4ad0a2600aa256c5130e01121e0f48486866b158419a44979012005c3e5448580de3762044c4e101110e3e0d184e315c6045a1b2c001090a0d941c790ed1ee10d961b288930cde17ac42081170ea605846b890550e710e3e3008485009a125c144820f095a3b5c3ad836b044a18941c2838e895b045c2508365112605844204487822e121c11684a1976e2ee42e88bac892f12140d28116890f045c037815110f220546e48720890b07ac0f4809b009a0004112860104da09bc2aa90a10c5a045c2b48edb064212142438cd719920b3c5ea4487890e122c1678bd70b862f4a245ccd50b863362243cccb0b86331a242c4850b8e17445fd8d13059e34d2242cd33090a0b3c5fc85cb17f9121668885cb1a290d960378364814f0e9c053444d8eaa18a2212c01900ce114a08fc12301a1046e090811b15bd037608f80dc87ff2d6c09486f087173c846b6428187160544140815686cb0544437436190da0544440404d809a045a0f6c11703da02021a5ce070461035e01c8905090a1b44326866101ad0b6e62b8c3b05b6302a184c40b162d0b7e16f8bc319220b7463f42df85be2fdc16d8be885bf0b6416f8d3085eb1e9c09d8b02856f309c5b6811917210a56267909106890a0623384610fb908564698151124d0646071806f063505d63f18151101101c6038868e82a319b41aa8117060a05e41b086c11c361a4425d81a10a02054400081170e2212c403e806f1e2a116c2288175063606e445a4175800201f4037836b02ea1f3c0af80cc82eb06e444b415186aa) (q (ReplayFast.packedGroup 6 0x2d0c6ad83b11ac1028e0518b4107663572051c3ad06a1025615c85f0811308ec64f407f950e432c54285c31511017e1388d4d0ba23382026cce51aa6172c6ab40158002308a009c5cf0baa3392007c22f07b60006007801503d2004c08b804d0002128402f9107185d017e02f82dd00e1017e62e85d118c10006000801506c900d61438d871e45000603f805f002a003c009800103d200d460686a10f3611ec80b407f80be17ac0268015001e004c243405f802a003c009805f02e101c661e85d1187d017e0f480011bd2013408b849500be30bc8838bac80bf07a403f8bb70ba22ee201ac21506c20cb40a8838f1061005601a8015063a003c000836b0026089403e83591c4a3a5c6bf8f3f0186060c1da805f028a01c47c9879b063d01c61ac8e97094e129479f804d00020dac0388209053e1034107828f01ed01c61ac81b305123d94134405f809a004c62d4035802a19641124015863a003c0008013006a07440c08183002a08940618e2500be38943018c3b1ee210dc38e405f837e00041b580fd020a04bc179828905ea02a418f4015806a0c74007801300be07640eb81d1094a05bc000836b044a01f4712804d00e2005408280890635005622287d104fa117c2328109067e005445d4071809a0dac08b846700e20f9c04a87b90ff21ba43e94095888a041431a8015061d01c60388105025901c613e81b90959017e01a81d903a20c741b5801311620134222845b08a2119c3fa81050c6a038c00a89a2806b0c740078117000208940d98e251c6601340f7813d0272041401a805f0cde1bbc0ac90410df6364c40b81171d52226a02fc5b901e6003c009847b1b46420481d839709b613c41ec837300be232c04a88c480bf017c03882990a0101c6845807080bf1be436f889908a210ba01ace251c6607bc08285b901e6017c45988b1115a12cc27081ff09fe22ac37d80a31b2600d475485671b4622ba04ac6d7067d022607e822506d6129425381d107da024c1ea84830f5a0552007c00f063a02d2007c0b500de257c00980b501a601bc000807d011207840f5804d06d6045c2718467001e068c7ee8eb3012a363c07589590eb60e1c06b849281d7045c4918473060e30ea007c1eb00de1ce419686310cfe0aac113816d0712003c7d6810f171d003e23d82e9202e003c1ba408981120c6405a4089816a03ac0d1806f0026045c27780d305fa041c1b384510a021be437d86671da206f40b3815d02ea14bc0b289210ef61de404480f51d6d05d608b8fdd0679059605a84ef0a021bec0378001002611ec297895909e20bb4178412d86d606440af8338820f045c7ee84ef03460134037858712ba255c27d86fb0cce14bc0de8959018e0dea075c2f7016b224c0a8886f0cde392c075817d044a000403e83590cb218a46d18283087602d2075c893022e03ac3b6889b060a110c7e640eb844a224c08b83bd21b6186c7e6889a81a70d9430140a987f209a203fc117000208b4037806582ca226a02fc81b002e218a013c95f002e224a00fc0d31bd1004e013805f02a6007c2bf860100260894026833506520cac05484a506d60a7c075807f076a0214032826480ff045c0f5807e81d7045c07282ff03d60a0416d40a98652054c1b5817d03060a7c78583b508ae43ea02fc027003e15fc300801300020894190810700be3a5c6f09091095101fe140847705b5017e32e8170804f180400981c6803f08943008013022e007c2928eda803f180400980eb0c4a009c2da81b30002158400f82950152013402f8445041200041b5829f025a0ed422b874b0cb601fa096c36b00420afc6bf82cd006a35f202fc1b300020a541048117053e017c0a98f1b05bd017e1b58117076a115c3a58f2f05bd007e00f83291bad00d60828d9f025e0a7c09a82f2804f03ac02686010026045c0d485b500020dac0e3832921220a7c01382bf025e0ed4738817f02e1009e00082c502a61d040b840138002429c01a805f1bd231dc009812d0336067c0be82b3058a07ac190802708b904b6096800100be37a463b8013006a429c07582b3058a0c842918581004f009c6c2412d8002017c6f480350526013414490a701d6045c0f78601092a089408385b5074e09d42d98c1d16ce30fc61c8c430ff216142f681f480bf083c01a82930512000485380eb06d6077c2b086250c0215fc112832b00be42440f182bf025e10cc21b8431018a17c40bf812d01b2045c0f48147031e1fe43df871f0fea0db40ba41e3a1220dac19282c50036054c772405f83ce054c25384a500020dac162805f08a60f94097405f894e0dac0f1805f0be207b475e812e83db0a040f58c2718a20c0461d835d0fe9079e00090910952378474b81e3829200ac0f0c71f02a21fd20efc035020e08920b5c02d00f100d601a822481a715fc6e04035862e1804149804d05120004853811702420dbc29980b10b0a42e434986970d3236fc6db863f0c9618dc01a816b15ea2fb45e7802d0246378c0698be707d20fcc2768be882d7045c026836f051214cc2c28293024202c400090a702d607841688af304aa00b409181de83c31dfc016812301a60fa41f983f50f0213b45fa4035822e0a242998293024202c4026836f0002429c391803503c205ac16e82cf1652343412a8123031237a403c825f00a6328a0f0c1170526) (ReplayFast.packedGroup 6 0x468e4203800233a20ffc001192d07d60008c6e83db000467041e7800232b20f1c001170907860008ae083bf00045b441dd800232120ebc0011671071e0008c148383000465241bf80022c420dcc0011a3506ae0008b728353000458d419780022e920c8c001174106260008b588307000419d4175800232f20b8c001172905b60008c9282cb000465f415980022baa0aac001199d05460008b2a827f000468c413580022e5a034c00100d104ce0008ab2825b00046a6412b82f617c208ec001189103b600080e9081e0a72074c001053502ce0008c3480ab0004513404f9ed643f462f404d863a11f201fc611085900ce0008236805b0d6406c4013816600040168d5700262aec67280ed00662e8c08e8b3d189a00fc2948d5303de347c0ca8257055a03a4050843308e900fe0008ce500662e8c08c8b89053a02e4644811d167a004c796800119ca00cc5d18119171231340768013081235240f7803f1a3e061c5f782d90492080c15681350d0100ce000802d1aae03b400984371e5e11d41f483a70066322414e82a5009a1af41918409009e0152019c00101da33940168d5700660c8c59e828b0b7900ce00080ed002600b46ab8f2f054210245b18cb1086e0fa4095803302662cf2095c00101da004c0168d57086e11d455d83c3189a07ac0e884a881db00046a780b588ce19ba02ac7b51a910136000856916c6126c151402d8002339405a8001005a16e402a80ed1962097c02640ed800203b459e8ce5016604745d18155001200046a082fb1a3d015602a831e81db000401685b9027e0004095805701da0a842dc84e9009904ae00080ed005a3394009812b19621b2c2e58d52825700045d18cc10b1201542af8dde81db000409580ed196104ae000802d0b72004c365804c81db0004016828b171233942dc812b0d12191c0968ba3023202bc076813f84c60132096c001005a010c2dc801300ae01341318fb68257000468f805505f63e1c6a081dd174503b60008055005a004c3f5806f01a2000c01c83e91eea352202ac00119ca08cc02a8b3d1a3e095c11e8d531f4e32c202ac00102e23392016c001191201540c180ed005a2cf402b82a5000208cc2748d5304a2347a016c001005903b6000812d196201541528183191203b40008b191a92004c35d80c7088a03cc59e812b1eb619541f486ff0f6a1d74337412d8002339402a8013054a14ac00982a70cdd03b600082a519ca060c644905d082e03b203cc001053901560008ce5016a00045d18ce500aa2cf408e8c89049600c40288109025a061c03c863d0cfa03b2096c0011746339402a8b3d023a004c0c487be81db000410082071aa606ac6a440558002339402a80b58b9a353a02ac00102120a7405c8ce51746322400980b51962015411a8f850d1219f4103821d1a9102d600081090b72098402640b380261aea016c24f1a3d004e09f81510026099407680138002056409f823300262e8c0168d5702a232c47c3868d0ca2015408a80b5198202cc07d8427025905660008151196204fc119816c82a3000409f8ce5005a355c2e6804d1a9e097c0ac413f800200b4026800119ca04fc65881650002054459e8ce5005a355c2e68d4f028205b615280b5054105460008ce5047e0c7a09fc00119ca15947d586cf167a3224125831e825b16546a740ed8002054205ac00100262e8c02a8ce5005a355c7c3868d0c8219442e68d4f051605b40008b3d00262e8c08a8b89028e02bc5af80f9030e0dc2016c001005a32c405a86cf000202d40168cb119ca004c5d181151aa6055412e8b3d00a209640ba8b8902920a8473b846d08d6370c6a483b101da17e205ac00119ca3224152812d1aa60934626800100262e8c08a813f02862cf46a78051016904b6000802d19620a7415280e101ca39dc6448ce500262e8c08a8571167a014412581550286353c0c88fb91a9215243668ead1f92166c7fe402d800200b4626402f82a609e2016c001025a15840098ba300aa0454017814317120a840578599005a18ec3278526805b000401781431712051459e802d19ca08fc0098ba300aa045403c81899a3e06245f740ed8c7a1904323869f0e7a0ad2017c001025a15840768013005e052415282a1214e12fc2a5859907d618ca017c0011a9e04b40098ba319ca045409f8b3d047e03940c8819719120a2c660844b0c761ddc0178bee832f08fc02a803100f618ec31e8ddb0cfa14120c8c0010b2d04d63578314825b000462680011aa604b459e8ce5028a04d2096c00119ca004c5d1800d0d1a1944320824100aa04546268175171202bc5af80f9030e070409641758002050c09ac5d51a9d004e00081750002353c0aa81351712004c6a483f102722cf41d6841d054202f41528ce501da25ac4b1895908a217341ec82a912ce355c2a5890902063dfc2b08625032e09aa0c1c0011a9e173467240138002055409a82a1017a0a946a78ce501da012c2ab85cd0026355c6a985611efe367c312810304d505d609e8c4c82e3095468f416d828a31320b2c23d1a3d05662ca82a482ab000462641518d2a0a92096c0010bb1047e0008c4a822f000457f410f82fe1aac0cd410980020a92083c001054103de058802d023d03ae110887c81c700dc1c540d383d2142a05ac0310a7102a616482c504f6085c2f840a38146)))) (q (q (ReplayFast.packedGroup 6 0xaac02c8a210575060e0c180dd043e3064615823d187d060e10f80150ba6305c11e8c3a81bb08cc06e8b0f05a1037600a811f022e046c07490a700860bac2a2821f04660aac1b781830a5215842c680dd0f1a0c0c02b8167013a12a416681530be203f40c24183843e0dbc155811f022e046c074804305d608cc1b8813b02ba0c743c6818304ae148c1488153010617c4164855905850dc61b8823d1836173460b4371a0be310218ec11f022e046c074804305d608cc09d815d0f1a158c12b86ab21da0c742f883850dca421c7cf436f86de2872166c2eb0a8a15842c68dd70599046e08d8117043e071c11f80148237046c168c21f05a102e605c8f888237087c08d8a1d14420dbe11e8a248237047c1198043214e152c08d825721da1e3429186ab01520dba12bc233014d046e08f90a700860a2c0ae80dd0236095c0a9836f8c0209e212bc11f0a96047c11982ba814f1aac053421f823e08cc7e4411f802a02cc12b811e8307087c0c182f486c705dc1b1436d864a10f208ac3df0229063e0f8818f02910d9e2a9834486cb03d4254436381ae0d0a1b0c31905e5045618c843e814b0454052435d822a1afa1a4c1150691043608a810c83d704540f541ef822a07ba0a6c14d0d75052e0a586ba83f707ec35d41c383861aea049c0930d75027e04f86ba810f021c35d409d813a1aea072c0e50d7507c623586ba826f04dc35d413d827a1aea0a1c1430d7504ee09d86ba828b051435d414182821aea048c0910d75021604286ba8203040435d410382061aea082c1050d7503f607e86ba81b7036c35d40e181c21aea041c0830d7507960f286ba811f023c35d40ff81fe1aea09cc1390d7502a60fe80a8805b06cc016404d809a07c21a8c1fd088d011e00b8046814b0e9c0524349874e11d21a2c3a707250bce1eb82f286870f44179434187a60bca19ec46905e50cee1e482f286730f2c179433586fa0bca182c38105e507ee23782f2838711b4179409381260bca0dec3c505e506b61e082f282f30efc179409f813e0bca04cc09905e505de2bb82f282cf0f1c179415f879a0bca0aec3cf05e5021e04382f28117022c17940f5873e0bca06bc39d05e5033e1b582cc819b03342154047808e01bc46e806f062205e42718005037625640678edb069e3b9c08884030df213ec17940cf80de00140dd895903461e1c06b86f90df6044433380cf0385035e271862f09f61aec0af82f2819f01bc4ac838703461e243c2878709c63b440de816702ba03d424980d702e1011e0028047102201bc46e81790f0e11ec64190fd019243dc06787ad062a07ac263810f08b60f74182404780de237430881fb02ee0c7c4208e53069e1e1c76d820d0bfa011c0d6417780de21046b886fd1c5a1bec36c8e53069e1e1c271817705e6100c18a85fd0c520e0c24a832506e616941bf81708657128c81242ef8afe0bca04dc09b0d750b4e1bc82ee80bf017c00942c59a66122c2e385d11a6900ae015814982921aea120c3d905e60904162832b16410b161d583b3163d09061ec82c505e5072e0e58240858b33cc59183ad19e109060e681cf05a5082625285f483ff08240ff8241041509ae162826a865b09bc123831e8147028c17f41298252004a195ccef076233ca0b8c367113102c605780b102e10ca61ea82f286470ce41a4428f88ca07b2138cebf03d108ae2e88012825308ac13885d104bd049e08b811f07620a3a092c1a90646082a091c127024607b409281aa824704a409181e2824f06a40eb812703c10b6e084854d063503760a580dd0d75063e1fb86ba828f051c0c786ba8477157411d8f3a84ab09542e985c504e109560f685c704e9091612a80b284830b6c15041ff84ae09140ff42098412055412081c086470ec4149432183da082c1d5829284cb099413e83b104bd0c7686f84a88637042480580e8811b0234179431987360bca13fc03504fe429217bc44508b20bda08cc119040e150c33e80e30d3a12120b9c1730ded03de24e80f6862b1c244ac430f96060c1e134831e807b11ec01e8dc0860b17c41c283b504f6031204ec09d05e50c06121825519350bfe1ec82f28143028417942fd87be0bde76c82f280db009c037806d113d0bd6396894c80db01bc448806d0cdd0bce353895680830104021810885e305ec0cd42ef9b3e0a7a115c5c70b86082a000c0010455017e000805e81a70004069405b8002016a023c001008d0bb6000834285d700041b142e980020bba135c00104d50b7e0008488831700040c541f7800207da012c0010049084e000821285b7000436d425b8002096a123c001048d0b5600082d485b300042a0421b8002086a10fc001043d0b5e00086f485a3000485942cf80023112162c00120ad0b0e0008af8856b00047ec42a780022dc2152c00113d10a8e0008b8685430004657429d8002321a14dc00117050a660008b9c852b000469d42938002337a147c001188d0a260008d468507000455a428180022e7a13ec0011a9509d60008d5084e30004673426580022cfa130c0011ab1097e0008d5484bb00045c5425980023482127c00117e1092e0008a3c84930004645423980022f4211bc00114fd08d60008ab6845b000469e422780022e32112c00113ad088e0008a9e844300041a0421d80022cda10ac0011675082e0008ce28413) (q (ReplayFast.packedGroup 6 0x19a015c1f9033600ac091826d02fa05ec05d818f1eed002e014806f00aa37a4025855703f2020c1a284f10be63b2c03a80cf01ca115c0bd90ed033607ac1318dff061a02fc0054083805237a405082ef059901d602a841f07c2033a037c0291bd2155c025839101423aec002803d03f201d417786030bd612340cd8ecb02de05f40bd806f0be207ac222814300fa030408385a10b1e3fcc30c81a1069e1ca439981111c360714347815680eb00a46f4855700960e44050819e80cf00a42ab804b1bd20dcc035809b01420e440338445080e19bc84c86fd0da6020c115801480cf026c050818502390176026813e805300a475d805d0aae012c1c8803d019217f403381eb02fa01d2033c20d00523aec2ab804b072200f402e90170bfa09e418f81f9013a066c178860302fe0cec2f880eb01b6052407f80cd19a60c04078405d830e083418f830b02c2083418f81c10052155c0258ebb07220174276802904e63aea02ec20d063e0aa40fc81ed06460c6408282e31b45013e154805a8053013c025855703f2017404b81e9021e0d14014810101fa17c404a84928053012c106810f009e025c0f4831f00ba0394014803d014e019c1f181b1018a03ac05b81d302e6013458e8cd10486326205bc03d0a0e02da033c04b007a013c106810f014e025c0f4831f03f20fb422981170396019c05bc0b70f35045e025804f007a083408780a70aae0d14278805d01ca00a417082350291043e106805d012e013c0f4810f03f2012c0fd8335063e0394014803d02923dac04381ad0396114c1f180c50dee07fa087c04b007a07e408080fd03a217c404a8074816f00f405b4097841a046a04ac2e71bfd0176106811b03de013e027823d013a083418f82ab06720172041c3b709320eea027c04f047a07e404185e305e2067c0cd817f02fa115c0f581fb0d0a01bc0bb84388107013c11e855703f2180c0bb875480eb12a40bc8602809f08340fc804f01ca0bc40418456809f08f4027804b007a3b240fc82f10be20f8c26c80bb0362043c0fd814880c7072c0f5404f8aae012c27883450822104c202804f00c6027408380bd0055018e106831f0556017605a81ec809f013c2ab804b09e20d1404e803d03f20bc401985f0809f00a42788411080a013c0f5817d03363dac02e8d87061901762088413020d013e87680748053018c0fc804b102200f4308805d0be20834014804f03f2012c2f8803d0d55020e01e804f809e00ca03bc4650ae633ca02ec1b701be09ec02e4075809607e42f8817f0331018e014820d063e01660f780dc809f0c7c1558075035100a60148611041a012c01e81f9063e013c0fd840507f6096c26c81b3070a3b240f4811700ee085a027c0e5009e0522014c04b007a07e401480591c020e1202cc6111022012c072803d0e1e041c70083568053083418f8029027a0372014c611009600f40fc8059099606d41c2802900c5016601e8e0100b1018e03184a880bb1c3c0834059807a1844387804f01ca012c08380e506ae05341898096809f083418f804f02720372027c03d0c220834072825b01061c3c027804b03f2016402e827b061a17c4312809680bb0bb4843809480b3012c2ab808700b201746d183448107039402581f903660e1404181e90295096e0a2811a84ab119c22a8346847b155c02590fd068908d62038106844b380408540f78046043200bc01701ed038e00b80e280cb005c03240eb802e03aa061c0170185088e00b84f681a3005c0684003802e000a10bc017102d084e00b889a825b005c437405f800204b42e5827480ab01542b0805e841707ac08e4169802e05a20f3c461068d071e23281ef023906fe050819a837715cc10541a7802e030c05941a39c0a07aa0c6c4930689061e00b889282d30ab4449416183de02ca0a8c0d7225d043e0f5814680df129c0ca82f280ab0954009404785de180a019c17f06c9005e037895f02a2256400b895d000a011c17a818d09620cd43a3401780de257c01388dd006601ac00b884100aa07ac0a2809d013611840b0831e80ab068c6ba86f902223ad417a8e7b0c2201541a7810f01663d4c17d81c6806701bc4af84ab12c219a4188801700de2104013895f1aea1be408888dd030e00cc18f415180de257c22d806f004e23744af84e30a021be4088815112ba011c75a82f482a301bc4af84e30a021bec0a8831f1b26005c42081690622083417280a1030d05a60b481a70e060bbc7374187841a41340cd415180de257c271850102a201ac037895f004e237400b8841030e25740dd8004830f1bec33381a30df2044472a8311006708cc0d1819b21820bc40bf8eb51cf6405c17a834f0066184410b821282a301bc013815103d603720b0c23303ae08d40ca850f037207b411e81e682a301bc4af84e30a021bec0a8895d0a5e00120a8c06f12be138c28086fd0da612ac288823300de005c420809d044a405c0d481bf047a054200bc66f02c20c7c00b8187038307a406e41618cde35c437d86670966005c03788dd1dbe41c40b0895d0622011c17a89611ff617ac158415184b605540a88223047e42dc0e042cd9d7e0bca161c0d705e5095e2038390848b15843c6421f813e05320c2c4630cdd060e03c841501d1046e18f80dd802a091408d811f0466045c06e8079020e152c0c1814109d2) (ReplayFast.packedGroup 6 0x1cac07580e505d611e42a283fd081600a42bc861f08fe11343aa8601016e0c242f48c2d01da0cc4109820d05ea139c1884021805a001200cc0110052039433b81f103f60424083854b0cbe00bc106878d0a42148c30082790c520cbc1438019004202a2017c01103e20394014867707d204248538311020e197c3148601005e004c2e3823902aa0b74101402f805e0cbc160819b01860962017c3110242000c3248db704c209f4482824e805b177c38c8e1b1ea219ba008c0e5005e0bac01680110296053407e804507da38cc00582de802300bc0f2801106b201b2008c0e5005e00b401f8011006a017c238800b08220d1407482df05d211ec6bf80c100fa18341648204806b18440d9805f08e21c3c23d834480230394016803f0022011402582e900ba0522016c0e5083a00fc02180e908e2179c023802d002200d402b805d0272024408d40578c52052404890f3048a099a016c0e505d6010c07485e7008e18a4017802d04fe0b1c0418e7704cd00b602380e5007e010c07485e7005e0bac1a88025005a04e402e404781ca010c017835905be011a021c0e5012a10742a88b310086015c072802f013a0764312801b04c60aea02bc02f05ae0394023c14b03ca01b2021c0e5050a1074598802f05d6011c0218057210e036202bc057027203f40d785f0808f00bc16b80e50bce0524082862901060134051402f81ca00fc01780470292017417a82df0016061c0968353043a08b41d6829480bb017c23886111db60174031828516620882031c32d2042091202ec61105d6017c2388edb0822100400580e9065a0e3415b83370c0217a2023c0e500be11c4017803f008e03a400582850bce088431482f500f2061c005832101d6083404d8217025a1674188404781ca017c23885a1005e00fc023814b04fe015c05e8edb1f1a16fc135808f0122070418f404783d2026c075831f0ae64314337402f8c4a188c1a7804700ba006c07280e90016025402f85a1000a00fc2b7860100de00bc079811307c6106c26d806301d602040b8826300560e640cd816f025a38ac0e4872b0cea18743718e9280c73f8c337402f81ca03a4005809500de0a1402f8149210e010c131802e80bb039402f8b3100ba1804007405d81ca018c02f8b3105d600fc02e8439012615ac133409381ca018c01f856d1b463de40a4814b03d2180c321808f06ce025202ec47f00ba12a2031c0d50292052c0ca81e880bb11fc291806f0749011e072805f0c4a188c17584411cfa0e8421c80471662369419785e906961804133404781ca017c1758e7d074210e422080ff020603a402382710299011e02185f106b60afc176403f8126002c0c180b301ca017c23882eb00ba00fc3aa8149008e035c0af8fa90ad90176072805f01261004208800b030602cc23884790c52025c07580b700ba018a05bc3330845025e049800b013e0bbc137409381720bbc07285e7016618a4072805f05d602e423880950c02025c04e809302ce0aec007845303b22cc4247409d829207540a64097816e027475f80968173006c059c0e500be11c417580b3022a0f7c18c8103020a03fc05b809d012e0bcc0058183060a10442b0838d05be189c13540b7838207a410f831e8167039404180b3013e0bfc0058f9d030502ce072831f0166002c20e836306f102ce072808301d239dc3cc40a78ac20de2041c35f025e158415b83790106107204bc09d0681025626284cd083500be175821b0be20af421c802f0521017e02f841c8107002c14f4081889e079a03cc56100eb098c3c6406f8d5638040a44069815e0462033c27b05e9018e5418a850b922a2202ec47f02ee033a02ac0031f421922024c33f05fa0d1a023c09f029100a6014800b06760ce419640298016011c0248143031600a2024c049008e068c0f74049808a0152023c00b008e012402e80788093011c005804901d1011e005818b008e012400580298212153c01440478016018c023806900ce0c42034c06905963dc4040404780de011c15c8153062206640694047834a0c44023822880df0d441978dfe80c701bc02480630016401c084406f80c6002c0c58f9680cf011c117406380220174005805501b6042202ac05d0016062c02a405f8016042202ec54f04ad01560848079009202e2023c5fd06cd00f602b810c80530e44024831a803f042403c8129028239dc187401b80be00042ea85cd04bd002e014800b034e07e401e80291bd2002c00f804b008e180402a80c304da006c21285f11e9e074c0fb805c8037006c0c08f4e80ab030c02a4047805237a430182ef0096155c0c68390803f00a40058de9009600f40fc8263003e3dd42038409080a0fec08380c3008e01560f480b2808f05840a2813b064e189c162401f8052002c00f80c3037100ae0f4811c803f002c01480c3001605842ab80291bd2098c02581f9013e0e441a28461089e36743018347080217cc1b683a10871002e0148de9009600f40fc806f0016101c20484050056007c04d81071d96066c0bd85f100fa0302015c067033d007e6f483fb080a012c01e81f91d9601f40f581cb09b1002e00580291bd2011c037800b0aae012c0c6400b8aae012c0148de900160d1400f80a10599002e037800b0802104423c8297009600a46f4803d03f217cc765861f00fa1364015809b00c6))) (q (ReplayFast.packedGroup 6 0x2430185eb159e1ccc70d8006801f00242d280130a9a154400740038cde00242488015004a00842dc80090b4a076c0018012802b061c004845b09d616941568f150dfe124438a85db0b720082006c00908b2112401a8170800f0d343374003808214dc017824d000e00542e58193000609740f180290536081c33d8ddb001a0a9c73b81c3076207840a281de802b02bc0714007805e172c01f8015027605145c98015007e00bc020824d063e0244042813b005214dc0c98b3103fa007c03385f1029e062414c80e3005a001c0cb803b044d007e00a803f005e01041268537028a04ec0c98b5301c602b400f4015807e00a401e801500620ec414c4031807e00f40ac4015832600bc2e58041049a00fc014803d008614dc0e18e77002a2b6c573803701c6001c11d40158a6e080401886830c82005403d805316a9010e2b78aef174e2ea45ae80ef044500f6014802f008209342e58b310ade00f418f826904ca0184118856b065100fe01f8003008a0a02020c0030082010a022c1390239010e59881dc808300fc01785cb16620514607803f028a18941678186807b38a4183402f966207d40c9802f00062ddc01e8adf028a2d9201ec02f0326000c5bb802916ea0ec41298fb900a22d5c09e8b64805f000c0f6802f0a6e2cc42b78029048e06a4092829301de038a017c537005e02bc071825102a900be0018135027607b2001c5d5000600f42c9802f052500fe2b78b31065900f62e78012800702d401e85cf0baa14d41d5800316f20a2c63a844502c615bc1b982ff010e027c18f8f93011100f60c985d50a6a0eac0d58003816a0fc401c83771b72000a01ac319068500be2a7800a802b130c0714001855a0554000830b063d0006337800108ce00ba000c01503de07ac0be8001037d00561568014800300041ae403380023e7a016c00105b5009e00090f080470004804401980023fca008c0011edd002e00085ac80130c54000c01102d2002c01680090001002e00880191baa00f418f80590046022c7c9800a804700b400480770021002e00c831f0012009c02f84790016159c18c85c0801700b4019800b0f31006601382eb0012017c310803d0022006412a8465022a0c6404680990066008c01a403d8012004401e8465038e3814105403d807e009c0168009007900fe01680090022002c0b48240807b0d8416182d2804711c401180bb064a11fc3874035893e042a013c011006a05a4013403581be039c0168009002211942338255063204541b082f90e8a114c1124033805a00241a1402d830e00240168011005f0ab40f6402d80220ab4016800907d2119c22a846504aa012417781151efa016c18f402d802205a4008802d05de004418f805900220c7c155802f02ce08dc32180dc805f004418f82ab005b00241474027801207b200cc009002205a40f64009801200140638445002200640f781eb02fa066c035866f09c21404382865702d204c2012c2d705e9008671282f4803f0c5c6c3401d833a3b5c09540098012004400e816908e20424108854b00690076004833d06be00740048471003e146c8528106803f0cf400e80111c4a3e3a00ec00908e2042400e80110012084418f82ab04320c4423880290196041c0f781eb0ce20b6419782b2803b0024108831f0a96047a004c009003300440b480148013002400c801103de07ac00e84d70c4619c200ec01103de0d240f5817d0052007426880cb039e12a423c862901ae170200ec011069207ac0f786710c4a007c1b5801c803f0b54008401d837a05740508fa90c8615b423f843900fd0066004801103d60cf40b4801d069e18943118359039e0e8c195904506120bd400284db05aa007c00c86030bd63fb4013401f8082029200ec01103de07ac0be82090ce2135c2198628801300440f781eb02fa002400e8435086e02aa00ec009002207bc0f5817d00520d2400e8611004a007a00ec011003a008200fc011003a043400f80f50155007600e80f6804300440f7834903d60734004817d004218a40a8844c804301343108f7f020e04cc184401f8022043401e80f500660ca426284cd071a108200cc2630211004601f801103f60064016802f03e203b400f8407081e049c205823307d2010c80380ad0042108c03e82cb008a01540ef4045853a07d42e5862104910086125828300420a92021c1fd0c2209ec008808501220e142f88481061100fe00c8011007e07ea017c019002207ec017803f81d600d60dd831e805f083401a802f005a00640618071184100d6188802f000a004422284070e8e19bc10980651b2900be016809b033d00b600c801103e207ec2228145005200b4002802f0b4200d42e581710cde0e647b384e10df21bec36f872b085212f430b8602806b00440fd8019028a00a4092402f84560492016c02d002200a40a1813d028a00640f881fb088a0fa409282150546064414483af0752000c05780510c9219143258db70c7e36fc327869f005e041c0b285a11c0603ec13b858b0c7100be3278051007202bc5988129002639dc37982a1047e07cc0b582af01f2056c1aa8662805b0044014813d028a050c00c81f103f60c3c0768e77005a049412382a303220a740348288805b04942e582648043150c0714019802207c400c85a10ade11140fd8005014e00843378f510df6) (q (ReplayFast.packedGroup 3 0x1b6400b84b88017061c00482a908b2116c177890c8003061c000866f0012061c00385a50026003c00585930046008400f8015063e374c027401580121694009800f0016164c01180070042007c09b80e900320d3c07980150a5a000c275820f05de00cc27d80ff0df200740888217211a04b2010c14102ba01d4074401f830e002400a85a50026003c00582cf069e14b42228003028e031c06d80e1023601cc096801d0cf2085a00ac009000e15bc2d28013001e002c2c98583088a13ac0a1813d01d21b3c337868f03b61bec36c872b051a187456783690a7e181c25c803901620344322864d1b7e145c7c5816c800f) (ReplayFast.packedGroup 2 0xa00242d280130002000c0038545004e00442c881ed0012116c22482f712d9000e00481870002169400980030036189400882b50a9e0032001c18700120ab400085a50026000c0138593001605d407582ef0cde00ac34784910962026c37d907b03ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23417 : (runProg 6 (evenMask 217) (s23417,get4 s23417 0) p23417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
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
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h56 h64 h74 h78 h87 h88 h92 h108 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have good : Claims4 f s23417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z6158,Z883,Z883⟩,⟨Z1975,(R (R Z7295 u16 16) u88 88),Z1975,Z1975⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z167,(R (R Z5078 u78 78) u96 96),Z167,Z167⟩,⟨(R Z1090 u87 87),(R Z6466 u88 88),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7448 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3493⟩,⟨⟨Z331,(R Z5301 u126 126),Z331,Z331⟩,⟨(R u27 Z1371 27),(R Z6773 u16 16),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7689 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3762⟩,⟨⟨(R u107 Z551 107),(R (R Z5615 u96 96) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1770,(R Z6999 u92 92),Z1770,Z1770⟩,(R Z2677 u120 120),(R (R Z4352 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4915 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z933,(R (R Z6246 u16 16) u88 88),Z933,Z933⟩,⟨Z1994,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1994,Z1994⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨Z187,(R Z5116 u78 78),Z187,Z187⟩,⟨(R Z1145 u88 88),(R Z6538 u92 92),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2225 43),(R Z7513 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3553⟩,⟨⟨Z363,(R Z5374 u96 96),Z363,Z363⟩,⟨Z1493,(R Z6823 u88 88),Z1493,Z1493⟩,⟨(R u113 Z2511 113),(R (R Z7738 u30 30) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3854⟩,⟨⟨Z618,(R (R Z5759 u96 96) u126 126),Z618,Z618⟩,⟨(R u107 Z1827 107),(R Z7140 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2734,(R Z4533 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4969 u23 23) u87 87) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z996,Z6322,Z996,Z996⟩,⟨(R Z2046 u111 111),(R (R Z7359 u16 16) u92 92),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3357⟩,⟨⟨(R u65 Z237 65),(R (R Z5170 u78 78) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1301 u91 91),Z6614,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u45 Z2311 45),(R Z7601 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3618⟩,⟨⟨Z392,(R (R (R Z5511 u23 23) u87 87) u96 96),Z392,Z392⟩,⟨Z1516,Z6856,Z1516,Z1516⟩,⟨(R u49 Z2531 49),(R Z7772 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z4012 u96 96)⟩,⟨⟨Z724,(R (R Z5830 u112 112) u126 126),Z724,Z724⟩,⟨Z1867,(R (R Z7193 u30 30) u74 74),Z1867,Z1867⟩,(R (R Z2836 u87 87) u120 120),Z4738⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5015 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z6390,Z1025,Z1025⟩,⟨(R u56 Z2066 56),(R Z7393 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3433⟩,⟨⟨Z285,(R (R Z5227 u23 23) u87 87),Z285,Z285⟩,⟨(R Z1330 u30 30),(R Z6722 u30 30),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2332 45),(R (R Z7654 u30 30) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3682⟩,⟨⟨Z471,(R (R (R (R Z5549 u23 23) u87 87) u96 96) u126 126),Z471,Z471⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6907 u74 74) u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2602 113),Z7803,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4192⟩,⟨⟨(R Z775 u111 111),Z6022,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u109 Z1924 109),(R Z7246 u74 74),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2902 49),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4863 u96 96) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,(R Z6182 u74 74),Z907,Z907⟩,⟨Z1982,(R Z7299 u16 16),Z1982,Z1982⟩,(R u45 Z3115 45)⟩,⟨⟨Z175,(R (R Z5086 u78 78) u126 126),Z175,Z175⟩,⟨Z1126,(R Z6482 u88 88),Z1126,Z1126⟩,⟨Z2177,(R Z7457 u30 30),Z2177,Z2177⟩,Z3500⟩,⟨⟨Z344,(R (R Z5332 u23 23) u87 87),Z344,Z344⟩,⟨(R u27 Z1416 27),Z6787,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u49 Z2492 49),(R Z7697 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3774⟩,⟨⟨Z579,(R Z5708 u96 96),Z579,Z579⟩,⟨Z1775,(R Z7005 u30 30),Z1775,Z1775⟩,(R u49 Z2694 49),(R (R (R Z4383 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4926,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z983 u87 87) u91 91),(R Z6266 u16 16),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z2017,(R (R Z7338 u16 16) u88 88),Z2017,Z2017⟩,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z192,(R (R Z5146 u78 78) u126 126),Z192,Z192⟩,⟨(R u56 Z1219 56),(R Z6550 u92 92),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R Z7526 u92 92),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123)⟩,Z3566⟩,⟨⟨Z372,(R (R Z5380 u96 96) u126 126),Z372,Z372⟩,⟨Z1497,Z6837,Z1497,Z1497⟩,⟨(R u113 Z2515 113),(R Z7744 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3873⟩,⟨⟨(R u45 Z631 45),(R (R Z5766 u96 96) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1841,Z7164,Z1841,Z1841⟩,Z2770,(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4974 u23 23) u87 87) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,Z6338,Z1000,Z1000⟩,⟨(R u56 Z2052 56),(R (R Z7364 u16 16) u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z3375⟩,⟨⟨Z249,(R (R Z5181 u78 78) u126 126),Z249,Z249⟩,⟨(R Z1306 u91 91),Z6642,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 Z2316 109),(R Z7639 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3633⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5516 u23 23) u87 87) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z6863,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2551 113),(R Z7778 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z4104 u112 112)⟩,⟨⟨(R Z749 u16 16),(R Z5962 u74 74),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1875,(R (R Z7217 u74 74) u92 92),Z1875,Z1875⟩,(R u56 Z2846 56),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z139,(R Z5045 u126 126),Z139,Z139⟩,⟨(R Z1038 u88 88),(R Z6410 u92 92),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2076,Z7405,Z2076,Z2076⟩,Z3454⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5233 u23 23) u87 87) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1351,(R Z6736 u88 88),Z1351,Z1351⟩,⟨(R u45 Z2336 45),(R (R Z7658 u30 30) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3708⟩,⟨⟨Z478,(R (R Z5560 u23 23) u87 87),Z478,Z478⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6923 u16 16) u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z7837,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4216 u96 96)⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z6066 u30 30),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1943,(R (R Z7251 u74 74) u92 92),Z1943,Z1943⟩,(R Z2942 u123 123),Z4786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4884 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R Z6198 u30 30) u74 74),Z922,Z922⟩,⟨Z1986,(R Z7305 u16 16),Z1986,Z1986⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z179,(R (R (R Z5104 u23 23) u78 78) u87 87),Z179,Z179⟩,⟨Z1131,Z6502,Z1131,Z1131⟩,⟨(R (R Z2203 u74 74) u108 108),Z7477,(R (R Z2203 u74 74) u108 108),(R (R Z2203 u74 74) u108 108)⟩,Z3519⟩,⟨⟨(R Z351 u87 87),Z5341,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1425,(R Z6797 u30 30),Z1425,Z1425⟩,⟨(R u49 Z2499 49),Z7723,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3823⟩,⟨⟨(R Z590 u16 16),(R Z5720 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1780,(R Z7062 u16 16),Z1780,Z1780⟩,(R u113 Z2713 113),(R (R Z4396 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4942 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z6282 u16 16),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2025,(R (R Z7343 u16 16) u92 92),Z2025,Z2025⟩,Z3322⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,(R Z6569 u30 30),Z1254,Z1254⟩,⟨(R u43 Z2247 43),(R Z7535 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3589⟩,⟨⟨(R Z379 u16 16),(R (R (R (R Z5421 u22 22) u23 23) u87 87) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1504,(R Z6843 u92 92),Z1504,Z1504⟩,⟨(R u113 Z2521 113),(R Z7757 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3877⟩,⟨⟨(R u109 Z659 109),(R (R Z5777 u96 96) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1853,(R (R (R Z7178 u16 16) u74 74) u92 92),Z1853,Z1853⟩,(R Z2783 u120 120),(R (R Z4582 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4985,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,Z6358,Z1004,Z1004⟩,⟨(R u56 Z2057 56),(R Z7371 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3388⟩,⟨⟨(R Z268 u22 22),Z5200,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1311,Z6678,Z1311,Z1311⟩,⟨(R u109 Z2324 109),(R (R Z7644 u88 88) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3641⟩,⟨⟨(R u1 Z414 1),(R (R Z5536 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1573 27),Z6872,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2555 113),(R Z7784 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z755,(R Z5982 u88 88),Z755,Z755⟩,⟨(R Z1884 u108 108),(R (R (R Z7229 u30 30) u74 74) u88 88),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u56 Z2853 56),(R (R Z4763 u78 78) u112 112)⟩⟩,⟨⟨⟨Z158,(R Z5060 u78 78),Z158,Z158⟩,⟨Z1042,Z6426,Z1042,Z1042⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z7428 u88 88),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z3460⟩,⟨⟨(R Z299 u78 78),(R Z5268 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z6748 u16 16) u74 74),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2360 109),(R Z7668 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3733⟩,⟨⟨(R u43 Z516 43),(R (R (R Z5575 u23 23) u87 87) u126 126),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6950 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u56 Z2640 56),Z4232⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6114,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1956,(R (R Z7262 u30 30) u74 74),Z1956,Z1956⟩,(R Z2970 u60 60),(R (R Z4813 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4908 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,(R Z6222 u74 74),Z927,Z927⟩,⟨Z1990,(R Z7316 u16 16),Z1990,Z1990⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z183,(R (R (R Z5108 u23 23) u78 78) u87 87),Z183,Z183⟩,⟨Z1141,Z6518,Z1141,Z1141⟩,⟨(R u43 Z2212 43),(R Z7504 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3525⟩,⟨⟨Z356,Z5365,Z356,Z356⟩,⟨Z1477,(R (R Z6819 u88 88) u92 92),Z1477,Z1477⟩,⟨(R u113 Z2506 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3831⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R Z5753 u96 96),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨(R u43 Z1789 43),(R Z7112 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2720 113),(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4958 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z992,Z6306,Z992,Z992⟩,⟨Z2038,(R (R Z7355 u16 16) u92 92),Z2038,Z2038⟩,Z3337⟩,⟨⟨(R u65 Z226 65),(R Z5159 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,(R Z6582 u30 30),Z1286,Z1286⟩,⟨(R u45 Z2300 45),Z7586,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3614⟩,⟨⟨Z384,(R (R (R (R Z5429 u22 22) u23 23) u87 87) u126 126),Z384,Z384⟩,⟨Z1510,(R Z6850 u30 30),Z1510,Z1510⟩,⟨(R u49 Z2527 49),(R Z7764 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3976⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5797 u112 112),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1862,(R (R Z7184 u16 16) u74 74),Z1862,Z1862⟩,Z2787,(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5006,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1008,Z6374,Z1008,Z1008⟩,⟨(R u56 Z2061 56),(R Z7388 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3412⟩,⟨⟨(R Z273 u22 22),(R (R Z5222 u23 23) u87 87),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1321,Z6702,Z1321,Z1321⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7649 u88 88) u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3672⟩,⟨⟨Z460,(R (R (R Z5543 u23 23) u87 87) u96 96),Z460,Z460⟩,⟨(R u127 Z1614 127),(R Z6892 u30 30),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2575,(R Z7794 u30 30),Z2575,Z2575⟩,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z767,Z6002,Z767,Z767⟩,⟨(R Z1889 u108 108),(R (R Z7236 u74 74) u88 88),(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R (R u56 Z2862 56) u64 64),Z4773⟩⟩,⟨⟨⟨Z162,(R (R Z5068 u78 78) u112 112),Z162,Z162⟩,⟨(R Z1068 u23 23),Z6442,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7435 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3467⟩,⟨⟨(R Z321 u23 23),(R (R Z5272 u96 96) u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u27 Z1364 27),(R Z6762 u74 74),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7678 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3758⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5608 u96 96),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1755,(R Z6978 u88 88),Z1755,Z1755⟩,(R u124 Z2663 124),(R Z4273 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6134 u30 30),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1967,(R Z7283 u74 74),Z1967,Z1967⟩,(R u124 Z2986 124),(R (R Z4820 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4859 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z904 u22 22),(R (R Z6170 u16 16) u74 74),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1979,(R Z7296 u16 16),Z1979,Z1979⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z172,(R Z5079 u78 78),Z172,Z172⟩,⟨(R Z1091 u87 87),(R Z6470 u88 88),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2155,(R Z7451 u92 92),Z2155,Z2155⟩,Z3495⟩,⟨⟨Z333,(R (R (R Z5313 u22 22) u23 23) u87 87),Z333,Z333⟩,⟨(R u27 Z1383 27),Z6779,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7690 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3763⟩,⟨⟨(R u107 Z556 107),(R Z5627 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1771,(R Z7002 u30 30),Z1771,Z1771⟩,Z2681,(R (R Z4380 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4916 u78 78) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,(R Z6250 u16 16),Z934,Z934⟩,⟨Z1995,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1995,Z1995⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z189,(R (R Z5117 u78 78) u96 96),Z189,Z189⟩,⟨Z1146,(R Z6542 u92 92),Z1146,Z1146⟩,⟨(R u107 Z2232 107),Z7520,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3557⟩,⟨⟨Z365,(R Z5375 u96 96),Z365,Z365⟩,⟨Z1494,(R Z6824 u88 88),Z1494,Z1494⟩,⟨(R u113 Z2512 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3861⟩,⟨⟨(R u45 Z622 45),(R Z5761 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1828 107),(R Z7141 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2745 56),(R Z4535 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4971 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,Z6326,Z997,Z997⟩,⟨(R Z2048 u111 111),(R (R Z7360 u16 16) u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z3359⟩,⟨⟨(R u65 Z239 65),(R Z5172 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1302 u91 91),Z6618,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u45 Z2312 45),(R (R Z7633 u88 88) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3619⟩,⟨⟨Z394,(R (R Z5512 u23 23) u87 87),Z394,Z394⟩,⟨Z1517,Z6857,Z1517,Z1517⟩,⟨(R u49 Z2532 49),(R Z7773 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4032 u112 112)⟩,⟨⟨(R Z746 u16 16),(R Z5841 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1869,(R Z7196 u74 74),Z1869,Z1869⟩,(R u56 Z2841 56),Z4743⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5016 u96 96) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,Z6394,Z1031,Z1031⟩,⟨Z2067,(R Z7399 u88 88),Z2067,Z2067⟩,Z3434⟩,⟨⟨Z286,(R (R Z5228 u23 23) u87 87),Z286,Z286⟩,⟨Z1338,Z6725,Z1338,Z1338⟩,⟨(R u45 Z2333 45),(R (R Z7655 u30 30) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3684⟩,⟨⟨Z472,(R (R Z5551 u23 23) u87 87),Z472,Z472⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6915 u74 74),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),Z7819,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4198 u23 23) u87 87)⟩,⟨⟨(R Z776 u111 111),(R Z6038 u16 16),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u109 Z1925 109),(R (R (R Z7248 u30 30) u74 74) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2924 113),(R Z4779 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4866 u96 96) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z908 u22 22),(R (R Z6186 u74 74) u88 88),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1983,(R Z7301 u16 16),Z1983,Z1983⟩,(R u45 Z3124 45)⟩,⟨⟨Z176,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z176,Z176⟩,⟨Z1127,(R Z6486 u88 88),Z1127,Z1127⟩,⟨Z2178,(R Z7458 u30 30),Z2178,Z2178⟩,Z3501⟩,⟨⟨(R Z347 u87 87),(R (R Z5334 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u27 Z1418 27),Z6788,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u49 Z2493 49),(R Z7699 u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3800⟩,⟨⟨(R Z586 u16 16),(R Z5709 u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1777,(R Z7006 u30 30),Z1777,Z1777⟩,(R u49 Z2700 49),(R (R (R Z4384 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4927 u96 96),Z35,Z35⟩,⟨(R (R Z984 u87 87) u91 91),(R Z6270 u16 16),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z2018,(R (R Z7339 u16 16) u88 88),Z2018,Z2018⟩,Z3317⟩,⟨⟨Z193,(R (R Z5149 u78 78) u96 96),Z193,Z193⟩,⟨(R u56 Z1220 56),(R Z6554 u92 92),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2243 43),(R Z7527 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3572⟩,⟨⟨(R Z375 u16 16),Z5391,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1498,(R (R Z6839 u30 30) u92 92),Z1498,Z1498⟩,⟨(R u113 Z2516 113),(R Z7752 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3874⟩,⟨⟨(R u45 Z633 45),(R (R Z5769 u96 96) u112 112),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1849,(R (R Z7173 u16 16) u74 74),Z1849,Z1849⟩,Z2779,(R (R Z4570 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4977 u23 23) u87 87) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,Z6342,Z1001,Z1001⟩,⟨Z2053,(R (R Z7365 u16 16) u30 30),Z2053,Z2053⟩,Z3378⟩,⟨⟨Z256,(R (R (R Z5185 u78 78) u112 112) u126 126),Z256,Z256⟩,⟨Z1307,Z6658,Z1307,Z1307⟩,⟨(R u109 Z2317 109),(R Z7640 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3635⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5519 u23 23) u87 87) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z6869,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2552 113),(R Z7779 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z4124 u78 78)⟩,⟨⟨Z751,(R Z5966 u16 16),Z751,Z751⟩,⟨Z1876,(R Z7225 u74 74),Z1876,Z1876⟩,(R u56 Z2847 56),(R (R Z4758 u78 78) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5049 u112 112) u126 126),Z141,Z141⟩,⟨(R Z1039 u92 92),(R Z6414 u30 30),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2079,Z7406,Z2079,Z2079⟩,Z3455⟩,⟨⟨(R Z295 u78 78),Z5236,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z6739 u30 30),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2337 45),(R Z7661 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3710⟩,⟨⟨Z483,(R (R (R Z5561 u23 23) u87 87) u112 112),Z483,Z483⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6924 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2617 113),Z7843,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4218⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z6102 u74 74),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1946,(R (R Z7253 u74 74) u92 92),Z1946,Z1946⟩,Z2946,(R Z4789 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4887 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R Z6206 u74 74),Z923,Z923⟩,⟨Z1987,(R (R Z7308 u16 16) u88 88),Z1987,Z1987⟩,(R u109 Z3150 109)⟩,⟨⟨Z180,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z180,Z180⟩,⟨Z1138,Z6506,Z1138,Z1138⟩,⟨(R (R Z2204 u74 74) u108 108),(R Z7492 u30 30),(R (R Z2204 u74 74) u108 108),(R (R Z2204 u74 74) u108 108)⟩,Z3521⟩,⟨⟨(R Z352 u87 87),(R Z5342 u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1430,Z6800,Z1430,Z1430⟩,⟨(R u49 Z2500 49),Z7724,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3826⟩,⟨⟨(R Z591 u16 16),(R Z5727 u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1781,(R Z7065 u16 16),Z1781,Z1781⟩,(R u113 Z2714 113),(R (R Z4400 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4944,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R Z6286 u16 16),Z989,Z989⟩,⟨Z2028,(R (R Z7344 u16 16) u30 30),Z2028,Z2028⟩,Z3324⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u27 Z1255 27),(R Z6570 u30 30),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u43 Z2249 43),Z7540,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3591⟩,⟨⟨Z380,(R (R (R Z5423 u22 22) u23 23) u87 87),Z380,Z380⟩,⟨Z1506,(R Z6844 u92 92),Z1506,Z1506⟩,⟨(R u49 Z2524 49),(R Z7759 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3878⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1856,(R (R (R Z7179 u16 16) u30 30) u74 74),Z1856,Z1856⟩,(R (R Z2784 u120 120) u126 126),(R (R Z4583 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4986 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R Z6362 u92 92),Z1005,Z1005⟩,⟨Z2058,(R Z7373 u16 16),Z2058,Z2058⟩,Z3392⟩,⟨⟨(R Z270 u22 22),(R Z5203 u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1315,Z6682,Z1315,Z1315⟩,⟨(R u109 Z2325 109),(R (R Z7646 u88 88) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3654⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5537 u23 23) u87 87) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1575,(R Z6885 u16 16),Z1575,Z1575⟩,⟨(R u113 Z2556 113),(R Z7787 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z756,Z5986,Z756,Z756⟩,⟨(R Z1885 u108 108),(R (R Z7233 u74 74) u88 88),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R u56 Z2856 56),(R (R Z4766 u78 78) u126 126)⟩⟩,⟨⟨⟨Z159,(R (R Z5063 u78 78) u96 96),Z159,Z159⟩,⟨(R (R Z1063 u22 22) u23 23),Z6430,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R (R Z2099 u112 112) u120 120),(R Z7429 u88 88),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,Z3462⟩,⟨⟨Z300,(R Z5269 u96 96),Z300,Z300⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z6753 u74 74),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7673 u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3735⟩,⟨⟨(R u43 Z519 43),(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1731,(R (R Z6973 u30 30) u88 88),Z1731,Z1731⟩,(R u56 Z2647 56),(R Z4236 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6118,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1959,(R (R Z7263 u30 30) u74 74),Z1959,Z1959⟩,(R u124 Z2975 124),(R (R Z4815 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4911 u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,(R Z6226 u74 74),Z930,Z930⟩,⟨Z1991,(R Z7317 u16 16),Z1991,Z1991⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z184,(R (R (R Z5109 u23 23) u78 78) u87 87),Z184,Z184⟩,⟨(R Z1142 u88 88),Z6522,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2213 43),(R Z7506 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3545⟩,⟨⟨Z357,Z5367,Z357,Z357⟩,⟨(R Z1489 u30 30),(R (R Z6820 u30 30) u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2507 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3842⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R Z5754 u96 96),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R u107 Z1815 107),(R Z7129 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2725 113),(R Z4464 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4960 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z993,(R Z6310 u92 92),Z993,Z993⟩,⟨Z2041,(R (R Z7356 u16 16) u92 92),Z2041,Z2041⟩,Z3351⟩,⟨⟨(R u65 Z231 65),(R (R Z5160 u78 78) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1287,(R Z6586 u30 30),Z1287,Z1287⟩,⟨(R u45 Z2301 45),(R Z7595 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3615⟩,⟨⟨Z386,(R Z5482 u22 22),Z386,Z386⟩,⟨Z1513,(R Z6851 u30 30),Z1513,Z1513⟩,⟨(R u49 Z2528 49),(R Z7769 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3982⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5805 u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1863,(R (R Z7186 u16 16) u74 74),Z1863,Z1863⟩,(R u56 Z2793 56),Z4734⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5007 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,Z6378,Z1009,Z1009⟩,⟨(R u56 Z2063 56),(R Z7389 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3415⟩,⟨⟨Z276,(R (R Z5224 u23 23) u87 87),Z276,Z276⟩,⟨Z1322,Z6713,Z1322,Z1322⟩,⟨Z2329,(R (R Z7650 u88 88) u92 92),Z2329,Z2329⟩,Z3675⟩,⟨⟨Z463,(R (R (R Z5544 u23 23) u87 87) u96 96),Z463,Z463⟩,⟨(R (R (R Z1619 u87 87) u91 91) u96 96),Z6895,(R (R (R Z1619 u87 87) u91 91) u96 96),(R (R (R Z1619 u87 87) u91 91) u96 96)⟩,⟨(R u49 Z2576 49),Z7797,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R Z772 u111 111),Z6006,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u45 Z1892 45),(R (R Z7238 u74 74) u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u56 Z2864 56) u64 64),(R Z4774 u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z5071 u78 78) u126 126),Z164,Z164⟩,⟨Z1076,(R Z6450 u88 88),Z1076,Z1076⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7442,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3488⟩,⟨⟨(R Z323 u23 23),(R (R Z5275 u96 96) u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u27 Z1365 27),(R (R Z6767 u16 16) u88 88),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2456 u64 64),(R Z7679 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3759⟩,⟨⟨(R u107 Z542 107),(R Z5609 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1756,(R Z6982 u92 92),Z1756,Z1756⟩,(R u124 Z2668 124),(R Z4275 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6138,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1970,(R Z7284 u74 74),Z1970,Z1970⟩,(R u124 Z2987 124),(R (R (R Z4821 u23 23) u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4860 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z905 u22 22),(R Z6174 u74 74),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1980,(R (R Z7297 u16 16) u92 92),Z1980,Z1980⟩,Z3105⟩,⟨⟨Z173,(R Z5082 u78 78),Z173,Z173⟩,⟨Z1093,(R Z6474 u88 88),Z1093,Z1093⟩,⟨Z2175,(R Z7455 u30 30),Z2175,Z2175⟩,Z3496⟩,⟨⟨Z335,(R Z5321 u22 22),Z335,Z335⟩,⟨(R u27 Z1414 27),(R Z6781 u88 88),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u49 Z2490 49),(R Z7693 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3764⟩,⟨⟨(R Z559 u91 91),(R Z5641 u126 126),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1772,(R Z7003 u30 30),Z1772,Z1772⟩,(R u49 Z2688 49),(R (R (R Z4381 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4923 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,(R (R Z6254 u16 16) u92 92),Z936,Z936⟩,⟨Z1996,(R (R Z7335 u16 16) u88 88),Z1996,Z1996⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z190,(R (R Z5122 u78 78) u112 112),Z190,Z190⟩,⟨(R Z1147 u88 88),(R Z6545 u92 92),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u107 Z2234 107),(R (R Z7522 u30 30) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3559⟩,⟨⟨Z366,(R Z5376 u96 96),Z366,Z366⟩,⟨Z1495,(R Z6829 u92 92),Z1495,Z1495⟩,⟨(R u113 Z2513 113),(R Z7742 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3866⟩,⟨⟨(R u45 Z627 45),(R Z5762 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1833,(R Z7143 u30 30),Z1833,Z1833⟩,(R u56 Z2748 56),(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4972 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z6330,Z998,Z998⟩,⟨Z2049,(R (R Z7362 u16 16) u30 30),Z2049,Z2049⟩,Z3372⟩,⟨⟨Z244,(R (R Z5173 u78 78) u112 112),Z244,Z244⟩,⟨(R Z1304 u91 91),Z6634,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2314 109),(R (R Z7634 u30 30) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3620⟩,⟨⟨Z397,(R (R Z5513 u23 23) u87 87),Z397,Z397⟩,⟨Z1518,Z6858,Z1518,Z1518⟩,⟨(R u113 Z2549 113),(R Z7774 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨(R Z747 u16 16),(R (R Z5845 u112 112) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1870,(R Z7200 u74 74),Z1870,Z1870⟩,(R u56 Z2843 56),(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5019 u96 96) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z6402 u88 88),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u56 Z2068 56),(R Z7401 u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3451⟩,⟨⟨Z289,(R (R Z5229 u23 23) u87 87),Z289,Z289⟩,⟨Z1340,(R Z6732 u16 16),Z1340,Z1340⟩,⟨(R u45 Z2334 45),(R (R Z7656 u30 30) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3686⟩,⟨⟨Z475,(R (R (R Z5554 u23 23) u87 87) u112 112),Z475,Z475⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6920 u16 16) u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),Z7833,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4200 u23 23) u87 87)⟩,⟨⟨Z808,Z6050,Z808,Z808⟩,⟨(R u109 Z1931 109),(R (R Z7249 u74 74) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2928 113),(R Z4782 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,(R Z6190 u74 74),Z920,Z920⟩,⟨Z1984,(R Z7302 u16 16),Z1984,Z1984⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z177,(R (R Z5096 u22 22) u78 78),Z177,Z177⟩,⟨Z1128,(R Z6494 u92 92),Z1128,Z1128⟩,⟨Z2198,(R Z7459 u30 30),Z2198,Z2198⟩,Z3505⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5335 u23 23) u87 87) u112 112),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1419 27),(R Z6794 u88 88),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u49 Z2495 49),Z7716,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3813⟩,⟨⟨(R Z587 u16 16),(R Z5711 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1778,(R (R Z7044 u30 30) u74 74),Z1778,Z1778⟩,(R u113 Z2708 113),(R (R Z4388 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4929,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z985 u87 87),(R Z6274 u16 16),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2020,(R (R Z7340 u16 16) u88 88),Z2020,Z2020⟩,Z3318⟩,⟨⟨Z194,(R (R Z5150 u78 78) u96 96),Z194,Z194⟩,⟨(R u56 Z1221 56),(R Z6558 u92 92),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2244 43),(R Z7533 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3582⟩,⟨⟨(R Z377 u16 16),(R Z5406 u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1499,(R Z6840 u92 92),Z1499,Z1499⟩,⟨(R u113 Z2517 113),(R Z7754 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3875⟩,⟨⟨(R u45 Z634 45),(R (R Z5772 u96 96) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1850,(R (R (R Z7176 u16 16) u74 74) u88 88),Z1850,Z1850⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4572 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4980,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1002,Z6350,Z1002,Z1002⟩,⟨Z2054,(R (R Z7366 u16 16) u30 30),Z2054,Z2054⟩,Z3380⟩,⟨⟨Z258,(R (R Z5194 u23 23) u87 87),Z258,Z258⟩,⟨Z1309,Z6662,Z1309,Z1309⟩,⟨(R u109 Z2322 109),(R Z7641 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3637⟩,⟨⟨(R Z405 u88 88),(R (R (R Z5532 u23 23) u87 87) u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z6870,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2553 113),(R Z7782 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z752,Z5970,Z752,Z752⟩,⟨Z1879,(R (R Z7227 u74 74) u88 88),Z1879,Z1879⟩,(R u56 Z2850 56),(R Z4760 u78 78)⟩⟩,⟨⟨⟨Z149,(R Z5057 u78 78),Z149,Z149⟩,⟨(R (R Z1040 u88 88) u92 92),Z6418,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2082,(R (R Z7424 u88 88) u92 92),Z2082,Z2082⟩,Z3456⟩,⟨⟨(R Z297 u78 78),Z5241,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1355 u92 92),Z6742,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2338 45),(R Z7662 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3716⟩,⟨⟨Z484,(R (R (R Z5567 u23 23) u87 87) u112 112),Z484,Z484⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6926 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2626 u123 123),Z4220⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z6106 u16 16),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1953,(R (R Z7255 u74 74) u92 92),Z1953,Z1953⟩,Z2965,(R Z4794 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4904 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R Z6214 u74 74),Z924,Z924⟩,⟨Z1988,(R (R Z7311 u16 16) u30 30),Z1988,Z1988⟩,(R u109 Z3151 109)⟩,⟨⟨Z181,(R (R (R Z5106 u23 23) u78 78) u87 87),Z181,Z181⟩,⟨Z1139,Z6510,Z1139,Z1139⟩,⟨(R (R Z2205 u74 74) u108 108),(R (R Z7502 u88 88) u92 92),(R (R Z2205 u74 74) u108 108),(R (R Z2205 u74 74) u108 108)⟩,Z3522⟩,⟨⟨Z353,(R Z5347 u112 112),Z353,Z353⟩,⟨(R Z1439 u60 60),Z6801,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u49 Z2502 49),Z7727,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3829⟩,⟨⟨Z596,(R Z5741 u126 126),Z596,Z596⟩,⟨Z1782,(R Z7098 u30 30),Z1782,Z1782⟩,(R u113 Z2718 113),(R (R (R Z4404 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4946,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,Z6294,Z990,Z990⟩,⟨Z2029,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2029,Z2029⟩,Z3325⟩,⟨⟨(R u1 Z213 1),(R Z5157 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u27 Z1267 27),(R Z6574 u30 30),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u43 Z2251 43),Z7552,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3595⟩,⟨⟨Z381,(R (R (R Z5425 u22 22) u23 23) u87 87),Z381,Z381⟩,⟨Z1507,(R Z6846 u92 92),Z1507,Z1507⟩,⟨(R u49 Z2525 49),(R Z7760 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3879⟩,⟨⟨(R u109 Z663 109),Z5789,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1859,(R (R Z7180 u16 16) u74 74),Z1859,Z1859⟩,(R Z2785 u126 126),(R (R Z4584 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5002 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,(R Z6366 u30 30),Z1006,Z1006⟩,⟨(R u56 Z2059 56),(R Z7384 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3395⟩,⟨⟨(R Z271 u22 22),(R Z5206 u126 126),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1316,Z6690,Z1316,Z1316⟩,⟨(R u109 Z2326 109),(R (R Z7647 u88 88) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3668⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5540 u23 23) u87 87) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1578 27),Z6887,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2557 113),(R Z7788 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4165 u78 78)⟩,⟨⟨Z758,(R Z5990 u92 92),Z758,Z758⟩,⟨(R Z1887 u108 108),(R (R Z7234 u74 74) u88 88),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u56 Z2859 56),(R (R Z4770 u23 23) u87 87)⟩⟩,⟨⟨⟨Z160,(R Z5065 u78 78),Z160,Z160⟩,⟨(R (R Z1064 u22 22) u23 23),Z6434,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z7430 u88 88),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z3464⟩,⟨⟨Z309,(R Z5270 u96 96),Z309,Z309⟩,⟨(R u27 Z1361 27),(R (R Z6754 u74 74) u92 92),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7674 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3739⟩,⟨⟨(R u43 Z521 43),Z5600,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1742,(R Z6975 u88 88),Z1742,Z1742⟩,(R Z2652 u60 60),(R Z4248 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6126,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1962,(R Z7276 u74 74),Z1962,Z1962⟩,(R u124 Z2976 124),(R (R (R Z4816 u23 23) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4912 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,(R Z6238 u16 16),Z931,Z931⟩,⟨Z1992,(R (R Z7322 u16 16) u92 92),Z1992,Z1992⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z185,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),Z185,Z185⟩,⟨(R Z1143 u88 88),Z6526,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2214 43),(R Z7507 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3546⟩,⟨⟨Z359,(R Z5368 u112 112),Z359,Z359⟩,⟨(R Z1490 u30 30),(R Z6821 u88 88),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2508 113),(R (R Z7736 u30 30) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3845⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z5755 u96 96),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u107 Z1818 107),(R Z7138 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2726 113),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4966 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z994,(R Z6314 u30 30),Z994,Z994⟩,⟨(R Z2043 u111 111),(R (R Z7357 u16 16) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3352⟩,⟨⟨(R u65 Z232 65),(R Z5165 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,(R Z6590 u30 30),Z1290,Z1290⟩,⟨(R u45 Z2309 45),(R Z7599 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3616⟩,⟨⟨Z388,(R (R Z5483 u22 22) u112 112),Z388,Z388⟩,⟨Z1514,(R Z6852 u30 30),Z1514,Z1514⟩,⟨(R u49 Z2529 49),(R Z7770 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3984⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5809 u112 112) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1864,(R Z7191 u74 74),Z1864,Z1864⟩,(R u127 Z2827 127),Z4735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5012 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z6382,Z1018,Z1018⟩,⟨Z2064,(R Z7390 u16 16),Z2064,Z2064⟩,Z3417⟩,⟨⟨Z277,(R (R (R Z5225 u23 23) u87 87) u96 96),Z277,Z277⟩,⟨Z1323,(R Z6715 u16 16),Z1323,Z1323⟩,⟨(R u45 Z2330 45),(R (R Z7652 u30 30) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3677⟩,⟨⟨Z465,(R (R (R Z5545 u23 23) u87 87) u96 96),Z465,Z465⟩,⟨Z1630,Z6898,Z1630,Z1630⟩,⟨(R u49 Z2579 49),Z7798,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R Z773 u111 111),Z6010,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1913,(R (R Z7239 u30 30) u74 74),Z1913,Z1913⟩,(R (R u56 Z2865 56) u64 64),Z4775⟩⟩,⟨⟨⟨Z165,(R (R (R Z5074 u23 23) u78 78) u87 87),Z165,Z165⟩,⟨Z1077,(R (R Z6454 u88 88) u92 92),Z1077,Z1077⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7444 u30 30) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3489⟩,⟨⟨Z328,Z5277,Z328,Z328⟩,⟨(R u27 Z1366 27),(R (R Z6769 u16 16) u92 92),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2457 u16 16),(R Z7682 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3760⟩,⟨⟨(R u107 Z545 107),(R Z5611 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1768,Z6990,Z1768,Z1768⟩,(R u124 Z2669 124),(R Z4276 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6150,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1972,(R Z7287 u74 74),Z1972,Z1972⟩,(R u124 Z2988 124),(R (R (R Z4824 u23 23) u87 87) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4861 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z906 u22 22),(R Z6178 u74 74),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1981,(R (R Z7298 u16 16) u30 30),Z1981,Z1981⟩,(R u45 Z3111 45)⟩,⟨⟨Z174,(R (R Z5083 u78 78) u112 112),Z174,Z174⟩,⟨(R Z1094 u87 87),(R Z6478 u88 88),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2176,(R Z7456 u30 30),Z2176,Z2176⟩,Z3498⟩,⟨⟨Z341,(R (R (R Z5330 u23 23) u87 87) u96 96),Z341,Z341⟩,⟨(R u27 Z1415 27),(R Z6784 u30 30),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u49 Z2491 49),(R Z7695 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3769⟩,⟨⟨Z565,(R (R Z5645 u112 112) u126 126),Z565,Z565⟩,⟨Z1774,(R Z7004 u30 30),Z1774,Z1774⟩,(R u49 Z2693 49),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4924,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z959 u23 23),(R (R Z6258 u16 16) u30 30),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2006,(R (R Z7337 u16 16) u88 88),Z2006,Z2006⟩,(R u127 Z3252 127)⟩,⟨⟨Z191,(R (R Z5138 u78 78) u96 96),Z191,Z191⟩,⟨Z1218,(R Z6546 u92 92),Z1218,Z1218⟩,⟨(R u107 Z2239 107),(R Z7523 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3563⟩,⟨⟨Z369,(R (R Z5377 u96 96) u112 112),Z369,Z369⟩,⟨Z1496,Z6833,Z1496,Z1496⟩,⟨(R u113 Z2514 113),(R Z7743 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3868⟩,⟨⟨(R u45 Z628 45),(R (R Z5763 u96 96) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1837,Z7155,Z1837,Z1837⟩,(R Z2759 u22 22),(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4973 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,Z6334,Z999,Z999⟩,⟨Z2051,(R (R Z7363 u16 16) u30 30),Z2051,Z2051⟩,Z3373⟩,⟨⟨Z247,(R (R Z5176 u78 78) u126 126),Z247,Z247⟩,⟨Z1305,Z6638,Z1305,Z1305⟩,⟨(R u109 Z2315 109),(R Z7638 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3632⟩,⟨⟨(R Z400 u88 88),(R (R Z5515 u23 23) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1550,Z6859,Z1550,Z1550⟩,⟨(R u113 Z2550 113),(R Z7777 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z4084 u96 96)⟩,⟨⟨(R Z748 u16 16),(R (R Z5855 u112 112) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1873,(R Z7216 u74 74),Z1873,Z1873⟩,(R u56 Z2844 56),(R (R Z4753 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5031 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z6406,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u56 Z2069 56),(R Z7402 u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3452⟩,⟨⟨Z292,(R (R (R Z5230 u23 23) u87 87) u112 112),Z292,Z292⟩,⟨Z1342,Z6734,Z1342,Z1342⟩,⟨(R u45 Z2335 45),(R (R Z7657 u30 30) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3688⟩,⟨⟨Z476,(R (R Z5559 u23 23) u87 87),Z476,Z476⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6922 u16 16) u92 92),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2613 113),Z7834,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4214 u96 96)⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z6062 u92 92),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1939,(R (R Z7250 u74 74) u92 92),Z1939,Z1939⟩,(R u113 Z2937 113),(R (R Z4785 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4878 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,(R (R Z6194 u74 74) u92 92),Z921,Z921⟩,⟨Z1985,(R Z7304 u16 16),Z1985,Z1985⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z178,(R (R (R Z5102 u23 23) u78 78) u87 87),Z178,Z178⟩,⟨Z1130,(R Z6498 u30 30),Z1130,Z1130⟩,⟨(R Z2202 u108 108),Z7474,(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z3517⟩,⟨⟨(R Z350 u87 87),(R (R (R Z5338 u23 23) u87 87) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u27 Z1421 27),(R Z6796 u92 92),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u49 Z2497 49),Z7721,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3817⟩,⟨⟨(R Z588 u16 16),(R (R Z5715 u96 96) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1779,(R (R Z7056 u16 16) u88 88),Z1779,Z1779⟩,(R u113 Z2712 113),(R (R Z4392 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4938 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z986 u91 91),(R Z6278 u16 16),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2021,(R (R Z7341 u16 16) u88 88),Z2021,Z2021⟩,Z3321⟩,⟨⟨(R u1 Z195 1),(R (R Z5151 u78 78) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z6562 u92 92),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u43 Z2246 43),(R Z7534 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3585⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5418 u22 22) u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1503,(R Z6842 u92 92),Z1503,Z1503⟩,⟨(R u113 Z2518 113),(R Z7755 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3876⟩,⟨⟨(R u109 Z657 109),(R (R Z5774 u96 96) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1852,(R (R Z7177 u16 16) u74 74),Z1852,Z1852⟩,(R (R Z2782 u120 120) u126 126),(R (R Z4581 u96 96) u126 126)⟩⟩,⟨⟨⟨Z88,Z4982,Z88,Z88⟩,⟨Z1003,(R Z6354 u88 88),Z1003,Z1003⟩,⟨(R u56 Z2055 56),(R Z7370 u16 16),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3382⟩,⟨⟨Z262,(R Z5198 u96 96),Z262,Z262⟩,⟨Z1310,Z6674,Z1310,Z1310⟩,⟨(R u109 Z2323 109),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3639⟩,⟨⟨Z406,(R (R Z5534 u23 23) u87 87),Z406,Z406⟩,⟨Z1572,Z6871,Z1572,Z1572⟩,⟨(R u113 Z2554 113),(R Z7783 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z753,Z5978,Z753,Z753⟩,⟨Z1882,(R (R (R Z7228 u74 74) u88 88) u92 92),Z1882,Z1882⟩,(R u56 Z2852 56),(R Z4761 u78 78)⟩⟩,⟨⟨⟨Z151,(R (R (R Z5059 u23 23) u78 78) u87 87),Z151,Z151⟩,⟨(R (R Z1041 u88 88) u92 92),Z6422,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2088,(R (R Z7425 u30 30) u88 88),Z2088,Z2088⟩,Z3458⟩,⟨⟨(R Z298 u78 78),(R Z5258 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1356 u74 74) u92 92),Z6745,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2339 45),(R Z7667 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3719⟩,⟨⟨Z512,(R (R (R Z5572 u23 23) u87 87) u112 112),Z512,Z512⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6928 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2628,Z4222⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z6110,(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1955,(R (R Z7261 u30 30) u74 74),Z1955,Z1955⟩,(R Z2969 u60 60),(R (R (R Z4799 u22 22) u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z6218 u74 74),Z926,Z926⟩,⟨Z1989,(R Z7314 u16 16),Z1989,Z1989⟩,(R Z3179 u64 64)⟩,⟨⟨Z182,(R (R (R Z5107 u23 23) u78 78) u87 87),Z182,Z182⟩,⟨Z1140,Z6514,Z1140,Z1140⟩,⟨(R u43 Z2210 43),(R (R Z7503 u30 30) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3524⟩,⟨⟨Z354,(R Z5363 u96 96),Z354,Z354⟩,⟨Z1466,Z6812,Z1466,Z1466⟩,⟨(R u49 Z2505 49),Z7728,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3830⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5745 u112 112) u126 126),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1784,(R (R Z7109 u30 30) u88 88),Z1784,Z1784⟩,(R u113 Z2719 113),(R (R (R Z4416 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4952 u22 22) u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z991,Z6298,Z991,Z991⟩,⟨Z2032,(R (R Z7354 u16 16) u92 92),Z2032,Z2032⟩,Z3328⟩,⟨⟨(R u65 Z221 65),(R Z5158 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1279,(R Z6578 u30 30),Z1279,Z1279⟩,⟨(R u45 Z2299 45),(R Z7578 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3613⟩,⟨⟨Z383,(R (R (R (R Z5426 u22 22) u23 23) u87 87) u112 112),Z383,Z383⟩,⟨Z1509,(R Z6848 u30 30),Z1509,Z1509⟩,⟨(R u49 Z2526 49),(R Z7763 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3881⟩,⟨⟨(R u109 Z664 109),(R Z5791 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1860,(R (R Z7183 u16 16) u74 74),Z1860,Z1860⟩,(R (R Z2786 u120 120) u126 126),(R (R Z4704 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5004,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1007,Z6370,Z1007,Z1007⟩,⟨Z2060,(R Z7386 u16 16),Z2060,Z2060⟩,Z3399⟩,⟨⟨(R Z272 u22 22),(R (R (R Z5208 u22 22) u23 23) u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1317,Z6694,Z1317,Z1317⟩,⟨(R u109 Z2327 109),(R (R Z7648 u88 88) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3671⟩,⟨⟨(R Z455 u74 74),(R (R (R Z5542 u23 23) u87 87) u96 96),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1584 27),(R Z6889 u88 88),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2558 113),(R Z7791 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4167 u78 78)⟩,⟨⟨Z761,(R Z5994 u30 30),Z761,Z761⟩,⟨(R Z1888 u108 108),(R (R Z7235 u74 74) u88 88),(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R (R u56 Z2861 56) u64 64),Z4771⟩⟩,⟨⟨⟨Z161,(R Z5067 u78 78),Z161,Z161⟩,⟨(R (R Z1065 u22 22) u23 23),Z6438,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z7434 u92 92),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z3465⟩,⟨⟨Z318,(R Z5271 u96 96),Z318,Z318⟩,⟨(R u27 Z1362 27),(R Z6758 u74 74),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7675 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3756⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5603 u112 112),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1754,(R Z6976 u88 88),Z1754,Z1754⟩,(R u124 Z2662 124),(R (R Z4260 u23 23) u87 87)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6130 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1964,(R Z7281 u74 74),Z1964,Z1964⟩,Z2982,(R (R Z4818 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4913 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R Z6242 u16 16),Z932,Z932⟩,⟨Z1993,(R (R Z7323 u16 16) u30 30),Z1993,Z1993⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z186,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),Z186,Z186⟩,⟨(R Z1144 u88 88),(R (R Z6534 u30 30) u92 92),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2223 43),(R Z7508 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3550⟩,⟨⟨Z360,(R Z5373 u96 96),Z360,Z360⟩,⟨(R Z1491 u30 30),(R Z6822 u88 88),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2509 113),(R (R Z7737 u30 30) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3847⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R (R Z5756 u96 96) u112 112),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨(R u107 Z1819 107),(R Z7139 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2731,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4968 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z995,Z6318,Z995,Z995⟩,⟨(R Z2044 u111 111),(R (R Z7358 u16 16) u92 92),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3353⟩,⟨⟨(R u65 Z233 65),(R (R Z5167 u78 78) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1299,(R Z6594 u30 30),Z1299,Z1299⟩,⟨(R u45 Z2310 45),(R Z7600 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3617⟩,⟨⟨Z390,(R (R Z5510 u23 23) u87 87),Z390,Z390⟩,⟨Z1515,(R Z6853 u30 30),Z1515,Z1515⟩,⟨(R u49 Z2530 49),(R Z7771 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5818 u112 112),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1866,(R (R Z7192 u74 74) u92 92),Z1866,Z1866⟩,(R u127 Z2830 127),(R (R Z4737 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5013 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,Z6386,Z1019,Z1019⟩,⟨(R u56 Z2065 56),(R Z7392 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3432⟩,⟨⟨Z283,(R (R Z5226 u23 23) u87 87),Z283,Z283⟩,⟨Z1327,(R Z6719 u88 88),Z1327,Z1327⟩,⟨(R u45 Z2331 45),(R (R Z7653 u30 30) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3680⟩,⟨⟨Z470,(R (R (R (R Z5546 u23 23) u87 87) u96 96) u112 112),Z470,Z470⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6906 u74 74),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2588 49),Z7799,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4190⟩,⟨⟨(R Z774 u111 111),Z6014,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u109 Z1918 109),(R Z7244 u74 74),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R u56 Z2866 56) u64 64),Z4776⟩⟩,⟨⟨⟨Z166,(R Z5077 u78 78),Z166,Z166⟩,⟨Z1078,(R (R Z6458 u30 30) u88 88),Z1078,Z1078⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7447 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3491⟩,⟨⟨Z330,Z5285,Z330,Z330⟩,⟨(R u27 Z1367 27),(R (R Z6770 u16 16) u30 30),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7688 u30 30) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3761⟩,⟨⟨(R u107 Z547 107),(R (R Z5612 u96 96) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1769,(R Z6993 u92 92),Z1769,Z1769⟩,(R u124 Z2674 124),(R Z4296 u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6154,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1973,(R Z7288 u74 74),Z1973,Z1973⟩,(R Z2997 u126 126),(R Z4828 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23417 ok23417)
